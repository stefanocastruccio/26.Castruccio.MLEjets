#!/bin/bash
# Build the arXiv version: ONE plain-article document (11pt, single-spaced, 1in margins) with the main text, its references, and then
# the journal supplement (supplement.tex, sections S1, S2, ...; sources in supp_core/), with native cross-references between the two parts.
# References to the complete supplement (prefix F-) cannot resolve in this document; they are printed statically with their number in
# supplement_full (read from supplement_full.aux), exactly as the journal supplement prints them (e.g. "Section F3.2").
# Prerequisite: an up-to-date build of the three documents (bash build.sh), so that supp_core/ and supplement_full.aux are current.
# Output in arxiv/: ms.tex, ms.bbl, figures/, ms.pdf (for checking), arxiv.zip and arxiv.tar.gz (the upload; arXiv compiles ms.tex with
# ms.bbl, no BibTeX). Exits non-zero on LaTeX errors, undefined references or citations, or "??" in the text. Run from paper/:
#   bash make_arxiv.sh
set -euo pipefail
cd "$(dirname "$0")"
for f in main.tex supplement.tex macros.tex refs.bib supplement_full.aux; do
  [ -f "$f" ] || { echo "make_arxiv: missing $f (run bash build.sh first)" >&2; exit 1; }
done
for f in supp/*.tex; do
  if [ "$f" -nt supplement_full.aux ]; then echo "make_arxiv: WARNING: $f is newer than supplement_full.aux; F- numbers may be stale (run bash build.sh)" >&2; break; fi
done
for f in supp/*.tex tools/build_supplements.py; do
  if [ "$f" -nt supp_core ] && [ "$f" -nt supp_core/guide.tex ]; then echo "make_arxiv: WARNING: $f is newer than supp_core/; regenerate it with bash build.sh" >&2; break; fi
done

rm -rf arxiv && mkdir -p arxiv/figures
python3 - <<'PY'
import re, os, sys, shutil

def die(msg):
    sys.stderr.write('make_arxiv: ERROR: ' + msg + '\n'); sys.exit(1)

INPUT = re.compile(r'^\s*\\input\{([^}]+)\}\s*(%.*)?$')
def expand(path):
    if not path.endswith('.tex'):
        path += '.tex'
    if not os.path.exists(path):
        die('cannot find input file ' + path)
    out = []
    for line in open(path):
        m = INPUT.match(line)
        if m:
            out.append(expand(m.group(1)))
        elif re.match(r'^\s*%', line):          # full-line comments (e.g. TODO notes) are not distributed
            continue
        else:
            out.append(line)
    return ''.join(out)

def body(path):
    src = open(path).read()
    b = src.split(r'\begin{document}', 1)[1].split(r'\bibliographystyle', 1)[0]
    lines = []
    for line in b.splitlines(keepends=True):
        s = line.strip()
        # JRSSB-only layout: double spacing, title page, running head, page breaks before the abstract
        if re.match(r'^\\(doublespacing|maketitle|newpage|clearpage|sloppy)\b', s) or 'Running head' in s or s.startswith(r'\thispagestyle'):
            continue
        lines.append(line)
    tmp = ''.join(lines)
    out = []
    for line in tmp.splitlines(keepends=True):
        m = INPUT.match(line)
        if m:
            out.append(expand(m.group(1)))
        elif re.match(r'^\s*%', line):
            continue
        else:
            out.append(line)
    return ''.join(out)

mainsrc = open('main.tex').read()
suppsrc = open('supplement.tex').read()
def braced(src, cmd):
    i = src.index('\\' + cmd + '{') + len(cmd) + 2
    depth, j = 1, i
    while depth:
        depth += {'{': 1, '}': -1}.get(src[j], 0); j += 1
    return src[i:j - 1]
title = braced(mainsrc, 'title')
author = braced(mainsrc, 'author')
mainbody = body('main.tex')
suppbody = body('supplement.tex')

# Numbers of the labels of the complete supplement
F = {}
for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{(.*?)\}\{', open('supplement_full.aux').read()):
    F[m.group(1)] = m.group(2)
if not F:
    die('no labels in supplement_full.aux')

LABEL = re.compile(r'\\label\{([^}]*)\}')
REF = re.compile(r'\\(ref|eqref|pageref|autoref|nameref|cref|Cref)\{([^}]*)\}')
missingF = set()
def fref(cmd, lab):
    if lab not in F:
        missingF.add(lab); return '??'
    if cmd == 'eqref':
        return r'\textup{(%s)}' % F[lab]
    if cmd != 'ref':
        die('unsupported \\%s{F-%s}' % (cmd, lab))
    return F[lab]

mainlabels = set(LABEL.findall(mainbody))
supplabels = set(LABEL.findall(suppbody))
collisions = sorted(mainlabels & supplabels)
if any(l.startswith('S-') for l in mainlabels):
    die('a main-text label starts with S-, which is reserved for the supplement part')

# Main text: S-x refers to the supplement label x, renamed S-x below; F-x is printed statically; M-x (none expected) -> x.
def fix_main(m):
    cmd, lab = m.groups()
    if lab.startswith('F-'):
        return fref(cmd, lab[2:])
    if lab.startswith('M-'):
        return '\\%s{%s}' % (cmd, lab[2:])
    return m.group(0)
mainbody = REF.sub(fix_main, mainbody)

# Supplement: every label x becomes S-x (no collision with the main text is possible); M-x -> x; F-x static.
suppbody = LABEL.sub(lambda m: '\\label{S-%s}' % m.group(1), suppbody)
def fix_supp(m):
    cmd, lab = m.groups()
    if lab.startswith('F-'):
        return fref(cmd, lab[2:])
    if lab.startswith('M-'):
        return '\\%s{%s}' % (cmd, lab[2:])
    if lab.startswith('S-'):
        return m.group(0)
    return '\\%s{S-%s}' % (cmd, lab)
suppbody = REF.sub(fix_supp, suppbody)
if missingF:
    die('labels of the complete supplement not found in supplement_full.aux: ' + ', '.join(sorted(missingF)))

# Every native reference must have a label
alllabels = set(LABEL.findall(mainbody)) | set(LABEL.findall(suppbody))
unres = sorted({lab for _, lab in REF.findall(mainbody + suppbody)} - alllabels)
if unres:
    die('references without a label in the merged document: ' + ', '.join(unres))

# Figures: copy the ones used, flatten the paths
def fig(m):
    opts, path = m.group(1) or '', m.group(2)
    cands = [path] if os.path.splitext(path)[1] else [path + e for e in ('.pdf', '.png', '.jpg', '.jpeg')]
    src = next((c for c in cands if os.path.exists(c)), None)
    if src is None:
        die('figure not found: ' + path)
    shutil.copy(src, 'arxiv/figures/' + os.path.basename(src))
    return '\\includegraphics%s{figures/%s}' % (opts, os.path.basename(src))
IG = re.compile(r'\\includegraphics(\[[^\]]*\])?\{([^}]*)\}')
mainbody = IG.sub(fig, mainbody)
suppbody = IG.sub(fig, suppbody)

macros = ''.join(l for l in open('macros.tex') if not re.match(r'^\s*%', l))
url = 'https://github.com/stefanocastruccio/26.Castruccio.MLEjets'
if url not in open('sections/data_availability.tex').read():
    die('repository URL ' + url + ' not found in sections/data_availability.tex; update make_arxiv.sh')
counters = ['section', 'equation', 'table', 'figure', 'theorem', 'proposition', 'lemma', 'corollary', 'conjecture', 'assumption', 'remark', 'example']
supphead = r"""
\clearpage
\begin{center}
{\Large\bfseries Supplementary Material}\\[6pt]
{\large """ + title.replace('\\\\', ' ') + r"""}\\[6pt]
Stefano Castruccio
\end{center}
\label{arxiv:suppstart}
\noindent This supplement states the tools behind the proofs and the results of the main paper with their exact hypotheses, and proves the four
main theorems from the tools. Its sections,
results, equations and tables are numbered with the prefix S; references with the prefix F are to the complete supplement, with all proofs and
numerical checks, which is available at \url{""" + url + r"""}. The references are listed at the end of the main paper.

""" + ''.join(r'\setcounter{%s}{0}' % c for c in counters) + '\n' + ''.join(
    r'\renewcommand{\the%s}{S\arabic{%s}}' % (c, c) + '\n' for c in counters)

doc = r"""% arXiv version of the paper: main text followed by the journal supplement (numbering S). Built by make_arxiv.sh; do not edit.
\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[letterpaper,margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage[authoryear,round]{natbib}
\usepackage{booktabs,enumitem,graphicx,longtable,caption,array}
\usepackage[colorlinks,citecolor=blue,linkcolor=blue,urlcolor=blue,hypertexnames=false]{hyperref}
""" + macros + r"""
\title{""" + title + r"""}
\author{""" + author + r"""}
\date{}

\begin{document}
\sloppy
\maketitle
""" + mainbody.strip() + r"""

\bibliographystyle{plainnat}
\bibliography{refs}
""" + supphead + suppbody.strip() + r"""

\end{document}
"""
open('arxiv/ms.tex', 'w').write(doc)
print('make_arxiv: main labels %d, supplement labels %d, label collisions (resolved by the S- renaming): %s'
      % (len(mainlabels), len(supplabels), ', '.join(collisions) or 'none'))
PY

cp refs.bib arxiv/
cd arxiv
run() { pdflatex -interaction=nonstopmode -halt-on-error ms.tex > /dev/null || { grep -A5 '^!' ms.log >&2; echo "make_arxiv: pdflatex failed" >&2; exit 1; }; }
run
bibtex ms > /dev/null || { cat ms.blg >&2; echo "make_arxiv: bibtex failed" >&2; exit 1; }
run; run
grep -q 'Rerun to get' ms.log && run
check() {  # $1: directory
  local log="$1/ms.log" err=0
  local nerr nund
  nerr=$(grep -c '^!' "$log" || true)
  nund=$(grep -c 'Reference.*undefined\|Citation.*undefined\|There were undefined' "$log" || true)
  pdftotext "$1/ms.pdf" "$1/ms.txt" 2>/dev/null
  local nqq; nqq=$(grep -c '??' "$1/ms.txt" || true)
  echo "  $1: $nerr errors, $nund undefined, $nqq lines with ??, $(pdfinfo "$1/ms.pdf" | grep Pages | tr -s ' ')"
  rm -f "$1/ms.txt"
  [ "$nerr" = 0 ] && [ "$nund" = 0 ] && [ "$nqq" = 0 ] || { echo "make_arxiv: check failed in $1" >&2; grep 'undefined' "$log" | head >&2; exit 1; }
}
check .
if grep -q 'multiply defined' ms.log; then grep 'multiply defined' ms.log | head >&2; echo "make_arxiv: multiply defined labels" >&2; exit 1; fi
total=$(pdfinfo ms.pdf | awk '/^Pages/{print $2}')
sp=$(sed -n 's/.*newlabel{arxiv:suppstart}{{[^}]*}{\([^}]*\)}.*/\1/p' ms.aux)
rm -f refs.bib
tar czf arxiv.tar.gz ms.tex ms.bbl figures
rm -f arxiv.zip && zip -q -r arxiv.zip ms.tex ms.bbl figures
rm -f ms.aux ms.log ms.out ms.blg

# The upload must compile with pdflatex alone (no BibTeX), as on arXiv
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$tmp" && unzip -q "$OLDPWD/arxiv.zip" && for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error ms.tex > /dev/null || { echo "make_arxiv: clean compile failed" >&2; exit 1; }; done)
check "$tmp"

cat > README.md <<'EOF'
# arXiv version

One document (11pt, single-spaced): the main text, its references, then the journal supplement (sections S1, S2, ...); references to the complete supplement are printed with their F numbers. Upload `arxiv.zip` (or `arxiv.tar.gz`): it contains `ms.tex`, `ms.bbl` and `figures/` and compiles with pdflatex alone. `ms.pdf` is for checking.

Rebuild from `paper/` with `bash make_arxiv.sh`, after `bash build.sh` (which regenerates `supp_core/` and `supplement_full.aux`). Generated files: do not edit.
EOF
echo "make_arxiv: OK. ms.pdf $total pages (main text with references: $((sp - 1)), supplement: $((total - sp + 1))); arxiv.zip $(du -h arxiv.zip | cut -f1)"
