"""Generate the core supplement sources and fix cross-references.

The core supplement (supplement.tex, numbering S) contains the files in CORE; the complete supplement (supplement_full.tex,
numbering F) contains every file. Run from paper/:  python3 tools/build_supplements.py
It (1) copies the CORE files to supp_core/, rewriting references to labels that are not in the core into references to the complete
supplement (prefix F-); (2) rewrites the main text so that each supplementary reference uses S- if the label is in the core and F- otherwise;
(3) writes supp/status_table.tex from ../status/results.yaml.
In the copies in supp_core/, every proof environment of a file NOT in PROOFS is replaced by a pointer to the section of the complete
supplement that contains it (the complete supplement has every proof). The files in PROOFS keep their proofs: they are the proofs of the four
case theorems of the main text (Theorems 2-5) from the tools, whose statements are in the journal supplement and whose own proofs are in the
complete supplement. In every core file, remarks, examples and sections of numerical discussion are dropped. The section 'Proof outlines'
(supp/outlines.tex, the proof outlines of the main-text results) is kept in full: it is not a proof section.
"""
import re, glob, os, yaml
CORE = ['guide', 'notation', 'outlines', 'tool_trace', 'tool_test', 'tool_kl', 'tool_lik', 'tool_far', 'part1', 'part3', 'part2', 'remlbvm', 'semipar', 'coverage', 'simulations', 'numerics_more', 'complements']
PROOFS = []   # journal supplement: statements only (author decision 2026-12-10); all proofs in the complete supplement
LAB = re.compile(r'\\label\{([^}]*)\}')
REF = re.compile(r'\\(ref|eqref)\{([^}]*)\}')

def labels(files):
    out = set()
    for f in files:
        out |= set(LAB.findall(open(f).read()))
    return out

SEC = re.compile(r'\\(?:sub)*section\*?\{[^\n]*?\\label\{([^}]*)\}')
PROOF = re.compile(r'\\begin\{proof\}(\[[^\]]*\])?.*?\\end\{proof\}', re.S)

HEAD = re.compile(r'^\\(section|subsection|subsubsection|paragraph)\*?\{', re.M)
LEVEL = {'section': 1, 'subsection': 2, 'subsubsection': 3, 'paragraph': 4}

def strip_proof_sections(text, keep=False):
    """Replace sectioning units whose title starts with 'Proof' (to the next heading of the same or higher level) by a pointer;
    with keep=True, only those of numerical discussion ('Choice of design', 'Remarks')."""
    heads = [(m.start(), LEVEL[m.group(1)]) for m in HEAD.finditer(text)]
    out, pos = [], 0
    for i, (st, lv) in enumerate(heads):
        if st < pos:
            continue
        title = text[st:text.index('\n', st)]
        if not re.match(r'\\(?:sub)*(?:section|paragraph)\*?\{(Choice of design|Remarks)' if keep else r'\\(?:sub)*(?:section|paragraph)\*?\{(Proofs?\b(?! outlines)|Choice of design|Remarks)', title):
            continue
        end = next((s2 for s2, l2 in heads[i + 1:] if l2 <= lv), len(text))
        lab = LAB.search(title)
        secs = SEC.findall(text[:st])
        target = lab.group(1) if lab else (secs[-1] if secs else None)
        i0, depth = title.index('{'), 0
        for j in range(i0, len(title)):
            depth += {'{': 1, '}': -1}.get(title[j], 0)
            if depth == 0:
                break
        name = re.sub(r'\\label\{[^}]*\}', '', title[i0 + 1:j]).strip()
        out.append(text[pos:st])
        out.append('\\noindent\\emph{%s.} In %s.\n\n' % (name, ('Section~\\ref{F-%s} of the complete supplement' % target) if target else 'the complete supplement'))
        pos = end
    out.append(text[pos:])
    return ''.join(out)

DISC = re.compile(r'\\begin\{(remark|example)\}.*?\\end\{\1\}\n?', re.S)

def strip_proofs(text, keep=False):
    """Replace each proof by a pointer to the complete supplement (unless keep); drop remarks, examples and numerical discussion."""
    text = DISC.sub('', text)
    text = strip_proof_sections(text, keep)
    if keep:
        return text
    out, pos = [], 0
    for m in PROOF.finditer(text):
        secs = SEC.findall(text[:m.start()])
        where = 'Section~\\ref{F-%s} of the complete supplement' % secs[-1] if secs else 'the complete supplement'
        title = m.group(1)[1:-1] if m.group(1) else 'Proof'
        out.append(text[pos:m.start()])
        out.append('\\noindent\\emph{%s.} In %s.\n' % (title, where))
        pos = m.end()
    out.append(text[pos:])
    return ''.join(out)

core_files = [f'supp/{c}.tex' for c in CORE]
all_files = glob.glob('supp/*.tex')
stripped = {f: strip_proofs(open(f).read(), os.path.basename(f)[:-4] in PROOFS) for f in core_files}
core = set()
for t in stripped.values():
    core |= set(LAB.findall(t))
full = labels(all_files)

os.makedirs('supp_core', exist_ok=True)
for f in core_files:
    s = stripped[f]
    def fix(m):
        cmd, lab = m.groups()
        if lab.startswith(('M-', 'F-')) or lab in core:
            return m.group(0)
        if lab in full:
            return '\\%s{F-%s}' % (cmd, lab)
        return m.group(0)
    open('supp_core/' + os.path.basename(f), 'w').write(REF.sub(fix, s))

SREF = re.compile(r'\\(ref|eqref)\{(S|F)-([^}]*)\}')
for f in glob.glob('sections/*.tex'):
    s = open(f).read()
    def fix(m):
        cmd, _, lab = m.groups()
        pre = 'S' if lab in core else ('F' if lab in full else 'S')
        return '\\%s{%s-%s}' % (cmd, pre, lab)
    t = SREF.sub(fix, s)
    if t != s:
        open(f, 'w').write(t)

data = yaml.safe_load(open('../status/results.yaml'))['results']
def tex(x):
    return str(x).replace('_', r'\_').replace('&', r'\&').replace('%', r'\%')
def table(full_doc):
    rows = []
    for r in data:
        rid = r['id']; base = rid.split('(')[0]; part = rid[len(base):]
        if base in labels(glob.glob('sections/*.tex')):
            ref = r'\ref{M-%s}%s' % (base, part)
        elif base in core or (full_doc and base in full):
            ref = r'\ref{%s}%s' % (base, part)
        elif base in full:
            ref = r'\ref{F-%s}%s' % (base, part)
        else:
            ref = tex(rid)
        kind = r.get('kind') or {'thm': 'Theorem', 'cor': 'Corollary', 'prop': 'Proposition', 'conj': 'Conjecture'}.get(base.split(':')[0], '')
        where = ', '.join(('Section~\\ref{%s}' % w[2:]) if (w[2:] in core or full_doc) else ('Section~\\ref{F-%s}' % w[2:]) for w in r.get('where', []))
        rows.append(f"{kind}~{ref} & {tex(r['name'])} & {where} & {tex(r['status'])}\\\\")
    return ('{\\footnotesize\\begin{longtable}{>{\\raggedright\\arraybackslash}p{2.8cm}>{\\raggedright\\arraybackslash}p{5.7cm}>{\\raggedright\\arraybackslash}p{2.9cm}>{\\raggedright\\arraybackslash}p{2.8cm}}\n\\hline\nResult & Content & Proof & Status\\\\\\hline\\endhead\n'
            + '\n'.join(rows) + '\n\\hline\n\\end{longtable}}\n')
open('supp/status_table.tex', 'w').write(table(True))
open('supp_core/status_table.tex', 'w').write(table(False))
g = open('supp_core/guide.tex').read().replace('\\input{supp/status_table}', '\\input{supp_core/status_table}')
# Journal supplement: no status table (author decision 2026-12-10); it stays in the complete supplement.
import re as _re
g, k1 = _re.subn(r'\\paragraph\{Status of the results\}.*?\n\n', '', g, count=1, flags=_re.S)
g, k2 = _re.subn(r'\\begin\{center\}\\captionof\{table\}\{Status of the results of the main text\.\}\\label\{tab:status\}\\end\{center\}\n\\input\{supp_core/status_table\}\n?', '', g, count=1)
g, k3 = _re.subn(r'the column ``Checked\'\' of\s*Table~\\ref\{tab:status\} records these passes', 'the status table of the complete supplement records these passes', g, count=1)
assert (k1, k2) == (1, 1) and k3 <= 1, (k1, k2, k3)
open('supp_core/guide.tex', 'w').write(g)
print(f'core labels: {len(core)}, full labels: {len(full)}')
