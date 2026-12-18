# arXiv version

One document (11pt, single-spaced): the main text, its references, then the journal supplement (sections S1, S2, ...); references to the complete supplement are printed with their F numbers. Upload `arxiv.zip` (or `arxiv.tar.gz`): it contains `ms.tex`, `ms.bbl` and `figures/` and compiles with pdflatex alone. `ms.pdf` is for checking.

Rebuild from `paper/` with `bash make_arxiv.sh`, after `bash build.sh` (which regenerates `supp_core/` and `supplement_full.aux`). Generated files: do not edit.
