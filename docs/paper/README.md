# A counterexample and new exchange bounds for average-case Shellsort

[PDF](main.pdf) · [Source](main.tex) · [Results and Lean coverage](../results.md) · [Prior work](../prior-work.md)

| Part | Subject |
| --- | --- |
| [Introduction](sections/introduction.tex) and [prior work](sections/prior-work.tex) | Cost conventions, ratio assertion and principal bounds |
| [Counterexamples](sections/counterexamples.tex) | Large-gap blocks, Pratt suffixes, the triangular array and shortest representations |
| [Displacement](sections/displacement.tex), [uncertainty](sections/uncertainty.tex) and [pass count](sections/pass-count.tex) | Running gcd, binary thresholds, the finite lower bound and concentration |
| [Three passes](sections/three-passes.tex) and [reachability](sections/reachability.tex) | Estimates for individual gap tables |
| [Comparisons](sections/comparisons.tex) and [questions](sections/questions.tex) | Exactly prescribed pass counts, residual entropy and open problems |
| [Appendix](appendices/checks.tex) and [references](references.tex) | Finite checks and bibliography |

From the repository root, use pdfLaTeX with `amsart`, `amssymb`, `geometry`, `booktabs`, `microtype`, `xcolor` and `hyperref`. The references are typeset directly from the source.

```sh
cd docs/paper
mkdir -p ../../.lake/paper
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=../../.lake/paper main.tex || exit 1
done
```

The output is `.lake/paper/main.pdf` relative to the repository root. Check `.lake/paper/main.log` for unresolved references, citations and overfull boxes.
