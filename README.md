# A counterexample and new exchange bounds for average-case Shellsort

[Read the paper (PDF)](paper/shellsort_ams.pdf) · [LaTeX source](paper/shellsort_ams.tex) · [Reproduce the checks](#running-the-checks)

For a predetermined table of decreasing gaps ending at 1, let $X$ count successful shifts within Shellsort chains on a uniform random permutation. How small can the mean number of shifts per pass be if every pass makes at least $n/2$ comparisons?

The manuscript gives two counterexamples to [Vitányi (2018), Theorem 1](https://doi.org/10.1002/rsa.20737). In the stronger construction, $p \sim \sqrt n$ and every gap is at most $n/2$. The claimed lower scale is $\Theta(n^{3/2})$, yet the expected exchange count is $O(n\log^2 n)$.

It also proves a lower bound for arbitrary gap tables when $3 \le p \le K\log n$ for fixed $K>0$.

$$
\mathbb E X = \Omega_K\!\left(np\,n^{1/(p-1)}\right).
$$

**Status** — Research draft, December 19, 2026. The proofs are in the manuscript. The Python and C++ checks cover finite instances. This revision contains no Lean formalization.

## Reading guide

- Sections 1–2 state the disputed lower bound, distinguish shifts and key comparisons, and compare the results with earlier work.
- Section 3 gives two counterexamples to Theorem 1 of Vitányi (2018). The shorter construction works on every input. The other keeps all gaps at most half the length and all adjacent ratios at most two. The end of the section treats Claim 2 separately.
- Sections 4–6 give the deterministic displacement inequalities, running-gcd estimates, lower uncertainty recurrence and pass-count theorem.
- Sections 7–8 treat individual tables, including three passes, limited input sets, and separated large gaps.
- Section 9 addresses a prescribed number of passes for actual comparisons. The upper construction in Theorem 9.1 and the existence assertion in Corollary 9.4 use the fixed-input randomized-table theorem of Du and Wan. The counterexamples in Section 3 do not need that work.
- Section 10 and Appendix A give remaining questions and finite checks.

## Typesetting

Run the following from the repository root using a recent TeX Live installation with amsart, amssymb, mathtools, geometry, booktabs, microtype, xcolor and hyperref.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error shellsort_ams.tex
pdflatex -interaction=nonstopmode -halt-on-error shellsort_ams.tex
pdflatex -interaction=nonstopmode -halt-on-error shellsort_ams.tex
```

The extra pass stabilizes page numbers and cross-references. BibTeX is unnecessary.

## Running the checks

Use Python 3.10 or newer, a C++17 compiler, and a POSIX shell with diff and mktemp. No third-party Python packages are required.

```sh
sh tests/run.sh
```

The script runs four Python verifiers, compares each output to its matching text file, compiles the C++ verifier in a temporary directory, and runs it with internal checks enabled. Set CXX to select a compiler. The C++ log in `tests/constructions.txt` is a sample. Shuffled examples can differ across standard libraries.

For a short run use the following.

```sh
python3 tests/binary_audit.py 6
python3 tests/uncertainty.py 7
```

The binary audit uses packed truth tables. The uncertainty program uses integer weights for Bernoulli thresholds and independent permutation enumeration for the rank-cut integral. Running-gcd square roots are enclosed by integer rounding with 64 fractional bits. The tests cover finite instances. No computational search is needed for the proofs.
