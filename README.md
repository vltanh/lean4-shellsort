# A counterexample and new exchange bounds for average-case Shellsort

[Read the paper (PDF)](paper/shellsort_ams.pdf) · [LaTeX source](paper/shellsort_ams.tex) · [Reproduce the checks](#running-the-checks)

For a predetermined table of decreasing gaps ending at 1, let $X$ count successful shifts within Shellsort chains on a uniform random permutation. How small can the mean number of shifts per pass be if every pass makes at least $n/2$ comparisons?

The manuscript gives two counterexamples to [Vitányi (2018), Theorem 1](https://doi.org/10.1002/rsa.20737). In the stronger construction, $p \sim \sqrt n$ and every gap is at most $n/2$. The claimed lower scale is $\Theta(n^{3/2})$, yet the expected exchange count is $O(n\log^2 n)$.

It also proves a lower bound for arbitrary gap tables when $3 \le p \le K\log n$ for fixed $K>0$.

$$
\mathbb E X = \Omega_K\!\left(np\,n^{1/(p-1)}\right).
$$

**Status** — Research draft, December 19, 2026. Both asymptotic counterexamples have Lean proofs. The lower bound is partially formalized. See the [Lean results](#lean-results) for the exact scope.

## Reading guide

- Sections 1–2 state the disputed lower bound, distinguish shifts and key comparisons, and compare the results with earlier work.
- Section 3 gives two counterexamples to Theorem 1 of Vitányi (2018). The shorter construction works on every input. The other keeps all gaps at most half the length and all adjacent ratios at most two. The end of the section treats Claim 2 separately.
- Sections 4–6 give the deterministic displacement inequalities, running-gcd estimates, lower uncertainty recurrence and pass-count theorem.
- Sections 7–8 treat individual tables, including three passes, limited input sets, and separated large gaps.
- Section 9 addresses a prescribed number of passes for actual comparisons. The upper construction in Theorem 9.1 and the existence assertion in Corollary 9.4 use the fixed-input randomized-table theorem of Du and Wan. The counterexamples in Section 3 do not need that work.
- Section 10 and Appendix A give remaining questions and finite checks.

## Lean results

The project pins Lean 4.24.0 and mathlib. With elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build
```

All names below are in the `Shellsort` namespace.

- [Claim.lean](Shellsort/Claim.lean) checks the two-exchange trace on 20 keys by kernel reduction. `Claim.cycle_lengths` and `Claim.unique_shortest` prove the same-sign representation statements for every $k\ge 5$.
- [Chains.lean](Shellsort/Chains.lean) defines a pass by chain order statistics and counts exchanges by chain inversions. It proves preservation of earlier gap orders. [Pratt.lean](Shellsort/Pratt.lean) bounds the cost of the truncated Pratt suffix.
- [Counterexample.lean](Shellsort/Counterexample.lean) proves `counterexample` and `mean_separation`. For any natural multiplier $C$ and minimum input size $N$, a valid table above that size satisfies $C X<np$ on every input. The latter theorem compares the mean directly against the real ratio sum.
- [Series.lean](Shellsort/Series.lean) proves `half_counterexample` over **all permutations** of $2m$ keys. The conclusion clears the denominator of the uniform mean. For every $C,N$ it gives $2m\ge N$ and $C\mathbb E X<2mp$ with maximum gap $m$. Each nonunit gap has a smaller gap at least half as large. Strict descent then gives the adjacent ratio bound. The proof uses $r=2^k$, $m=r^2+1$, and the strict cutoff $4h<2m$. [Triangle.lean](Shellsort/Triangle.lean) and [Rotation.lean](Shellsort/Rotation.lean) prove a necessary ballot condition and the upper probability $1/(d+1)$ by rotating the input columns. [Half.lean](Shellsort/Half.lean) sums over chains. This proof suffices for the separation without deriving the exact Catalan probability or the sharp growth rate in the paper.
- [PassBound.lean](Shellsort/PassBound.lean) proves `Trace.pass_bound` with the finite constant $1/48$ from the scalar recurrence, per-pass displacement charges and the displacement estimate in Section 5. The theorem explicitly requires a `Trace`. Deriving such a trace for the actual uniform execution remains a separate proof obligation.

The order-statistic definition and the inversion count are the mathematical model used by the paper. The executable insertion code in Claim.lean is a separate check. The project does not prove a general implementation refinement theorem.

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
