# A counterexample and new exchange bounds for average-case Shellsort

[Read the paper (PDF)](paper/shellsort_ams.pdf) · [LaTeX source](paper/shellsort_ams.tex) · [Reproduce the checks](#running-the-checks)

For a predetermined table of decreasing gaps ending at 1, let $X$ count successful shifts within Shellsort chains on a uniform random permutation. How small can the mean number of shifts per pass be if every pass makes at least $n/2$ comparisons?

The manuscript gives two counterexamples to [Vitányi (2018), Theorem 1](https://doi.org/10.1002/rsa.20737). In the stronger construction, $p \sim \sqrt n$ and every gap is at most $n/2$. The claimed lower scale is $\Theta(n^{3/2})$, yet the expected exchange count is $O(n\log^2 n)$.

It also proves a lower bound for arbitrary gap tables when $3 \le p \le K\log n$ for fixed $K>0$.

$$
\mathbb E X = \Omega_K\!\left(np\,n^{1/(p-1)}\right).
$$

**Status** — Research draft, December 19, 2026. Both counterexamples and the finite pass-count lower bound have Lean proofs. See the [Lean results](#lean-results) for the exact scope.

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
lake env lean tests/Axioms.lean
```

All names below are in the `Shellsort` namespace.

- [Claim.lean](Shellsort/Claim.lean) checks the two-exchange trace on 20 keys by kernel reduction. `Claim.cycle_lengths` and `Claim.unique_shortest` prove the same-sign representation statements for every $k\ge 5$.
- [Chains.lean](Shellsort/Chains.lean) defines a pass by chain order statistics and counts exchanges by chain inversions. It proves preservation of earlier gap orders. [Pratt.lean](Shellsort/Pratt.lean) bounds the cost of the truncated Pratt suffix.
- [Counterexample.lean](Shellsort/Counterexample.lean) proves `counterexample` and `mean_separation`. For any natural multiplier $C$ and minimum input size $N$, a valid table above that size satisfies $C X<np$ on every input. The latter theorem compares the mean directly against the real ratio sum.
- [Series.lean](Shellsort/Series.lean) proves `half_counterexample` over **all permutations** of $2m$ keys. The conclusion clears the denominator of the uniform mean. For every $C,N$ it gives $2m\ge N$ and $C\mathbb E X<2mp$ with maximum gap $m$. Each nonunit gap has a smaller gap at least half as large. Strict descent then gives the adjacent ratio bound. [Separation.lean](Shellsort/Separation.lean) proves `half_separation` directly in the paper’s real-valued ratio scale for every positive constant. The proof uses $r=2^k$, $m=r^2+1$, and the strict cutoff $4h<2m$. [Triangle.lean](Shellsort/Triangle.lean) and [Rotation.lean](Shellsort/Rotation.lean) prove a necessary ballot condition and the upper probability $1/(d+1)$ by rotating the input columns. [Half.lean](Shellsort/Half.lean) sums over chains. This proof suffices for the separation without deriving the exact Catalan probability or the sharp growth rate in the paper.

### Strengthened exchange lower bound

[Refinement.lean](Shellsort/Refinement.lean) proves **Shellsort.lower_bound** for every valid table of strictly decreasing positive gaps below the input length and ending at 1. For $n\ge64$ and $q=p-1\ge2$, the mean exchange count over all $n!$ input permutations satisfies

$$
\mathbb E X \ \ge\ \frac{nq}{48}
\left((n/64)^{1/(2q)}-1\right)^2.
$$

The corollary `Shellsort.lower_log` gives an explicit version of the asymptotic result. For $n\ge4096$, $K>0$ and $3\le p\le K\log n$, the bound is

$$
\mathbb E X \ \ge\ \frac{np\,n^{1/(p-1)}}{6144(4K+1)^2}.
$$

Both theorems use the inversion-count function `cost` from the counterexamples. [Inversions.lean](Shellsort/Inversions.lean) proves that an inverted adjacent chain swap removes exactly one inversion and preserves every chain order statistic. The proof of `valid_plan` uses this fact to construct an execution with exactly the prescribed cost.

The intermediate theorem [Uncertainty.uniform_bound](Shellsort/Uniform.lean) applies more generally to `Plan n 0 (input n) q X`. This describes a single nonincreasing sequence of positive integer gaps ending at one. `X` maps each permutation to its total number of exchanges. An array is represented by all its rank cuts, with a one for a key of rank less than the cut. At every pass, the same sequence of gap exchanges must implement the chain sort at every cut of that input. Sorting preserves the count on each chain and places its ones first. The model permits extra exchanges. It includes no independence, uncertainty, displacement or expected-cost assumptions on intermediate arrays.

The proof takes a discrete route through Sections 5 and 6.

1. [Sampling.lean](Shellsort/Sampling.lean) and [Draws.lean](Shellsort/Draws.lean) start with independent uniform integer draws. Resampling a coordinate proves the count variance. Sorting by draw with an index tie-break and averaging over relabelings of the input slots recovers the uniform permutation mean.
2. [Transport.lean](Shellsort/Transport.lean) shows that a chain sort preserves both coordinatewise order and domination by a shifted word. A single rotation witnesses decreasing marginal probabilities through the whole table.
3. [Association.lean](Shellsort/Association.lean) applies the FKG inequality and performs the convex replacement on a pair of independent copies. [Moments.lean](Shellsort/Moments.lean) uses $2a^3|x|\ge3a^2x^2-x^4$ to evaluate the resulting bound.
4. [Interlace.lean](Shellsort/Interlace.lean) compares two residue classes by deleting a maximum of one class and injecting the remaining indices into the other. [SortedBits.lean](Shellsort/SortedBits.lean) proves the one-pass inequality $U^+\ge U/\sqrt{1+6U/h}$.
5. [Cuts.lean](Shellsort/Cuts.lean) bounds the decrease in total threshold error from one exchange by $2h$. [Execution.lean](Shellsort/Execution.lean) handles the final sorted word. [Bridge.lean](Shellsort/Bridge.lean) uses the cuts from $\lfloor n/4\rfloor$ to $\lfloor3n/4\rfloor$ and subtracts an allowance for the fluctuation in their counts.
6. [PassBound.lean](Shellsort/PassBound.lean) turns the resulting scalar trace into the finite bound, including the case where uncertainty stays above $\sqrt n$ until the last pass.

[LogPasses.lean](Shellsort/LogPasses.lean) derives the logarithmic-pass corollary. The executable example in Claim.lean is a separate check. The project makes no claim about the correctness of a specific C++ implementation. The tail estimates and the other theorems in Sections 7–9 remain manuscript results.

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
