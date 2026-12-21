# Exchange bounds for average-case Shellsort in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-shellsort/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-shellsort/actions/workflows/lean.yml?query=branch%3Amain)

Can Shellsort average fewer than a linear number of exchanges per pass when every pass makes at least $n/2$ key comparisons? **Yes.** For arbitrarily large even lengths there are fixed tables starting at $n/2$ with every successive gap ratio at most two and with mean exchange count arbitrarily small relative to $np$. This contradicts the uniform lower bound in [Vitányi (2018), Theorem 1](https://doi.org/10.1002/rsa.20737).

For shorter tables, the number of passes alone forces a lower bound. For $n\ge64$, $p\ge3$ and $q=p-1$, every valid table satisfies

$$
\mathbb E X \ge \frac{nq}{48}
\left(\left(\frac n{64}\right)^{1/(2q)}-1\right)^2.
$$

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/) · [Result map](docs/results.md) · [Prior work](docs/prior-work.md)

## Definitions

Choose $n=h_0>h_1>\cdots>h_p=1$ before drawing a uniform permutation of $n$ distinct ranks. Pass $i$ insertion-sorts each residue class modulo $h_i$. The sentinel $h_0=n$ enters only the ratio sum.

- $X$ counts successful shifts, equivalently inversions within the chains on entry to each pass.
- $C$ counts key comparisons, including unsuccessful comparisons that stop an insertion. A gap $h$ requires at least $n-h$ comparisons.
- The proposed lower scale is $\mathcal V(H)=n\sum_{i=1}^{p} h_{i-1}/h_i\ge np$.

[Formal definitions](Shellsort/Defs.lean) · [Inversions and swaps](Shellsort/Inversions.lean) · [Uniform permutations](Shellsort/Refinement.lean)

## Results

The [Challenge](Palomar/Challenge.lean) states the results in namespace `ShellsortChallenge`. The [Solution](Palomar/Solution.lean) derives them from the library.

| Declaration | What Lean proves |
| --- | --- |
| `cut`, `preserve`, `pairs_card` | A pass places each key by its chain rank, preserves every earlier gap order and counts exactly the inverted pairs in each chain. |
| `counterexample`, `mean_separation` | For any natural multiplier $M$ and size threshold, one table above the threshold has $MX<np$ on every input and $M\mathbb E X<\mathcal V(H)$ on any nonempty finite sample. |
| `adjacent`, `half_separation` | At arbitrarily large even sizes, a table with largest gap $n/2$ and successive ratios at most two gives $\mathbb E X<c\mathcal V(H)$ for any prescribed $c>0$. |
| `half_tail` | For any $c,\varepsilon>0$, such tables can make $\Pr[X\ge c\mathcal V(H)]<\varepsilon$. |
| `lower_recurrence` | With $U$ the sum of marginal variances of monotone binary indicators with decreasing means, a gap $h$ gives $U^+\ge U/\sqrt{1+6U/h}$. |
| `lower_bound`, `lower_log` | The displayed finite bound holds for all valid tables. For $n\ge4096$, $K>0$ and $3\le p\le K\log n$, the mean is at least $np\,n^{1/(p-1)}/(6144(4K+1)^2)$. |
| `exchange_trace`, `distances`, `claim_i_fails` | On twenty keys, the cycle below needs two exchanges while its shortest same-sign displacement lengths sum to five. The transposition has displacements of ten. |
| `cycle_lengths`, `unique_shortest` | For gaps $(2k-2,k,1)$ with $k\ge5$, the cycle lengths are $1,1,k-2$. Only $k+k$ gives a shortest sum for $2k$, violating the coefficient bound in Claim 2(ii). |

The [manuscript](docs/paper/main.pdf) proves the near-half construction for all sufficiently large even $n$, with $p\sim\sqrt n$ and $\mathbb E X=O(n\log^2 n)$. Lean proves the separations along an unbounded family using a rotation bound. The [result map](docs/results.md) gives the exact scope, including the manuscript's running-gcd estimates, concentration bounds, three-pass formula, reachability criterion and prescribed-pass comparison costs.

## Proof outline

![Key 5 moves from position 8 to 0 and then to 5. Keys 8 and 0 each move directly to their final positions.](docs/figures/trace.svg)

*With gaps $(8,5,1)$, key 5 reverses direction. Its net displacement is three, which requires three unit steps if every step must have the same sign. The final pass makes no exchanges.* [Executable trace](Shellsort/Claim.lean)

The table counterexamples are independent of this failure of the displacement argument. Gaps near $n$ inspect few pairs. Gaps near $n/2$ inspect many, but a swap requires a ballot condition on the preceding comparisons. Rotating the columns bounds the probability of a swap. A truncated Pratt table finishes either sort at low cost.

For the lower bound, threshold each rank array into bits. Sorting packs the ones at the front of each chain. The distance between two sorted copies is the absolute difference of their counts. Positive association and a fourth-moment estimate limit the loss of uncertainty. Summing over central cuts charges each exchange at gap $h$ at most $2h$ units of error reduction.

| Stage | Lean |
| --- | --- |
| Finish an arbitrary prefix and bound the cost on every input | [Chains](Shellsort/Chains.lean), [Pratt](Shellsort/Pratt.lean), [Counterexample](Shellsort/Counterexample.lean) |
| Bound swaps in the near-half block and sum over permutations | [Triangle](Shellsort/Triangle.lean), [Rotation](Shellsort/Rotation.lean), [Half](Shellsort/Half.lean), [Series](Shellsort/Series.lean), [Separation](Shellsort/Separation.lean) |
| Compare chain counts and control their variances | [Association](Shellsort/Association.lean), [Moments](Shellsort/Moments.lean), [Interlace](Shellsort/Interlace.lean), [SortedBits](Shellsort/SortedBits.lean) |
| Transport rank cuts and charge exchanges | [Transport](Shellsort/Transport.lean), [Cuts](Shellsort/Cuts.lean), [Bridge](Shellsort/Bridge.lean), [Execution](Shellsort/Execution.lean) |
| Average over permutations and deduce the pass bound | [Sampling](Shellsort/Sampling.lean), [Draws](Shellsort/Draws.lean), [Uniform](Shellsort/Uniform.lean), [PassBound](Shellsort/PassBound.lean), [LogPasses](Shellsort/LogPasses.lean), [Refinement](Shellsort/Refinement.lean) |

## Prior work

[Jiang, Li and Vitányi](https://doi.org/10.1145/355483.355488) obtain the scale $pn^{1+1/p}$ from insertion records. The exchange bound here gives exponent $1+1/(p-1)$ for fixed $p\ge3$. [Pang](https://arxiv.org/abs/2612.04763) uses binary thresholds for upper estimates. [Du and Wan](https://arxiv.org/abs/2611.27671) provide the randomized suffix for the manuscript's comparison upper bounds. Related Lean projects cover [chain displacement](https://github.com/EternalYMZ/Chain-displacement-in-Shellsort) and [three-pass optimization](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort). [Literature review and formal precedents](docs/prior-work.md)

## Verification

Lean and Mathlib are pinned at `v4.37.1`. Run from the repository root. [Verification guide](docs/verification.md)

```sh
lake exe cache get
lake build
sh scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
Shellsort/  chain sorting, counterexamples, uncertainty and pass bounds
Palomar/    Challenge, Solution, Comparator configuration and metadata
docs/       manuscript, figures, result map, prior work and verification guide
scripts/    axiom audit, consistency checks and finite experiments
```

[Library entry point](Shellsort.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Development and review](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
