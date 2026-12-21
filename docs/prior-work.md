# Prior work on Shellsort costs

[Result map](results.md) · [Manuscript, §2](paper/sections/prior-work.tex) · [Bibliography](paper/references.tex)

A bound for Shellsort depends on what the algorithm counts, when it chooses its gaps and which inputs it averages over. Here a deterministic table $n=h_0>h_1>\dots>h_p=1$ is fixed before the input is drawn uniformly from the permutations. The sentinel $h_0$ is never executed. The random variable $X$ counts successful insertion shifts. A key comparison that stops an insertion contributes to $C$ alone.

## What the ratio assertion says

[Vitányi, *On the average-case complexity of Shellsort*](https://doi.org/10.1002/rsa.20737) appeared in *Random Structures & Algorithms* 52 (2018), 354–363. In [§3, equation (1) and Theorem 1](https://homepages.cwi.nl/~paulv/papers/shell2015.pdf#page=4) the cost is the number of inversions resolved by the passes. The proposed lower scale is

$$
\mathcal V(H)=n\sum_{i=1}^{p}\frac{h_{i-1}}{h_i}.
$$

The theorem concerns the uniform mean and a lower bound holding with probability tending to one. Its application to Pratt's growing table in Corollary 3 makes the dependence on $p$ important. The arithmetic-geometric mean inequality gives $\mathcal V(H)\ge np\,n^{1/p}$. In particular, a bound uniform in the table would require at least a constant times $n$ exchanges per pass on average.

The [all-input construction](../Shellsort/Counterexample.lean) puts many gaps near $n$, where there are few pairs. The [half-length construction](../Shellsort/Separation.lean) starts at $n/2$ and keeps all successive ratios at most two. Each pass must compare at least $n/2$ pairs of keys, yet the mean exchange count can be smaller than any positive multiple of $\mathcal V(H)$. For any fixed positive fraction of that scale, the probability of reaching it can be arbitrarily small. Both constructions use growing pass counts. They leave open the ratio question for each fixed $p\ge4$.

[Definition 1 and Claim 2](https://homepages.cwi.nl/~paulv/papers/shell2015.pdf#page=5) concern the length and coefficients of shortest representations of a displacement using gap steps all of the same sign. The [cycle and transposition](../Shellsort/Claim.lean) separate the issues. Reversing direction can realize a displacement more cheaply, and a shortest representation can use a gap more often than the strict ratio limit permits. Both defects occur already with three passes. The manuscript proves the ratio estimate for that range by other means in Corollary 7.2.

## From insertion records to pass bounds

| Source | Result and relevance |
| --- | --- |
| [Shell (1959)](https://doi.org/10.1145/368370.368387) and [Pratt (1972), Stanford report STAN-CS-72-260](https://ftpmirror.your.org/pub/misc/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-72-260-ocr.pdf) | Shell's passes insertion-sort the residue classes. Pratt's products $2^a3^b$ give worst-case $O(n\log^2 n)$. Order at a gap survives later sorts. Orders at $2h$ and $3h$ exclude all inversions at distance at least two along an $h$-chain. This makes a truncated Pratt table a cheap suffix even after an unrelated prefix. |
| [Jiang, Li and Vitányi (2000), Theorem 2](https://homepages.cwi.nl/~paulv/papers/shellsort.pdf#page=5) | The shift counts at individual insertions determine the input by reversing the sorts. Counting short records gives the scale $pn^{1+1/p}$. The journal theorem addresses inversions for $p=o(\log n)$ and comparisons for $p=\Omega(\log n)$ with $p\le n/2$. |
| [Vitányi's survey (2007)](https://doi.org/10.1007/978-3-540-32777-6_9) and [2018 paper](https://arxiv.org/abs/1501.06461) | The survey describes the encoding method. The 2018 proposal seeks to retain the individual gap ratios. The failure of the latter leaves the small-pass insertion encoding intact. |
| [Long (2026), research draft Q4](https://github.com/long-mathematics/shellsort-conjectures/blob/84c72634b9e7d1524750925994ee2304581afbc6/directions/mean.txt) | For at most $p$ passes, the draft derives a mean comparison lower bound $\Omega(nr\,n^{1/(r-1/2)})$ for $r=\min(p,\lceil\log n\rceil)\ge2$ by retaining entropy after the first pass. |

The accounting convention on [p. 907 of the journal article](https://homepages.cwi.nl/~paulv/papers/shellsort.pdf#page=3) charges an extra unit for every key on every pass. Straight insertion needs no stopping comparison at a chain head. On a gap $h$ there are $n-h$ insertions after the heads, so $n-h\le C_h\le n-h+X_h$ and $X_h\le C_h$. When $h\ge n/2$, the exact cost is $n-h$ comparisons. This distinction matters for a long prefix of large gaps.

For fixed $p\ge3$, [Theorem 1.2](../Shellsort/Refinement.lean) gives the exponent $1+1/(p-1)$ for exchanges on every table. At $p=5$ this is $5/4$, compared with $6/5$ from the insertion encoding and $11/9$ from Long's pass budget. When $p$ is proportional to $\log n$, all these expressions have order $n\log n$. The theorem makes no claim of sharpness for general $p$.

## Short tables and arithmetic restrictions

- Knuth, *The Art of Computer Programming*, vol. 3, 2nd ed., §5.2.1, Theorem H, gives Hunt's analysis for divisible increments. The two-pass optimum has order $n^{5/3}$ at first gap of order $n^{1/3}$. [Section 4](paper/sections/displacement.tex) tracks the gcd of the gaps used so far. [Section 8](paper/sections/reachability.tex) covers tables where this gcd can become one early, using the set of inputs that can reach a chain.
- [Yao (1980)](https://doi.org/10.1016/0196-6774%2880%2990003-6) and [Janson and Knuth (1997)](https://arxiv.org/abs/cs/9608105) analyze inversions after the first two sorts. Janson and Knuth obtain an $O(n^{23/15})$ mean for suitable coprime gaps.
- [Long (2026)](https://hexagonmath.org/pdf/2612.00781v1) and [Yu, Project S P01](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort) study the optimum and its leading coefficient at scale $n^{3/2}$. Yu gives the order-optimal scales $a\asymp\sqrt n$, $b\asymp n^{1/4}$ and bounded gcd. For coprime gaps with $b\ge\sqrt{n/a}$, the lower bound on final shifts in [Yu's chapters 2 and 3](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/9a7c8ebbe295a737f23d1b23063dbbc657ddde4f/Shellsort-P01_en) already gives the term $n\sqrt{b\sqrt{na}}$. [Theorem 1.3](paper/sections/three-passes.tex) estimates the total cost up to constant factors for every $n>a>b>1$, including noncoprime pairs.
- [Yu, Project S P03](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds) reports an analytical lower bound of order $n^{29/21}/(\ln(16n))^{2/21}$ and an upper construction of order $n^{25/18}$. The specialized lower bound is stronger than the $n^{4/3}$ obtained here at $p=4$.
- [Yu (2026)](https://arxiv.org/abs/2612.04444) optimizes comparisons over eventually periodic catalogues of allowed gaps. For an infinite catalogue the gcd of the period and allowed tail residues determines whether the order is $n\log n$ or $n^{3/2}$. [Long on exceptional gaps](https://hexagonmath.org/pdf/2612.00780v1) gives matching coefficients for prescribed exceptions. The reachability condition here concerns the actual ordered prefixes and permits exceptional gaps proportional to $n$.

## Threshold methods and comparison upper bounds

[Wei Pang, Theorem 1.1](https://arxiv.org/abs/2612.04763) gives an upper bound $O(np(n^3\lceil\log_2(2n)\rceil)^{1/(p+3/2)})$ for the optimal mean comparison cost at **most** $p$ passes. [Lemmas 5.3 and 5.4](https://arxiv.org/pdf/2612.04763#page=20) use binary thresholds, decreasing marginals, association, independent copies and upper estimates on uncertainty and displacement. The [lower recurrence](../Shellsort/SortedBits.lean) controls how quickly the sum of marginal variances can *decrease*. Sorting a binary chain moves every one to the front, so the Hamming distance between sorted copies is the absolute difference of their counts.

[Esary, Proschan and Walkup (1967)](https://doi.org/10.1214/aoms/1177698701) develop association. The replacement of associated bits by independent bits of the same means is a case of [Boutsikas and Vaggelatou (2002), Corollary 14](https://doi.org/10.1239/aap/1025131222). The [Lean proof](../Shellsort/Association.lean) applies [Fortuin, Kasteleyn and Ginibre's inequality](https://doi.org/10.1007/BF01651330) through Mathlib and derives the binary replacement by induction. The [quartic estimate](../Shellsort/Moments.lean) and [interleaving of residue classes](../Shellsort/Interlace.lean) then give the denominator $\sqrt{1+6U/h}$.

[Du and Wan](https://arxiv.org/abs/2611.27671) and [Pang Wei](https://arxiv.org/abs/2612.17925) give distributions on gap tables with expected $O(n\log n)$ key comparisons **for each fixed input**. Averaging yields a deterministic table for a uniform input. The stronger order of quantifiers matters in [§9](paper/sections/comparisons.tex) because the output of an imposed prefix need not be uniform. [Du and Wan, §1.1](https://arxiv.org/pdf/2611.27671#page=2) give a deterministic pass count and enough room above the largest gap for that prefix. The manuscript uses this construction for exactly $p$ passes in Theorem 9.1 and Corollary 9.4. Neither result is a dependency of the Lean theorems.

## Worst cases and networks

[Poonen (1993)](https://math.mit.edu/~poonen/papers/shell.pdf) and [Plaxton and Suel (1997)](https://doi.org/10.1006/jagm.1996.0825) treat worst-case costs and network bounds. [Zhao and Ni](https://arxiv.org/abs/2608.10696v2) analyze full product grids under a pass budget and use distances generated by earlier gaps. The present witnesses use only a truncated product grid as a suffix.

[Okechukwu (2026)](https://hexagonmath.org/2612.03996v1) proves size $\Omega(n\log^2 n)$ and depth $\Omega(\log^2 n)$ for networks whose passes fully sort the residue classes on inputs reaching them. Different inputs can witness different passes' worst cases. $X$ follows the same permutation through the entire table, and the expectation averages that total.

## Related formalizations

| Project | Scope relative to this library |
| --- | --- |
| [Algorithms in Lean, Shellsort](https://github.com/rajathgadagkar/algorithms-lean/blob/main/theorems/76-shell-sort-h-sorting/Theorem.lean) | List-based preservation of gap order and correctness. Here the order-statistic characterization also connects the cost to rank cuts. |
| [Yu, chain displacement](https://github.com/EternalYMZ/Chain-displacement-in-Shellsort) | Shift and inversion counts, footrule and physical displacement. The present proofs use a direct bijection on inversion pairs and a coupled sequence of swaps. |
| [Yu, optimal mean comparisons](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort) | Unrestricted minimum over tables. Here the gap table or pass count is prescribed. |
| [Yu, P01](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort), [inversion error](https://github.com/EternalYMZ/Three-pass-Shellsort-inversion-error) and [Nannde](https://github.com/Nannde/shellsort-three-pass-optimality) | Final-pass analysis and optimization with three passes, including the sharp coefficient. The general Lean pass bound specializes to the lower order $n^{3/2}$. |
| [Yu, large gaps](https://github.com/EternalYMZ/Two-large-gaps-in-Shellsort) and [rank windows](https://github.com/EternalYMZ/Rank-windows-in-Shellsort) | Exact comparison minimization for $(h,g,1)$ with $g\ge\lceil n/2\rceil$, and conditional next-pass estimates with bounded influence sets. |
| [Yu, four-pass bounds](https://github.com/EternalYMZ/Four-pass-Shellsort-bounds) and [reachability](https://github.com/EternalYMZ/Four-pass-Shellsort-reachability) | These archives distinguish individual Lean statements from the broader analytical bounds. |
| [Okechukwu, Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000011&version=1) | Complete-pass network size and depth. |

[Finite minimax certificates](https://github.com/Kazeshima/solved-problems/tree/main/problems/shellsort-minimax) and [optimal finite gap sequences](https://github.com/iwiwi/algorithm-proofs/tree/main/06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys) use exhaustive search to optimize worst-case comparisons at fixed sizes. The asymptotic mean cost here averages over all permutations at each size.

The search on 21 December 2026 covered the journal articles and their references, arXiv, Hexagon, GitHub, Palomar and indexed Lean Zulip discussions. Search terms included *Shellsort*, *Shell sort*, *gap ratios*, *inversions*, *pass budget*, *Vitányi*, *counterexample*, *uncertainty* and *Lean*. The search located no independent formalization of the unrestricted ratio counterexamples or the finite $p-1$ lower bound. Priority remains unresolved. The library imports Mathlib and its own modules. The related projects served as comparisons.
