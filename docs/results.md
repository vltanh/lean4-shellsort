# Results and proof scope

[Manuscript](paper/main.pdf) · [Challenge](../Palomar/Challenge.lean) · [Solution](../Palomar/Solution.lean) · [Module guide](layout.md)

Throughout, $H=(h_1,\ldots,h_p)$ has $n=h_0>h_1>\dots>h_p=1$. The input is a uniform permutation unless a result specifies every input. $X_i$ is the inversion count within the chains before pass $i$, $X=\sum_i X_i$, $C$ counts key comparisons, and $\mathcal V(H)=n\sum_i h_{i-1}/h_i$. Logarithms without a base are natural.

## Lean statements

All names in the first column belong to `ShellsortChallenge`. The paper references identify the relevant question or argument. The scope column specifies the actual conclusion.

| Statement | Paper | Formal scope |
| --- | --- | --- |
| `cut` | §3.1 | For $i<n$, the output at $i$ is at most $t$ exactly when its chain has more keys at most $t$ than slots before $i$. |
| `preserve` | Lemma 3.1 | Sorting at any gap preserves every earlier gap order. |
| `pairs_card` | (1.1) | For positive gap $h$, the single-pass count is the cardinality of the pairs $i<j<n$ with $i\equiv j\bmod h$ and $a_j<a_i$. |
| `counterexample` | (3.1) | For all $M,N\in\mathbb N$, some $n\ge N$ and valid $H$ give $MX<np$ simultaneously on all natural-valued arrays. |
| `mean_separation` | §3.1 | The same choice of table works for every nonempty finite sample of inputs, with $M\mathbb E X<\mathcal V(H)$. |
| `adjacent` | Theorem 1.1 | For a valid dense table on $2m$ keys the entire list starting at $2m$ satisfies $h_{i-1}\le2h_i$. |
| `half_separation` | Theorem 1.1 | For each $c>0$ and $N$, there exist $2m\ge N$ and a valid dense table with $\mathbb E X<c\mathcal V(H)$. |
| `half_tail` | Theorem 1.1 | Given $c,\varepsilon>0$ and $N$, there exist $2m\ge N$ and a valid dense table with $\Pr(X\ge c\mathcal V(H))<\varepsilon$. |
| `lower_recurrence` | Lemma 5.1 | A binary pass on monotone bits with nonincreasing marginal means satisfies $U^+\ge U/\sqrt{1+6U/h}$ on a nonempty uniform finite distributive lattice. |
| `lower_bound` | Theorem 1.2 | For $n\ge64$, $p\ge3$ and $q=p-1$, the mean is at least $\frac{nq}{48}((n/64)^{1/(2q)}-1)^2$. |
| `lower_log` | Theorem 1.2 | For $n\ge4096$, $K>0$ and $3\le p\le K\log n$, the mean is at least $np\,n^{1/(p-1)}/(6144(4K+1)^2)$. |
| `exchange_trace`, `distances` | §3.4 | At $n=20$ the cycle has displacements $8,5,3$ and pass costs $1,1,0$. The transposition has nonzero displacements $10,10$. |
| `cycle_lengths`, `claim_i_fails` | Claim 2(i) | For $k\ge5$, the lengths for displacements $2k-2,k,k-2$ are $1,1,k-2$. At $k=5$ their sum exceeds twice the exchange count. |
| `unique_shortest` | Claim 2(ii) | For $k\ge5$ the shortest same-sign representation of $2k$ by gaps $2k-2,k,1$ must use $k$ twice, and $2>(2k-2)/k$. |

### How the witnesses work

The [Pratt suffix](../Shellsort/Pratt.lean) uses all positive products $h=2^a3^b$ with $4h<n$. For $n\le2^K$, `pratt_mem`, `pratt_size` and `pratt_bound` give the membership test, length at most $K^2$ and cost at most $11nK^2$ exchanges. The manuscript's Lemma 3.1 allows any cutoff from $n/4$ to $n$ and bounds comparisons by $6n$ per pass, including interleaved tables.

| Family | Parameters and prefix | Cost estimate |
| --- | --- | --- |
| [Near the full length](../Shellsort/Counterexample.lean) | $k\ge10$, $r=2^k$, $n=r^2$, prefix $n-1,\ldots,n-r$ | `large_gap_series` gives $p\ge r$ and $X\le(1+44k^2)n$ for every input. |
| [Near half the length](../Shellsort/Series.lean) | $r=2^k$, $m=r^2+1$, $n=2m$, prefix $m,\ldots,m-r+1$ | `half_upper` sums the pass bounds. `half_counterexample` makes $M\mathbb E X<np$ for any natural $M$ after clearing the uniform denominator. |

For the second family, `Dense m H` requires that the largest gap is $m$ and that each nonunit gap $h$ has a smaller member $g$ with $h\le2g$. Strict descent places the next gap at least as high as $g$. The [rotation argument](../Shellsort/Rotation.lean) bounds the probability of an interior pair exchanging at gap $m-d$ by $1/(d+1)$. For $3d<m$, [`pass_total`](../Shellsort/Half.lean) includes the boundary and short chains, giving $\mathbb E X_{d+1}\le8d+2+m/(d+1)$. Markov's inequality gives `half_tail` from `half_separation` with constant $\varepsilon c$.

The suffix length bound implies $p/\sqrt n\to1/\sqrt2$ for these near-half witnesses. The [manuscript](paper/sections/counterexamples.tex) uses $r=\lfloor\sqrt n\rfloor$ and a cutoff $m-r+1$. Its exact probability and all-even rate are separate results below.

### How the lower bound reaches the inversion model

1. [`exchange_drop` and `sort_flip`](../Shellsort/Inversions.lean) show that swapping adjacent inverted chain neighbors removes one inversion and preserves the sorted output. [`realize` and `valid_plan`](../Shellsort/Refinement.lean) use induction on the inversion count to construct a single swap sequence per pass and input that works at every rank cut.
2. [`Plan`](../Shellsort/Uniform.lean) describes a fixed nonincreasing schedule of positive gaps ending at one. Repeated gaps and extra exchanges are allowed. `uniform_bound` and [`logarithmic_pass_bound`](../Shellsort/LogPasses.lean) apply to this wider class. In particular, the mean is taken over all permutations with one fixed schedule.
3. [Sampling](../Shellsort/Sampling.lean) sorts independent integer draws with an index tie-break and averages over relabelings to recover the permutation mean. [Resampling](../Shellsort/Draws.lean) gives the count variance. [Transport](../Shellsort/Transport.lean) keeps the means nonincreasing under later passes.
4. For a threshold, write $f_i$ for the probability of a one in slot $i$. Then $U=\sum_i f_i(1-f_i)$. A chain with count $N$ contributes $\frac12\mathbb E\lvert N-N'\rvert$ after sorting, for an independent copy $N'$. [Association](../Shellsort/Association.lean), a [quartic lower estimate](../Shellsort/Moments.lean) and [interleaving](../Shellsort/Interlace.lean) yield the [recurrence](../Shellsort/SortedBits.lean). The manuscript uses moment interpolation and autocorrelation of the variance sequence.
5. [Cut errors](../Shellsort/Cuts.lean) change by at most $2h$ per exchange at gap $h$. The [potential](../Shellsort/Bridge.lean) sums central cut errors from $\lfloor n/4\rfloor$ through $\lfloor3n/4\rfloor$, subtracts an allowance $\sqrt n/2$ per cut for the random low count and takes the positive part. The [terminal estimate](../Shellsort/Execution.lean) makes this potential vanish at the end. This finite calculation replaces integration over continuous thresholds.
6. [`Trace.pass_bound`](../Shellsort/PassBound.lean) tracks $s_0=n/8$ and $s_i=s_{i-1}/\sqrt{1+6s_{i-1}/h_i}$. It handles both a crossing of $\sqrt n$ and the case in which the final unit pass must pay for the remaining uncertainty.

## Further manuscript results

These statements describe the manuscript's analytical results. The finite experiments in [Appendix A](paper/appendices/checks.tex) check selected instances. Only the scopes specified above are part of the Lean comparison.

### Counterexamples and displacement

| Source | Result |
| --- | --- |
| [Theorem 1.1 and §3.1](paper/sections/counterexamples.tex) | For all sufficiently large even $n$, $p\sim\sqrt n$, $\mathcal V(H)=\Theta(n^{3/2})$, $\mathbb E X=O(n\log^2 n)$ and the upper-tail probability is $O_c(\log^2 n/\sqrt n)$ for the near-half table. It costs $\Theta(n^{3/2})$ comparisons on every input. The near-full table costs $O(n\log^2 n)$ comparisons on every input. |
| [Lemma 3.2 and Proposition 3.3](paper/sections/counterexamples.tex) | Each two-key chain in the triangular region swaps with probability $1/(4d+2)$. The expected prefix count for $1\le r\le m/3$ is $\sum_{d<r}(m-3d)/(4d+2)+E_r=(n/8)\log r+O(n+r^2)$ with $0\le E_r\le3r(r-1)$. |
| [§§3.2 to 3.4](paper/sections/counterexamples.tex) | Every selected gap can exchange keys on some input. Truncating one infinite set at $n/2$ gives separation along a subsequence. The cycle has $X=2$ and shortest-length total $k$ for every $k\ge5$. |

Let $F_i$ be the sum of absolute distances of keys from their sorted positions after pass $i$, and $D_g$ this quantity after a single gap-$g$ sort of the original input. Set $w_1=1/h_1$ and $w_i=1/h_i-1/h_{i-1}$ thereafter. Put $g_0=n$ and $g_i=\gcd(h_1,\ldots,h_i)$, so $g_1=h_1$. Define

$$
\mathcal G=n\sum_i\frac{g_{i-1}-g_i}{h_i},\qquad
\mathcal B=n^{3/2}\sum_i\frac{\sqrt{g_{i-1}}-\sqrt{g_i}}{h_i}.
$$

| Source | Result |
| --- | --- |
| [Lemma 4.1](paper/sections/displacement.tex) | $F_{i-1}\le2\sum_{j\ge i}h_jX_j$, $\sum_i w_iF_{i-1}\le2X$ and $h_iX_i\le F_{i-1}+F_i\le2F_{i-1}$. |
| [Lemma 4.2](paper/sections/displacement.tex) | $n\sqrt{ng}/64\le\mathbb E D_g\le3n\sqrt{ng}/2$ for $2\le g\le n$. |
| [Theorem 4.3](paper/sections/displacement.tex) | $\mathbb E X\ge\max(\mathcal G/18,\mathcal B/128)$. With failure probability at most $(n-1)e^{-n/648}$, $X\ge\mathcal G/36$ simultaneously for all tables. Divisibility after the first gap gives $\mathbb E X\le24\mathcal B$. For $(a,1)$ the mean has order $n^2/a+n\sqrt{na}$. |

### Thresholds, concentration and individual tables

| Source | Result |
| --- | --- |
| [§5, equations (5.2) to (5.6)](paper/sections/uncertainty.tex) | With $v=nt(1-t)$, integration bounds $\mathbb E F_i/(n+1)$ between the integrals of $[U_i(t)-\sqrt{v/2}]_+$ and $4U_i(t)$. Iterating the recurrence from $v$ gives a table-specific lower bound. Starting from $s_0=n/8$ gives $\mathbb E X\ge(n/8)\sum_{i:s_{i-1}\ge\sqrt n} w_i s_{i-1}$. |
| [Proposition 6.1](paper/sections/pass-count.tex) | For a fixed table, $p\ge3$, $\lambda\ge1$, $n\ge64\lambda^2$, the bound $X\ge(nq/96)((n/(64\lambda^2))^{1/(2q)}-1)^2$ fails with probability at most $p e^{-\lambda^2/512}$. |
| [Corollary 6.2](paper/sections/pass-count.tex) | At fixed $p\ge3$, mean $O(n^{1+1/q})$ requires $h_i=\Theta(n^{1-(i+1)/(2q)})$ for $1\le i\le q$. |
| [Proposition 6.3](paper/sections/pass-count.tex) | If $p\le K\log n$ and the mean ratio is at most $Ln^{1/p}$, the ratio lower bound holds simultaneously for all such tables except with probability $e^{-\Omega(n)}$. |
| [Theorem 1.3 and Corollaries 7.1, 7.2](paper/sections/three-passes.tex) | For $n>a>b>1$, the mean exchanges and comparisons on $(a,b,1)$ have order $n(n/a+\sqrt{na}/b+\sqrt{b\sqrt{na}}+\sqrt{n\gcd(a,b)})$. Order $n^{3/2}$ is equivalent to $a\asymp\sqrt n$, $b\asymp n^{1/4}$ and bounded gcd. The ratio lower bound holds through three passes. |
| [Lemma 8.1](paper/sections/reachability.tex) | If a prefix ends at $h$ and chain $r$ can read $m_r$ input slots, then $(2v)^{3/2}/(2\sqrt{3\sum_r m_r^2})\le U(t)\le\sqrt{hv/2}$. The residual mean displacement is $O(n\sqrt{nh})$ and has matching order for $m_r\le Ln/h$ and $h\ge128L^2$. |
| [Theorem 8.2 and Example 8.3](paper/sections/reachability.tex) | The upper scale $n^{3/2}\sum_i\sqrt{h_{i-1}}/h_i$ is universal. It is tight up to constants if every nonfinal prefix has $m_r\le Ln/h$ for fixed $L\ge2$. This includes divisibility chains with boundedly many inserted gaps of size at least $cn$. The example has mean $\Theta(n^{11/6})$, ratio scale $\Theta(n^{5/3})$ and $\mathcal G,\mathcal B$ of order $n$. |
| [Proposition 8.4](paper/sections/reachability.tex) | Successive ratios at least $1+\delta$ and $h_{p-1}\ge c\sqrt n$ imply the ratio lower bound for fixed $c,\delta>0$. |

### Exactly prescribed comparison costs

Let $C_{\rm ex}(n,p)$ be the minimum mean number of key comparisons over tables of exactly $p$ passes. The upper construction and the sharper separation use [Du and Wan's fixed-input guarantee](https://arxiv.org/abs/2611.27671).

| Source | Result |
| --- | --- |
| [Theorem 9.1](paper/sections/comparisons.tex) | For an absolute $K_0$ and $K_0\log n\le p\le n/2$, $C_{\rm ex}(n,p)=p(p+1)/2+\Theta(n\log n)$. Throughout $K_0\log n\le p<n$ it has order $p^2+n\log n$. |
| [Lemma 9.2 and Theorem 9.3](paper/sections/comparisons.tex) | For fixed $0<\alpha<1$, a prefix using only gaps at least $\alpha n$ leaves $\Omega_\alpha(n\log n)$ bits of entropy. A family with mean $O(n\log n)$ comparisons must use $\Theta(\log n)$ smaller gaps with $\Theta(n\log n)$ expected exchanges on them. |
| [Corollary 9.4](paper/sections/comparisons.tex) | For even $n$ and $\log n=o(p)$, $p=o(n)$, a table with exactly $p$ gaps at most $n/2$ gives $\mathbb E X=O(n\log n+p^2)=o(np)$. For $p\sim\sqrt n$ this construction has $\mathbb E X=\Theta(n\log n)$ and $\mathbb E C=\Theta(n^{3/2})$. |

[Section 10](paper/sections/questions.tex) asks whether separated ratios alone suffice, whether the ratio estimate holds at each fixed $p\ge4$, and what exchange exponent is optimal at fixed $p\ge5$.
