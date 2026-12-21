module

public import Shellsort

@[expose] public section

namespace ShellsortChallenge

open Finset Shellsort Shellsort.Uncertainty Shellsort.Claim

theorem cut {n h i t : ℕ} {a : Keys} (hi : i < n) :
    sort n h a i ≤ t ↔ 0 < score n h a i t :=
  Shellsort.cut hi

theorem preserve {n g : ℕ} {a : Keys} (ha : Ordered n g a) (h : ℕ) :
    Ordered n g (sort n h a) :=
  Shellsort.preserve ha h

theorem pairs_card {h : ℕ} (a : Keys) (n : ℕ) (hh : 0 < h) :
    (((range n) ×ˢ (range n)).filter fun u =>
      u.1 < u.2 ∧ u.1 ≡ u.2 [MOD h] ∧ a u.2 < a u.1).card = exchanges n h a :=
  Shellsort.pairs_card a n hh

theorem counterexample (C N : ℕ) :
    ∃ n H, N ≤ n ∧ Valid n H ∧ ∀ a, C * cost n H a < n * H.length :=
  Shellsort.counterexample C N

theorem mean_separation (C N : ℕ) :
    ∃ n H, N ≤ n ∧ Valid n H ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Keys),
      (C : ℝ) * ((∑ i, (cost n H (A i) : ℝ)) / Fintype.card ι) < scale n H :=
  Shellsort.mean_separation C N

theorem adjacent {m : ℕ} {H : List ℕ} (hd : Dense m H) (hv : Valid (2 * m) H) :
    (2 * m :: H).IsChain (fun a b => a ≤ 2 * b) :=
  hd.adjacent hv

theorem half_separation (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      meanCost (2 * m) H < c * scale (2 * m) H :=
  Shellsort.half_separation c hc N

theorem half_tail (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) (N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      ((Finset.univ.filter fun p : Orders (2 * m) =>
        c * scale (2 * m) H ≤ cost (2 * m) H (arrayOf p)).card : ℝ) <
          ε * Fintype.card (Orders (2 * m)) :=
  Shellsort.half_tail c ε hc he N

theorem lower_recurrence {Ω : Type} [Fintype Ω] [Nonempty Ω] [DistribLattice Ω]
    {Y Z : ℕ → Ω → ℝ} (hy : ∀ i, Monotone (Y i))
    (bit : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1) (hp : Antitone fun i => E (Y i))
    {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (hs : ∀ j ∈ range h, ChainSort (lane n h j) Y Z) :
    U n h Y / Real.sqrt (1 + 6 * U n h Y / h) ≤ U n h Z :=
  Shellsort.Uncertainty.lower_recurrence hy bit hp hn hh hs

theorem lower_bound {n : ℕ} {H : List ℕ} (hv : Valid n H) (hn : 64 ≤ n) (hp : 3 ≤ H.length) :
    let q := H.length - 1
    (n : ℝ) * q / 48 * (((n : ℝ) / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤ meanCost n H :=
  Shellsort.lower_bound hv hn hp

theorem lower_log {n : ℕ} {H : List ℕ} (hv : Valid n H) (hn : 4096 ≤ n) (hp : 3 ≤ H.length)
    {K : ℝ} (hk : 0 < K) (hl : (H.length : ℝ) ≤ K * Real.log n) :
    (n : ℝ) * H.length * ((n : ℝ) ^ (1 / ((H.length - 1 : ℕ) : ℝ))) ≤
      6144 * (4 * K + 1) ^ 2 * meanCost n H :=
  Shellsort.lower_log hv hn hp hk hl

theorem exchange_trace :
    pass 8 cycle20 = (((List.range 20).set 0 5).set 5 0, 1) ∧
    pass 5 (pass 8 cycle20).1 = (List.range 20, 1) ∧
    pass 1 (List.range 20) = (List.range 20, 0) :=
  Shellsort.Claim.exchange_trace

theorem distances :
    displacements cycle20 = [8, 5, 3] ∧ displacements trans20 = [10, 10] :=
  Shellsort.Claim.distances

theorem cycle_lengths (k : ℕ) (hk : 5 ≤ k) :
    Minimum k (2 * k - 2) 1 ∧ Minimum k k 1 ∧ Minimum k (k - 2) (k - 2) :=
  Shellsort.Claim.cycle_lengths k hk

theorem claim_i_fails :
    Minimum 5 8 1 ∧ Minimum 5 5 1 ∧ Minimum 5 3 3 ∧
    2 * ((pass 8 cycle20).2 + (pass 5 (pass 8 cycle20).1).2 +
      (pass 1 (List.range 20)).2) < 1 + 1 + 3 :=
  Shellsort.Claim.claim_i_fails

theorem unique_shortest (k : ℕ) (hk : 5 ≤ k) :
    Minimum k (2 * k) 2 ∧
    (∀ a b c : ℕ, (2 * k - 2) * a + k * b + c = 2 * k → a + b + c ≤ 2 → a = 0 ∧ b = 2 ∧ c = 0) ∧
    2 * k > 2 * k - 2 :=
  Shellsort.Claim.unique_shortest k hk

end ShellsortChallenge
