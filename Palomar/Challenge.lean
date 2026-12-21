module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.ModEq

/-!
# Exchange bounds for average-case Shellsort

A table is fixed before drawing a uniform permutation. Indices start at zero.
Each pass sorts its residue classes by increasing key. Successful insertion
shifts count as exchanges. Unsuccessful stopping comparisons contribute zero.

The proposed ratio lower bound fails even for tables starting at half the
input length with adjacent ratios at most two. The witnesses have arbitrarily
large even lengths. The finite lower bound applies to every valid table
with at least three passes. Its logarithmic corollary uses natural logarithms.

The binary recurrence uses a uniform finite distributive lattice. The final
statements test the shortest same-sign representations in Vitányi's Claim 2.
-/

@[expose] public section

namespace Shellsort

open Finset

/-- An array of natural keys. Only the positions strictly below n are read. -/
abbrev Keys := ℕ → ℕ

/-- Each chain of positions spaced g apart has nondecreasing keys. -/
def Ordered (n g : ℕ) (a : Keys) : Prop :=
  ∀ i, i + g < n → a i ≤ a (i + g)

/-- Contribution of slot j to the threshold count minus the preceding-slot count. -/
def term (h : ℕ) (a : Keys) (i t j : ℕ) : ℤ :=
  if (h : ℤ) ∣ (j : ℤ) - i then
    (if a j ≤ t then 1 else 0) - (if j < i then 1 else 0)
  else 0

/-- Number of keys at most t on the chain through i, minus the number of earlier slots there. -/
def score (n h : ℕ) (a : Keys) (i t : ℕ) : ℤ :=
  ∑ j ∈ range n, term h a i t j

/-- The largest key in the array is an admissible threshold for every slot. -/
theorem exists_cut (n h : ℕ) (a : Keys) {i : ℕ} (hi : i < n) :
    ∃ t, 0 < score n h a i t := by
  let t := (range n).sup a
  have H : ∀ j ∈ range n, a j ≤ t := fun _ hj => le_sup hj
  refine ⟨t, lt_of_lt_of_le (b := term h a i t i) ?_ ?_⟩
  · simp [term, H i (mem_range.mpr hi)]
  · refine single_le_sum (f := term h a i t) ?_ (mem_range.mpr hi)
    intro j hj
    unfold term
    rw [ite_eq_left (H j hj)]
    split_ifs <;> decide

open Classical in
/-- The value in slot i is the least threshold reaching its rank on the chain. -/
noncomputable def sort (n h : ℕ) (a : Keys) : Keys := fun i =>
  if hi : i < n then Nat.find (exists_cut n h a hi) else a i

/-- Offsets d for which the key d + 1 steps after i is smaller than the key at i. -/
def inversions (n h : ℕ) (a : Keys) (i : ℕ) : Finset ℕ :=
  (range n).filter fun d => i + (d + 1) * h < n ∧ a (i + (d + 1) * h) < a i

/-- Number of inversions within all chains before the pass. -/
def exchanges (n h : ℕ) (a : Keys) : ℕ :=
  ∑ i ∈ range n, (inversions n h a i).card

/-- Total exchanges, with each pass acting on the output of its predecessor. -/
noncomputable def cost (n : ℕ) : List ℕ → Keys → ℕ
  | [], _ => 0
  | h :: hs, a => exchanges n h a + cost n hs (sort n h a)

/-- The gaps decrease strictly from below n to 1. -/
def Valid (n : ℕ) (l : List ℕ) : Prop :=
  (n :: l).Pairwise (· > ·) ∧ 1 ∈ l ∧ ∀ h ∈ l, 0 < h

/-- The largest gap is m and every nonunit gap has a smaller gap at least half as large. -/
def Dense (m : ℕ) (H : List ℕ) : Prop :=
  m ∈ H ∧ (∀ h ∈ H, h ≤ m) ∧ ∀ h ∈ H, 1 < h → ∃ g ∈ H, g < h ∧ h ≤ 2 * g

/-- Sum of successive gap ratios, starting at prev. -/
noncomputable def ratios (prev : ℕ) : List ℕ → ℝ
  | [] => 0
  | h :: hs => (prev : ℝ) / h + ratios h hs

/-- The proposed lower scale, including the ratio from n to the first gap. -/
noncomputable def scale (n : ℕ) (H : List ℕ) := n * ratios n H

namespace Uncertainty

/-- Permutations of the ranks from zero through n−1. -/
abbrev Orders (n : ℕ) := Equiv.Perm (Fin n)

noncomputable section

variable {Ω : Type} [Fintype Ω]

/-- Uniform expectation on a finite sample space. -/
def E (f : Ω → ℝ) : ℝ := (∑ i, f i) / Fintype.card Ω

/-- Variance of a bit of mean p. -/
def variance (p : ℝ) := p * (1 - p)

/-- The first n positions in residue class i modulo h, starting at i. -/
def lane (n h i : ℕ) : Finset ℕ := (range n).image fun k => k * h + i

section

variable {ι : Type} (Y : ι → Ω → ℝ)

/-- Sum of the bits in a set of slots for one outcome. -/
def count (s : Finset ι) (ω : Ω) := ∑ i ∈ s, Y i ω

/-- Sum of the marginal bit variances in a set of slots. -/
def V (s : Finset ι) := ∑ i ∈ s, variance (E (Y i))

end

/-- A binary chain sort preserves the count and places all ones first. -/
structure ChainSort (s : Finset ℕ) (Y Z : ℕ → Ω → ℝ) : Prop where
  same : ∀ ω, count Y s ω = count Z s ω
  ordered : ∀ ω, ∀ i ∈ s, ∀ j ∈ s, i ≤ j → Z j ω ≤ Z i ω
  bits : ∀ i ∈ s, ∀ ω, Z i ω = 0 ∨ Z i ω = 1

/-- Total marginal variance in h chains of n rows each, including zero padding. -/
def U (n h : ℕ) (Y : ℕ → Ω → ℝ) := ∑ j ∈ range h, V Y (lane n h j)

end
end Uncertainty

open Uncertainty

/-- The permutation written as an array, extended by zero outside the input. -/
def arrayOf {n : ℕ} (p : Orders n) : Keys := fun i => if hi : i < n then (p ⟨i, hi⟩).val else 0

/-- Mean exchange count over all permutations for the same fixed gap table. -/
noncomputable def meanCost (n : ℕ) (H : List ℕ) :=
  (∑ p : Orders n, (cost n H (arrayOf p) : ℝ)) / Fintype.card (Orders n)

namespace Claim

/-- Insertion of one key by adjacent exchanges on its chain.
The fuel argument bounds the number of predecessor positions. -/
def insertAt (h : ℕ) : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0, _, a => (a, 0)
  | fuel + 1, i, a =>
    let u := a[i - h]?.getD 0
    let v := a[i]?.getD 0
    if h ≤ i ∧ v < u then
      let r := insertAt h fuel (i - h) ((a.set (i - h) v).set i u)
      (r.1, r.2 + 1)
    else (a, 0)

/-- Insertion sort each chain and return the output with its exchange count. -/
def pass (h : ℕ) (a : List ℕ) : List ℕ × ℕ :=
  (List.range a.length).foldl (fun (b, c) i =>
    let r := insertAt h i i b
    (r.1, c + r.2)) (a, 0)

/-- The identity array with ranks at positions 0, 5 and 8 cycled. -/
def cycle20 : List ℕ := (((List.range 20).set 0 8).set 5 0).set 8 5

/-- The identity array with positions 0 and 10 exchanged. -/
def trans20 : List ℕ := ((List.range 20).set 0 10).set 10 0

/-- Positive absolute distances of keys from their target slots in input order. -/
def displacements (a : List ℕ) : List ℕ :=
  ((List.range a.length).map fun i => let v := a[i]?.getD 0; i - v + (v - i)).filter (· != 0)

/-- Minimum number of summands from the gaps 2k−2, k and 1 in a sum equal to d. -/
def Minimum (k d m : ℕ) : Prop :=
  (∃ a b c : ℕ, (2 * k - 2) * a + k * b + c = d ∧ a + b + c = m) ∧
  ∀ a b c : ℕ, (2 * k - 2) * a + k * b + c = d → m ≤ a + b + c

end Claim
end Shellsort

namespace ShellsortChallenge

open Finset Shellsort Shellsort.Uncertainty Shellsort.Claim

/-- The score test selects exactly the keys at or below a threshold after sorting. -/
theorem cut {n h i t : ℕ} {a : Keys} (hi : i < n) :
    sort n h a i ≤ t ↔ 0 < score n h a i t :=
  by sorry

/-- An earlier gap order survives a later sort. -/
theorem preserve {n g : ℕ} {a : Keys} (ha : Ordered n g a) (h : ℕ) :
    Ordered n g (sort n h a) :=
  by sorry

/-- One pass counts precisely the inverted pairs of indices in a common residue class. -/
theorem pairs_card {h : ℕ} (a : Keys) (n : ℕ) (hh : 0 < h) :
    (((range n) ×ˢ (range n)).filter fun u =>
      u.1 < u.2 ∧ u.1 ≡ u.2 [MOD h] ∧ a u.2 < a u.1).card = exchanges n h a :=
  by sorry

/-- For any C and N, some n ≥ N and one table give C times the cost below np on every input. -/
theorem counterexample (C N : ℕ) :
    ∃ n H, N ≤ n ∧ Valid n H ∧ ∀ a, C * cost n H a < n * H.length :=
  by sorry

/-- One table gives separation from the ratio scale on every nonempty finite sample. -/
theorem mean_separation (C N : ℕ) :
    ∃ n H, N ≤ n ∧ Valid n H ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Keys),
      (C : ℝ) * ((∑ i, (cost n H (A i) : ℝ)) / Fintype.card ι) < scale n H :=
  by sorry

/-- Density and descent bound adjacent ratios, including the initial ratio from 2m. -/
theorem adjacent {m : ℕ} {H : List ℕ} (hd : Dense m H) (hv : Valid (2 * m) H) :
    (2 * m :: H).IsChain (fun a b => a ≤ 2 * b) :=
  by sorry

/-- For any c > 0 there are arbitrarily large even sizes with mean below c times the scale. -/
theorem half_separation (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      meanCost (2 * m) H < c * scale (2 * m) H :=
  by sorry

/-- The probability of reaching a fixed fraction of the scale can be arbitrarily small. -/
theorem half_tail (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) (N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      ((Finset.univ.filter fun p : Orders (2 * m) =>
        c * scale (2 * m) H ≤ cost (2 * m) H (arrayOf p)).card : ℝ) <
          ε * Fintype.card (Orders (2 * m)) :=
  by sorry

/-- A binary pass limits the decrease in the sum of marginal variances. -/
theorem lower_recurrence {Ω : Type} [Fintype Ω] [Nonempty Ω] [DistribLattice Ω]
    {Y Z : ℕ → Ω → ℝ} (hy : ∀ i, Monotone (Y i))
    (bit : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1) (hp : Antitone fun i => E (Y i))
    {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (hs : ∀ j ∈ range h, ChainSort (lane n h j) Y Z) :
    U n h Y / Real.sqrt (1 + 6 * U n h Y / h) ≤ U n h Z :=
  by sorry

/-- Finite lower bound for the mean over all input permutations. -/
theorem lower_bound {n : ℕ} {H : List ℕ} (hv : Valid n H) (hn : 64 ≤ n) (hp : 3 ≤ H.length) :
    let q := H.length - 1
    (n : ℝ) * q / 48 * (((n : ℝ) / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤ meanCost n H :=
  by sorry

/-- Uniform lower bound for logarithmically many passes with an explicit constant. -/
theorem lower_log {n : ℕ} {H : List ℕ} (hv : Valid n H) (hn : 4096 ≤ n) (hp : 3 ≤ H.length)
    {K : ℝ} (hk : 0 < K) (hl : (H.length : ℝ) ≤ K * Real.log n) :
    (n : ℝ) * H.length * ((n : ℝ) ^ (1 / ((H.length - 1 : ℕ) : ℝ))) ≤
      6144 * (4 * K + 1) ^ 2 * meanCost n H :=
  by sorry

/-- The cycle sorts with one exchange at gap 8, one at gap 5 and none at gap 1. -/
theorem exchange_trace :
    pass 8 cycle20 = (((List.range 20).set 0 5).set 5 0, 1) ∧
    pass 5 (pass 8 cycle20).1 = (List.range 20, 1) ∧
    pass 1 (List.range 20) = (List.range 20, 0) :=
  by sorry

/-- Nonzero displacements of the cycle and the transposition on twenty keys. -/
theorem distances :
    displacements cycle20 = [8, 5, 3] ∧ displacements trans20 = [10, 10] :=
  by sorry

/-- Shortest lengths of the same-sign sums for the cycle displacements. -/
theorem cycle_lengths (k : ℕ) (hk : 5 ≤ k) :
    Minimum k (2 * k - 2) 1 ∧ Minimum k k 1 ∧ Minimum k (k - 2) (k - 2) :=
  by sorry

/-- The shortest lengths sum to more than twice the actual exchange count. -/
theorem claim_i_fails :
    Minimum 5 8 1 ∧ Minimum 5 5 1 ∧ Minimum 5 3 3 ∧
    2 * ((pass 8 cycle20).2 + (pass 5 (pass 8 cycle20).1).2 +
      (pass 1 (List.range 20)).2) < 1 + 1 + 3 :=
  by sorry

/-- The shortest sum for 2k uses k twice, exceeding the strict coefficient limit. -/
theorem unique_shortest (k : ℕ) (hk : 5 ≤ k) :
    Minimum k (2 * k) 2 ∧
    (∀ a b c : ℕ, (2 * k - 2) * a + k * b + c = 2 * k → a + b + c ≤ 2 → a = 0 ∧ b = 2 ∧ c = 0) ∧
    2 * k > 2 * k - 2 :=
  by sorry

end ShellsortChallenge
