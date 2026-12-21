module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.ModEq

/-! # Chain sorts, gap tables and binary threshold counts -/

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
