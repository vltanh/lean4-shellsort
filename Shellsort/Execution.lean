module

public import Shellsort.Transport
public import Shellsort.Bridge

/-! The only statistical data needed about the initial words are a shift
coupling, monotonicity, central means and a count second moment. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

variable {Ω : Type} {n h q : ℕ} {c : Finset ℕ} {Y Z : Bits Ω} {w X : ℝ}

structure Stage (n h : ℕ) (c : Finset ℕ) (Y Z : Bits Ω) (x : Ω → ℕ) : Prop where
  positive : 0 < h
  output : ∀ k ∈ c, Word n (Z k)
  sorts : ∀ k ∈ c, ∀ j ∈ range h, ChainSort (lane n h j) (Y k) (Z k)
  moves : ∀ ω, Moves n h (fun k i => Y k i ω) (fun k i => Z k i ω) (x ω)

lemma Moves.conserve {x : ℕ} {A B : ℕ → ℕ → ℝ} (m : Moves n h A B x) (k : ℕ) :
    ∑ i ∈ range n, A k i = ∑ i ∈ range n, B k i := by
  induction m with
  | done => rfl
  | @step A B D x i hi hh left right rest tail ih =>
    rw [← ih, ← sub_eq_zero, ← sum_sub_distrib]
    have sub : ({i, i + h} : Finset ℕ) ⊆ range n := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rw [mem_range]
      omega
    have H := sum_subset (f := fun j => A k j - B k j) sub (by
      intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      rw [rest k j hj.1 hj.2, sub_self])
    rw [← H, sum_pair (by omega : i ≠ i + h), left, right]
    ring

variable {x : Ω → ℕ}

lemma Stage.terminal (a : Stage n 1 c Y Z x) (k : ℕ) (hk : k ∈ c) (hl : k ≤ n)
    (ω : Ω) :
    (∑ i ∈ range n, err k i (Z k i ω)) ^ 2 = ((∑ i ∈ range n, Y k i ω) - k) ^ 2 := by
  have he : (∑ i ∈ range n, Y k i ω) = ∑ i ∈ range n, Z k i ω :=
    (a.moves ω).conserve k
  rw [he]
  have s := a.sorts k hk 0 (mem_range.mpr (by decide))
  have e : lane n 1 0 = range n := by simp [lane]
  rw [e] at s
  have H : (∑ i ∈ range n, (if i < k then (1 : ℝ) else 0)) = k := by
    have eq : (range n).filter (· < k) = range k := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, eq]
    simp
  rcases (a.output k hk).bits k ω with hz|hz
  · have E : ∀ i ∈ range n, err k i (Z k i ω) = (if i < k then 1 else 0) - Z k i ω := by
      intro i hi
      unfold err
      split
      · rfl
      · rename_i hn
        have hh := s.ordered ω k (mem_range.mpr (by have := mem_range.mp hi; omega)) i hi (by omega)
        linarith [(a.output k hk).bounds i ω |>.1]
    rw [sum_congr rfl E, sum_sub_distrib, H]
    ring
  · have hkn : k < n := by
      by_contra! H
      have := (a.output k hk).pad k H ω
      linarith
    have E : ∀ i ∈ range n, err k i (Z k i ω) = Z k i ω - (if i < k then 1 else 0) := by
      intro i hi
      unfold err
      split
      · rename_i hlt
        have hh := s.ordered ω i hi k (mem_range.mpr hkn) hlt.le
        linarith [(a.output k hk).bounds i ω |>.2]
      · ring
    rw [sum_congr rfl E, sum_sub_distrib, H]

variable [Fintype Ω] [Nonempty Ω]

inductive Execution (n : ℕ) (c : Finset ℕ) : ℝ → Bits Ω → ℕ → ℝ → Prop
  | last {w : ℝ} {Y Z : Bits Ω} {x : Ω → ℕ} (hw : w ≤ 1) (p : Stage n 1 c Y Z x) :
      Execution n c w Y 0 (E fun ω => (x ω : ℝ))
  | step {w : ℝ} {Y Z : Bits Ω} {h : ℕ} {x : Ω → ℕ} {q : ℕ} {X : ℝ}
      (hw : w ≤ (h : ℝ)⁻¹) (p : Stage n h c Y Z x)
      (next : Execution n c (h : ℝ)⁻¹ Z q X) :
      Execution n c w Y (q + 1) (E (fun ω => (x ω : ℝ)) + X)

def Concentrated (n : ℕ) (c : Finset ℕ) (Y : Bits Ω) :=
  ∀ k ∈ c, E (fun ω => ((∑ i ∈ range n, Y k i ω) - k) ^ 2) ≤ n / 4

variable [DistribLattice Ω] {ρ : Equiv.Perm Ω}

omit [Nonempty Ω] in
lemma Execution.run (r : Execution n c w Y q X) (hc : ∀ k ∈ c, k ≤ n)
    (hs : ∀ k ∈ c, Shifted n (Y k) ρ) (hv : Concentrated n c Y) :
    Run n c w Y q X := by
  induction r with
  | @last w Y Z x hw p =>
    refine Run.last hw ⟨p.positive, fun k hk => (hs k hk).regular, p.sorts, p.moves⟩ ?_
    intro k hk
    simp_rw [p.terminal k hk (hc k hk)]
    exact hv k hk
  | @step w Y Z h x q X hw p next ih =>
    refine Run.step hw ⟨p.positive, fun k hk => (hs k hk).regular, p.sorts, p.moves⟩
      (ih (fun k hk => (hs k hk).after p.positive (p.output k hk) (p.sorts k hk)) ?_)
    intro k hk
    have H : ∀ ω, (∑ i ∈ range n, Z k i ω) = ∑ i ∈ range n, Y k i ω :=
      fun ω => ((p.moves ω).conserve k).symm
    simp_rw [H]
    exact hv k hk

/-- A lower bound on the actual number of exchanges in the coupled cut model.
All distributional hypotheses are on the input, before any pass is run. -/
theorem Execution.bound (r : Execution n c 0 Y q X) (hn : 64 ≤ n) (hq : 2 ≤ q)
    (hsize : (n : ℝ) ≤ 2 * c.card) (hc : ∀ k ∈ c, k ≤ n)
    (hs : ∀ k ∈ c, Shifted n (Y k) ρ) (hv : Concentrated n c Y)
    (initial : ∀ k ∈ c, ∀ i < n, 1 / 5 ≤ E (Y k i) ∧ E (Y k i) ≤ 4 / 5) :
    (n : ℝ) * q / 48 * (((n : ℝ) / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤ X :=
  exchange_bound (r.run hc hs hv) hn hq hsize initial

end
end Shellsort.Uncertainty
