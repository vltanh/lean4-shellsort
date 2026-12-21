module

public import Shellsort.SortedBits

/-! All cuts are coupled by applying the same exchanges to each of them.
A swap can change the Hamming error only at cuts between its two slots. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset Real

noncomputable section

variable {Ω : Type}
abbrev Bits (Ω : Type) := ℕ → ℕ → Ω → ℝ

def err (k i : ℕ) (x : ℝ) := if i < k then 1 - x else x

def errors (n : ℕ) (c : Finset ℕ) (A : ℕ → ℕ → ℝ) :=
  ∑ k ∈ c, ∑ i ∈ range n, err k i (A k i)

/-- An exchange moves all threshold bits together. -/
inductive Moves (n h : ℕ) : (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ) → ℕ → Prop
  | done (A) : Moves n h A A 0
  | step {A B D x} (i : ℕ) (hi : i + h < n) (hh : 0 < h)
      (left : ∀ k, A k i = B k (i + h)) (right : ∀ k, A k (i + h) = B k i)
      (rest : ∀ k j, j ≠ i → j ≠ i + h → A k j = B k j)
      (tail : Moves n h B D x) : Moves n h A D (x + 1)

lemma Moves.charge {n h x : ℕ} {A D : ℕ → ℕ → ℝ} (run : Moves n h A D x)
    (c : Finset ℕ) (bits : ∀ k ∈ c, ∀ i, A k i = 0 ∨ A k i = 1) :
    errors n c A ≤ 2 * h * x + errors n c D := by
  induction run with
  | done => simp
  | @step A B D x i hi hh left right rest tail ih =>
    have bb : ∀ k ∈ c, ∀ j, B k j = 0 ∨ B k j = 1 := by
      intro k hk j
      by_cases he : j = i
      · rw [he, ← right]
        exact bits k hk _
      by_cases he' : j = i + h
      · rw [he', ← left]
        exact bits k hk _
      rw [← rest _ _ he he']
      exact bits k hk _
    have one : ∀ k ∈ c,
        ∑ j ∈ range n, (err k j (A k j) - err k j (B k j)) ≤
          if i < k ∧ k ≤ i + h then (2 : ℝ) else 0 := by
      intro k hk
      let s : Finset ℕ := {i, i + h}
      have hs : s ⊆ range n := by
        intro j hj
        simp only [s, mem_insert, mem_singleton] at hj
        rw [mem_range]
        omega
      have he : (∑ j ∈ s, (err k j (A k j) - err k j (B k j))) =
          ∑ j ∈ range n, (err k j (A k j) - err k j (B k j)) := by
        apply sum_subset hs
        intro j _ hj
        simp only [s, mem_insert, mem_singleton, not_or] at hj
        rw [rest _ _ hj.1 hj.2, sub_self]
      rw [← he, show s = {i, i + h} by rfl, sum_pair (by omega : i ≠ i + h), ← right, ← left]
      unfold err
      have hl : 0 ≤ A k i := by rcases bits k hk i with a|a <;> linarith
      have hr : A k (i + h) ≤ 1 := by rcases bits k hk (i + h) with a|a <;> linarith
      split_ifs <;> first | omega | linarith
    have H := sum_le_sum one
    simp only [sum_sub_distrib] at H
    rw [← sum_filter, sum_const, nsmul_eq_mul] at H
    have cnt : (c.filter (fun k => i < k ∧ k ≤ i + h)).card ≤ h := by
      apply le_trans _ (card_range h).le
      apply card_le_card_of_injOn (fun k => k - (i + 1))
      · intro k hk
        obtain ⟨_, u, v⟩ := mem_filter.mp hk
        exact mem_range.mpr (show k - (i + 1) < h by omega)
      · intro k hk l hl he
        obtain ⟨_, u, v⟩ := mem_filter.mp hk
        obtain ⟨_, u', v'⟩ := mem_filter.mp hl
        dsimp only at he
        omega
    have cnt' : ((c.filter (fun k => i < k ∧ k ≤ i + h)).card : ℝ) ≤ h := by exact_mod_cast cnt
    rw [Nat.cast_succ]
    unfold errors at *
    linarith only [H, cnt', ih bb]

variable [Fintype Ω] [Nonempty Ω]

def loss (n : ℕ) (c : Finset ℕ) (Y : Bits Ω) :=
  E fun ω => errors n c (fun k i => Y k i ω)

def mass (n : ℕ) (Y : ℕ → Ω → ℝ) := ∑ i ∈ range n, variance (E (Y i))

structure Regular (n : ℕ) (Y : ℕ → Ω → ℝ) [DistribLattice Ω] : Prop where
  bits : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1
  isotone : ∀ i, Monotone (Y i)
  means : Antitone fun i => E (Y i)
  pad : ∀ i, n ≤ i → ∀ ω, Y i ω = 0

lemma rows (v : ℕ → ℝ) (h n : ℕ) :
    (∑ j ∈ range h, ∑ k ∈ range n, v (k * h + j)) = ∑ i ∈ range (n * h), v i := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

variable [DistribLattice Ω] {Y Z : Bits Ω} {n h : ℕ} {c : Finset ℕ}

lemma Regular.flat {A : ℕ → Ω → ℝ} (hy : Regular n A) (hh : 0 < h) :
    U n h A = mass n A := by
  unfold U V mass
  simp_rw [sum_lane (fun i => variance (E (A i))) hh]
  rw [rows (fun i => variance (E (A i)))]
  symm
  apply sum_subset (range_mono (Nat.le_mul_of_pos_right _ hh))
  intro i _ hi
  have hz : A i = fun _ => 0 := funext (hy.pad i (by simpa using hi))
  rw [hz, const, variance, zero_mul]

omit [DistribLattice Ω] in
lemma loss_lower :
    (∑ k ∈ c, mass n (Y k)) ≤ loss n c Y := by
  unfold loss errors
  simp only [average_sum]
  apply sum_le_sum
  intro k hk
  apply sum_le_sum
  intro i _
  unfold err variance
  by_cases hki : i < k
  · simp only [ite_eq_left hki, sub, const]
    nlinarith [sq_nonneg (1 - E (Y k i))]
  · simp only [ite_eq_right hki]
    nlinarith [sq_nonneg (E (Y k i))]

omit [Nonempty Ω] in
lemma loss_charge (hy : ∀ k ∈ c, Regular n (Y k)) (x : Ω → ℕ)
    (mov : ∀ ω, Moves n h (fun k i => Y k i ω) (fun k i => Z k i ω) (x ω)) :
    loss n c Y ≤ 2 * h * E (fun ω => (x ω : ℝ)) + loss n c Z := by
  have H := mono (f := fun ω => errors n c (fun k i => Y k i ω))
    (g := fun ω => 2 * h * (x ω : ℝ) + errors n c (fun k i => Z k i ω))
    (fun ω => (mov ω).charge c fun k hk i => (hy k hk).bits i ω)
  rw [add, mul] at H
  exact H

end
end Shellsort.Uncertainty
