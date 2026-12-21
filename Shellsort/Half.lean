module

public import Shellsort.Rotation
public import Shellsort.Counterexample

@[expose] public section

namespace Shellsort

open Finset

/-- Inversions from a starting position of a genuine two-element chain. -/
lemma pair_inv {m d i : ℕ} (hi : 2 * d < i) (hi' : i < m - d) (a : Keys) :
    (inversions (2 * m) (m - d) (before m a d) i).card = swap m (i - d) d a := by
  have e : i + (m - d) = m + (i - d) := by omega
  have er : i - d + d = i := by omega
  unfold swap
  rw [er]
  have he : ∀ k, k ∈ inversions (2 * m) (m - d) (before m a d) i ↔
      k = 0 ∧ before m a d (m + (i - d)) < before m a d i := by
    intro k
    rw [inversions, mem_filter, mem_range]
    by_cases h : k = 0
    · subst k
      rw [zero_add, one_mul, e]
      omega
    have := Nat.mul_le_mul_right (m - d) (show 2 ≤ k + 1 by omega)
    omega
  split
  · have : inversions (2 * m) (m - d) (before m a d) i = {0} := by
      ext k
      rw [he, mem_singleton]
      tauto
    rw [this, card_singleton]
  · have : inversions (2 * m) (m - d) (before m a d) i = ∅ := by
      ext k
      rw [he]
      simp_all
    rw [this, card_empty]

lemma pass_split {m d : ℕ} (hd : 3 * d < m) (a : Keys) :
    exchanges (2 * m) (m - d) (before m a d) ≤
    8 * d + 2 + ∑ k ∈ range (m - d - (2 * d + 1)), swap m (d + 1 + k) d a := by
  let f := fun i => (inversions (2 * m) (m - d) (before m a d) i).card
  have short : ∀ i, f i ≤ 2 := by
    intro i
    apply le_trans _ (card_range 2).le
    apply card_le_card
    intro k hk
    obtain ⟨_, hk, _⟩ := mem_filter.mp hk
    rw [mem_range]
    by_contra! h
    have := Nat.mul_le_mul_right (m - d) (show 3 ≤ k + 1 by omega)
    omega
  have E : (∑ i ∈ range (2 * m), f i) = ∑ i ∈ range (m + d), f i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨_, hk, _⟩ := mem_filter.mp hk
    have : m - d ≤ (k + 1) * (m - d) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have A : ∑ i ∈ range (2 * d + 1), f i ≤ (2 * d + 1) * 2 := by
    simpa using sum_le_sum (s := range (2 * d + 1)) (fun i _ => short i)
  have B : ∑ i ∈ range (2 * d), f (m - d + i) ≤ 2 * d * 2 := by
    simpa using sum_le_sum (s := range (2 * d)) (fun i _ => short (m - d + i))
  have C : (∑ k ∈ range (m - d - (2 * d + 1)), f (2 * d + 1 + k)) =
      ∑ k ∈ range (m - d - (2 * d + 1)), swap m (d + 1 + k) d a := by
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold f
    rw [pair_inv (by omega) (by omega), show 2 * d + 1 + k - d = d + 1 + k by omega]
  change (∑ i ∈ range (2 * m), f i) ≤ _
  rw [E, show m + d = m - d + 2 * d by omega, sum_range_add]
  have D := sum_range_add f (2 * d + 1) (m - d - (2 * d + 1))
  rw [show 2 * d + 1 + (m - d - (2 * d + 1)) = m - d by omega, C] at D
  omega

abbrev pop (m : ℕ) := Fintype.card (Inputs m)

theorem pass_total {m d : ℕ} (hd : 3 * d < m) :
    (d + 1) * (∑ p : Inputs m, exchanges (2 * m) (m - d) (before m (keys p) d)) ≤
      ((d + 1) * (8 * d + 2) + m) * pop m := by
  let l := m - d - (2 * d + 1)
  have B : (d + 1) * (∑ k ∈ range l, ∑ p : Inputs m, swap m (d + 1 + k) d (keys p)) ≤ m * pop m := by
    rw [mul_sum]
    apply le_trans (b := ∑ _k ∈ range l, pop m)
    · apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      unfold l at hk
      exact pair_bound (by omega) (by omega)
    · simp only [sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by unfold l; omega)
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (s := univ)
    (fun p _ => pass_split hd (keys p))))
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_comm, mul_add]
  change (d + 1) * (pop m * (8 * d + 2)) + _ ≤ _
  rw [add_mul ((d + 1) * (8 * d + 2)) m, mul_assoc (d + 1) (8 * d + 2), mul_comm (8 * d + 2)]
  exact Nat.add_le_add_left B _

end Shellsort
