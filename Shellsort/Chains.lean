module

public import Shellsort.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Chain sorting by order statistics. Only the first n positions are used.
The exchange cost counts inversions in the input to each chain sort. -/

@[expose] public section

namespace Shellsort

open Finset

open Classical in
theorem cut {n h i t : ℕ} {a : Keys} (hi : i < n) :
    sort n h a i ≤ t ↔ 0 < score n h a i t := by
  rw [sort, dite_eq_left hi]
  refine ⟨fun ht => lt_of_lt_of_le (Nat.find_spec (exists_cut n h a hi)) ?_,
    Nat.find_min' (exists_cut n h a hi)⟩
  apply sum_le_sum
  intro j _
  unfold term
  split_ifs <;> omega

theorem ordered_sort {n g h : ℕ} (a : Keys) (hg : (h : ℤ) ∣ (g : ℤ)) :
    Ordered n g (sort n h a) := by
  intro i hi
  apply (cut (by omega : i < n)).mpr
  apply lt_of_lt_of_le ((cut (a := a) (h := h) hi).mp le_rfl)
  apply sum_le_sum
  intro j _
  have he : ((h : ℤ) ∣ (j : ℤ) - ↑(i + g : ℕ)) ↔ ((h : ℤ) ∣ (j : ℤ) - i) := by
    rw [Nat.cast_add, ← sub_sub]
    exact ⟨fun hd => by simpa using dvd_add hd hg, fun hd => dvd_sub hd hg⟩
  unfold term
  rw [if_congr he rfl rfl]
  split_ifs <;> omega

theorem preserve {n g : ℕ} {a : Keys} (ha : Ordered n g a) (h : ℕ) :
    Ordered n g (sort n h a) := by
  intro i hi
  let t := sort n h a (i + g)
  apply (cut (by omega : i < n)).mpr
  apply lt_of_lt_of_le ((cut hi).mp (le_refl t))
  unfold score
  conv_lhs => rw [show n = g + (n - g) by omega, sum_range_add]
  have h₁ : ∑ j ∈ range g, term h a (i + g) t j ≤ 0 := by
    apply sum_nonpos
    intro j hj
    rw [mem_range] at hj
    unfold term
    split_ifs <;> omega
  apply le_trans (add_le_of_nonpos_left h₁)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le n g)) (f := term h a i t) ?_)
  · apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    have ha' := ha j (by omega)
    rw [Nat.add_comm j g] at ha'
    have eq : (↑(g + j : ℕ) : ℤ) - ↑(i + g : ℕ) = (j : ℤ) - i := by omega
    unfold term
    rw [eq]
    split_ifs <;> omega
  · intro j _ hj
    rw [mem_range] at hj
    unfold term
    split_ifs <;> omega

theorem short_chains {n h b c : ℕ} (a : Keys) (hc : n ≤ (c + 1) * h)
    (hb : n ≤ b + h) : exchanges n h a ≤ b * c := by
  let f := fun i => (inversions n h a i).card
  have sub : ∀ i, inversions n h a i ⊆ range c := by
    intro i d hd
    obtain ⟨_, hd, _⟩ := mem_filter.mp hd
    rw [mem_range]
    by_contra! h'
    have := Nat.mul_le_mul_right h (show c + 1 ≤ d + 1 by omega)
    omega
  have bound : ∀ i ∈ range n, f i ≤ if i < b then c else 0 := by
    intro i _
    split
    · exact (card_le_card (sub i)).trans_eq (card_range _)
    · have he : inversions n h a i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        obtain ⟨_, hd, _⟩ := mem_filter.mp hd
        have : h ≤ (d + 1) * h := Nat.le_mul_of_pos_left h (Nat.succ_pos d)
        omega
      simp [f, he]
  refine (sum_le_sum bound).trans ?_
  rw [← sum_filter, sum_const]
  change _ * c ≤ _
  apply Nat.mul_le_mul_right
  apply le_trans _ (card_range b).le
  exact card_le_card (fun i hi => mem_range.mpr (mem_filter.mp hi).2)

theorem two_three {n h : ℕ} {a : Keys} (h₂ : Ordered n (2 * h) a)
    (h₃ : Ordered n (3 * h) a) : exchanges n h a ≤ n := by
  have key : ∀ k : ℕ, 2 ≤ k → Ordered n (k * h) a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases he : k = 2
      · exact he.symm ▸ h₂
      by_cases ht : k = 3
      · exact ht.symm ▸ h₃
      have e : k * h = 2 * h + (k - 2) * h := by rw [← Nat.add_mul, Nat.add_sub_of_le hk]
      intro i hi
      rw [e, ← Nat.add_assoc] at hi ⊢
      exact (h₂ i (by omega)).trans (ih (k - 2) (by omega) (by omega) _ hi)
  apply le_trans (b := ∑ _i ∈ range n, 1)
  · apply sum_le_sum
    intro i _
    apply le_trans _ (card_range 1).le
    apply card_le_card
    intro d hd
    obtain ⟨_, hd, hx⟩ := mem_filter.mp hd
    rw [mem_range]
    by_contra! hn
    exact hx.not_ge (key (d + 1) (by omega) i hd)
  · simp

end Shellsort
