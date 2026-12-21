module

public import Shellsort.Chains
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Shellsort

open Finset

variable {n h i : ℕ}

def pairs (n h : ℕ) (a : Keys) :=
  ((range n) ×ˢ (range n)).filter fun u =>
    u.1 < u.2 ∧ u.1 ≡ u.2 [MOD h] ∧ a u.2 < a u.1

lemma pairs_card (a : Keys) (n : ℕ) (hh : 0 < h) :
    (pairs n h a).card = exchanges n h a := by
  rw [pairs, card_filter, sum_product, exchanges]
  apply sum_congr rfl
  intro i _
  simp only [← card_filter]
  symm
  apply card_bij (fun d _ => i + (d + 1) * h)
  · intro d hd
    obtain ⟨_, hl, hx⟩ := mem_filter.mp hd
    change _ ∈ (range n).filter (fun j => i < j ∧ i ≡ j [MOD h] ∧ a j < a i)
    have : 0 < (d + 1) * h := Nat.mul_pos (by omega) hh
    exact mem_filter.mpr ⟨mem_range.mpr hl, by omega, by simp [Nat.ModEq], hx⟩
  · intro d _ e _ he
    have := Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel he)
    omega
  · intro j hj
    obtain ⟨hr, hl, hm, hx⟩ := mem_filter.mp hj
    change i < j at hl
    change i ≡ j [MOD h] at hm
    obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hl.le).mp hm
    rw [mem_range] at hr
    rw [Nat.mul_comm] at hd
    have hb := Nat.le_mul_of_pos_right d hh
    cases d with
    | zero => simp at hd; omega
    | succ d =>
      have he : i + (d + 1) * h = j := by omega
      exact ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [he]; exact ⟨hr, hx⟩⟩, he⟩

def flip (i h j : ℕ) := if j = i then i + h else if j = i + h then i else j

lemma flip_inv (i h j : ℕ) : flip i h (flip i h j) = j := by
  unfold flip
  split_ifs <;> omega

lemma flip_lt (hi : i + h < n) {j : ℕ} (hj : j < n) : flip i h j < n := by
  unfold flip
  split_ifs <;> omega

lemma flip_mod (i h j : ℕ) : flip i h j ≡ j [MOD h] := by
  unfold flip
  split_ifs with h₁ h₂
  · subst j; simp
  · subst j; simp [Nat.ModEq]
  · exact Nat.ModEq.refl _

lemma flip_order {j k : ℕ} (hm : j ≡ k [MOD h]) (hl : j < k) (hne : (j, k) ≠ (i, i + h)) :
    flip i h j < flip i h k := by
  have := hm.add_le_of_lt hl
  simp only [ne_eq, Prod.mk.injEq] at hne
  unfold flip
  split_ifs <;> omega

/-- Exactly one inversion disappears under an adjacent inverted chain swap. -/
lemma exchange_drop {a : Keys} (hh : 0 < h) (hi : i + h < n) (hx : a (i + h) < a i) :
    exchanges n h (a ∘ flip i h) + 1 = exchanges n h a := by
  have hm : (i, i + h) ∈ pairs n h a :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr hi⟩,
      by dsimp; omega, by simp [Nat.ModEq], hx⟩
  rw [← pairs_card _ _ hh, ← pairs_card a _ hh, ← card_erase_add_one hm]
  congr 1
  apply card_bij' (fun u _ => (flip i h u.1, flip i h u.2))
    (fun u _ => (flip i h u.1, flip i h u.2))
  · rintro ⟨j, k⟩ hu
    simp only [pairs, mem_filter, mem_product, mem_range, Function.comp_apply] at hu
    obtain ⟨⟨hj, hk⟩, hl, he, ht⟩ := hu
    have hne : (j, k) ≠ (i, i + h) := by
      rintro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [flip, hh.ne'] at ht
      omega
    apply mem_erase.mpr
    refine ⟨?_, mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (flip_lt hi hj), mem_range.mpr (flip_lt hi hk)⟩,
      flip_order he hl hne, (flip_mod i h j).trans (he.trans (flip_mod i h k).symm), ht⟩⟩
    intro eq
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
    unfold flip at e₁ e₂
    split_ifs at e₁ e₂ <;> omega
  · rintro ⟨j, k⟩ hu
    simp only [mem_erase, pairs, mem_filter, mem_product, mem_range] at hu
    obtain ⟨hne, ⟨hj, hk⟩, hl, he, ht⟩ := hu
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (flip_lt hi hj), mem_range.mpr (flip_lt hi hk)⟩, flip_order he hl hne,
      (flip_mod i h j).trans (he.trans (flip_mod i h k).symm), by simpa [flip_inv] using ht⟩
  · rintro ⟨j, k⟩ _
    simp [flip_inv]
  · rintro ⟨j, k⟩ _
    simp [flip_inv]

lemma along {a : Keys} (ha : Ordered n h a) {u v : ℕ} (hv : v < n)
    (hm : u ≡ v [MOD h]) (hle : u ≤ v) : a u ≤ a v := by
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  have he : v = u + h * d := by omega
  subst v
  clear hm hd hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hv ⊢
    exact (ih (by omega)).trans (ha _ hv)

lemma ordered_fixed {a : Keys} (ha : Ordered n h a) : sort n h a = a := by
  funext i
  by_cases hi : i < n
  · have eq : ∀ t, sort n h a i ≤ t ↔ a i ≤ t := by
      intro t
      rw [cut hi]
      constructor
      · intro ht
        by_contra! hlt
        apply ht.not_ge
        apply sum_nonpos
        intro j hj
        rw [mem_range] at hj
        unfold term
        split
        · rename_i hd
          by_cases le : i ≤ j
          · have := along ha hj (Nat.modEq_iff_dvd.mpr hd) le
            split_ifs <;> omega
          · split_ifs <;> omega
        · exact le_rfl
      · intro he
        apply lt_of_lt_of_le (b := term h a i t i)
        · simp [term, he]
        apply single_le_sum (f := term h a i t) _ (mem_range.mpr hi)
        intro j _
        unfold term
        split
        · rename_i hd
          by_cases lt : j < i
          · have := along ha hi (Nat.modEq_iff_dvd.mpr hd).symm lt.le
            split_ifs <;> omega
          · split_ifs <;> omega
        · exact le_rfl
    exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)
  · simp [sort, hi]

lemma sort_flip (a : Keys) (hh : 0 < h) (hi : i + h < n) :
    sort n h (a ∘ flip i h) = sort n h a := by
  have eq : ∀ j t, score n h (a ∘ flip i h) j t = score n h a j t := by
    intro j t
    unfold score
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have sub : ({i, i + h} : Finset ℕ) ⊆ range n := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rw [mem_range]
      omega
    have H := sum_subset (f := fun k => term h (a ∘ flip i h) j t k - term h a j t k) sub (by
      intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [term, flip, hk.1, hk.2])
    have e : ((h : ℤ) ∣ ((i + h : ℕ) : ℤ) - j) ↔ ((h : ℤ) ∣ (i : ℤ) - j) := by
      rw [← Nat.modEq_iff_dvd, ← Nat.modEq_iff_dvd]
      simp [Nat.ModEq]
    rw [← H, sum_pair (by omega : i ≠ i + h)]
    simp only [term, Function.comp_apply, flip, ite_true, ite_eq_right (by omega : i + h ≠ i), e]
    split_ifs <;> omega
  funext j
  by_cases hj : j < n
  · exact le_antisymm ((cut hj).mpr (by rw [eq]; exact (cut hj).mp le_rfl))
      ((cut hj).mpr (by rw [← eq]; exact (cut hj).mp le_rfl))
  · simp [sort, hj, flip, show j ≠ i by omega, show j ≠ i + h by omega]

end Shellsort
