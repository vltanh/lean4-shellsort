module

public import Shellsort.Transport
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

abbrev Draws (n : ℕ) := Fin n → Fin n
variable {n : ℕ}

def beforeSet (a : Draws n) (i : Fin n) :=
  univ.filter fun j => a i < a j ∨ a i = a j ∧ j < i

def position (a : Draws n) (i : Fin n) : Fin n :=
  ⟨(beforeSet a i).card, by
    apply lt_of_lt_of_eq _ (show (univ : Finset (Fin n)).card = n by simp)
    exact card_lt_card ⟨subset_univ _, fun h => by
      have := h (mem_univ i)
      simp [beforeSet] at this⟩⟩

lemma position_lt (a : Draws n) {i j : Fin n} (h : a j < a i ∨ a j = a i ∧ i < j) :
    position a i < position a j := by
  change (beforeSet a i).card < (beforeSet a j).card
  apply card_lt_card
  constructor
  · intro k hk
    simp only [beforeSet, mem_filter, mem_univ, true_and] at hk ⊢
    omega
  · intro he
    have := he (show i ∈ beforeSet a j from mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [beforeSet] at this

/-- Ties are broken by slot index before randomizing the slots. -/
def ranks (a : Draws n) : Orders n :=
  Equiv.ofBijective (position a) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j he
    by_contra h
    rcases (show (a j < a i ∨ a j = a i ∧ i < j) ∨ (a i < a j ∨ a i = a j ∧ j < i) by
      omega) with h|h
    · exact (position_lt a h).ne he
    · exact (position_lt a h).ne he.symm, rfl⟩)

def high (a : Draws n) (k : ℕ) := univ.filter fun i => n - k ≤ (a i).val

lemma rank_cut (a : Draws n) (k : ℕ) (i : Fin n) :
    (ranks a i).val < (high a k).card ↔ n - k ≤ (a i).val := by
  change (beforeSet a i).card < _ ↔ _
  constructor
  · intro h
    by_contra hl
    apply h.not_ge
    apply card_le_card
    intro j hj
    simp only [high, beforeSet, mem_filter, mem_univ, true_and] at hj ⊢
    omega
  intro h
  apply card_lt_card
  constructor
  · intro j hj
    simp only [high, beforeSet, mem_filter, mem_univ, true_and] at hj ⊢
    omega
  · intro he
    have := he (show i ∈ high a k from mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [beforeSet] at this

def reindex (r : Orders n) : Equiv.Perm (Draws n) where
  toFun a := fun i => a (r.symm i)
  invFun a := fun i => a (r i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

def randomized (r : Orders n) (a : Draws n) := ranks (reindex r a) * r

lemma averaging (X : Orders n → ℝ) {b : ℝ}
    (h : ∀ r : Orders n, b ≤ E (fun a => X (randomized r a))) : b ≤ E X := by
  let : Nonempty (Draws n) := ⟨id⟩
  have h₁ : ∀ r : Orders n, b ≤ E (fun a => X (ranks a * r)) := by
    intro r
    have H := h r
    unfold E at *
    rw [← Equiv.sum_comp (reindex r) (fun a => X (ranks a * r))]
    exact H
  have H := mono (f := fun _ : Orders n => b) (g := fun r => E (fun a => X (ranks a * r))) h₁
  rw [const] at H
  have eq : E (fun r => E (fun a => X (ranks a * r))) =
      E (fun _ : Draws n => E X) := by
    have aux : ∀ a : Draws n, ∑ r : Orders n, X (ranks a * r) = ∑ r, X r :=
      fun a => Equiv.sum_comp (Equiv.mulLeft (ranks a)) X
    unfold E
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    simp only [aux]
    ring
  rw [eq, const] at H
  exact H

def draws (n : ℕ) : Bits (Draws n) := fun k i a =>
  if hi : i < n then (if n - k ≤ (a ⟨i, hi⟩).val then 1 else 0) else 0

variable [NeZero n]

def cycle (n : ℕ) [NeZero n] : Orders n where
  toFun i := ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩
  invFun i := ⟨if 0 < i.val then i.val - 1 else n - 1, by split <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega

theorem draws_shift (k : ℕ) : Shifted n (draws n k) (reindex (cycle n)) := by
  constructor
  · constructor
    · intro i a
      unfold draws
      split_ifs <;> simp
    · intro i hi a
      exact dite_eq_right (by omega)
  · intro i a b h
    unfold draws
    split
    · rename_i hi
      have hm : (a ⟨i, hi⟩).val ≤ (b ⟨i, hi⟩).val := h ⟨i, hi⟩
      split_ifs <;> norm_num
      rename_i ha hb
      exact hb (ha.trans hm)
    · exact le_rfl
  · intro i a
    by_cases hi : i + 1 < n
    · have h : (cycle n).symm ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
        apply Fin.ext
        simp [cycle]
      simp [draws, hi, show i < n by omega, reindex, h]
    · rw [draws, dite_eq_right hi, draws]
      split_ifs <;> norm_num

def central (n : ℕ) := Icc (n / 4) (3 * n / 4)

lemma central_size (n : ℕ) : (n : ℝ) ≤ 2 * (central n).card := by
  exact_mod_cast (show n ≤ 2 * (central n).card by rw [central, Nat.card_Icc]; omega)

end
end Shellsort.Uncertainty
