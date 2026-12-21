module

public import Shellsort.Association
public import Mathlib.Analysis.Real.Sqrt

/-! A quartic minorant bounds the expected absolute difference of independent sums. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset Real

noncomputable section

def Minor (φ : ℝ → ℝ) (A B : ℝ) := ∀ x, B + A * x ^ 2 - x ^ 4 ≤ φ x
lemma advance {p A B : ℝ} {φ : ℝ → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : Minor φ A B) :
    Minor (mix p φ) (A - 12 * variance p) (B + (2 * A - 2) * variance p) := by
  intro x
  have hm : 0 ≤ 1 - p := by linarith
  have bound : ∀ y, (1 - p) * (B + A * y ^ 2 - y ^ 4) + p * (B + A * (y + 1) ^ 2 - (y + 1) ^ 4) ≤
      (1 - p) * φ y + p * φ (y + 1) := fun y => add_le_add
        (mul_le_mul_of_nonneg_left (h y) hm) (mul_le_mul_of_nonneg_left (h _) hp)
  have H := add_le_add (mul_le_mul_of_nonneg_left (bound x) hm)
    (mul_le_mul_of_nonneg_left (bound (x - 1)) hp)
  rw [sub_add_cancel] at H
  apply le_trans _ H
  unfold variance
  exact le_of_eq (by ring)

lemma start_minor {a : ℝ} (ha : 0 ≤ a) :
    Minor (fun x => 2 * a ^ 3 * |x|) (3 * a ^ 2) 0 := by
  intro x
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - a)))
    (show 0 ≤ |x| + 2 * a by positivity)
  have e : |x| ^ 4 = x ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul x, sq_abs]
  linarith only [h, e, congrArg (fun y => a ^ 2 * y) (sq_abs x)]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] [DistribLattice Ω]
variable {ι : Type} (Y : ι → Ω → ℝ)

def cross (s : Finset ι) := (V Y s) ^ 2 - ∑ i ∈ s, (variance (E (Y i))) ^ 2

variable (hy : ∀ i, Monotone (Y i)) (bit : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1)

include bit in
omit [DistribLattice Ω] in
lemma prob (i : ι) : 0 ≤ E (Y i) ∧ E (Y i) ≤ 1 := by
  constructor
  · rw [← const (Ω := Ω) 0]
    exact mono fun ω => by rcases bit i ω with h|h <;> simp [h]
  · rw [← const (Ω := Ω) 1]
    exact mono fun ω => by rcases bit i ω with h|h <;> simp [h]

include hy bit in
lemma moment (s : Finset ι) {A B : ℝ} {φ : ℝ → ℝ} (hc : Conv φ) (h : Minor φ A B) :
    B + (2 * A - 2) * V Y s - 12 * cross Y s ≤ pair φ (count Y s) := by
  classical
  induction s using Finset.induction_on generalizing A B φ with
  | empty =>
    simp only [V, cross, Finset.sum_empty, count, pair, sub_self, const]
    linarith [h 0]
  | @insert i s hi ih =>
    have hm : Monotone (count Y s) := fun _ _ hω => sum_le_sum fun j _ => hy j hω
    have H := pair_replace hm (hy i) (bit i) hc
    obtain ⟨hp, hp'⟩ := prob Y bit i
    have ih' := ih (mix_conv hp hp' hc) (advance hp hp' h)
    have e : count Y (insert i s) = fun ω => count Y s ω + Y i ω := by
      funext ω
      rw [count, count, sum_insert hi, add_comm]
    rw [e]
    apply le_trans _ (ih'.trans H)
    simp only [cross, V, sum_insert hi]
    exact le_of_eq (by ring)

include hy bit in
theorem chain (s : Finset ι) (a : ℝ) (ha : 0 ≤ a) :
    (6 * a ^ 2 - 2) * V Y s - 12 * cross Y s ≤ 2 * a ^ 3 * pair abs (count Y s) := by
  have h : Conv (fun x => 2 * a ^ 3 * |x|) := by
    intro x y h
    dsimp only
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_conv h) (by positivity)
  have H := moment Y hy bit s h (start_minor ha)
  simp only [pair, mul] at H ⊢
  linarith only [H]

include hy bit in
/-- Lower recurrence given the off-diagonal variance bound for the chain
partition. Uplus is half the mean distance of two independent sorted outputs. -/
theorem recurrence {κ : Type} (c : Finset κ) (lanes : κ → Finset ι)
    {h U Uplus : ℝ} (hh : 0 < h)
    (total : ∑ j ∈ c, V Y (lanes j) = U)
    (distance : ∑ j ∈ c, pair abs (count Y (lanes j)) = 2 * Uplus)
    (overlap : h * ∑ j ∈ c, cross Y (lanes j) ≤ U ^ 2) :
    U / √(1 + 6 * U / h) ≤ Uplus := by
  have hu : 0 ≤ U := by
    rw [← total]
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro i _
    have hp := prob Y bit i
    exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  let a := √(1 + 6 * U / h)
  have ha : 0 < a := by unfold a; positivity
  have he : a ^ 2 = 1 + 6 * U / h := Real.sq_sqrt (by positivity)
  have H := sum_le_sum (s := c) fun j _ => chain Y hy bit (lanes j) a ha.le
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, total, distance] at H
  change U / a ≤ Uplus
  rw [div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * a ^ 2 * h by positivity)
  have eq : a ^ 2 * h = h + 6 * U := by rw [he, add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
  linarith only [mul_le_mul_of_nonneg_left H hh.le, overlap, congrArg (· * U) eq]

end
end Shellsort.Uncertainty
