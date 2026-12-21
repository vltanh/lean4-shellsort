module

public import Shellsort.Defs
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Convex replacement on a finite product space. An application is the
lattice of independent uniform integer draws, thresholded to obtain bits. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem const (c : ℝ) : E (fun _ : Ω => c) = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [E, hc]

omit [Nonempty Ω] in
theorem add (f g : Ω → ℝ) : E (fun i => f i + g i) = E f + E g := by
  simp only [E, sum_add_distrib, add_div]

omit [Nonempty Ω] in
theorem sub (f g : Ω → ℝ) : E (fun i => f i - g i) = E f - E g := by
  simp only [E, sum_sub_distrib, sub_div]

omit [Nonempty Ω] in
theorem mul (c : ℝ) (f : Ω → ℝ) : E (fun i => c * f i) = c * E f := by
  simp only [E, ← mul_sum, mul_div_assoc]

omit [Nonempty Ω] in
theorem mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

omit [Nonempty Ω] in
theorem commute (f : Ω → Ω → ℝ) : E (fun i => E (f i)) = E (fun j => E fun i => f i j) := by
  unfold E
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

def Conv (φ : ℝ → ℝ) : Prop := Monotone fun x => φ (x + 1) - φ x

theorem abs_conv : Conv abs := by
  intro x y h
  dsimp only
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  cases le_total (x + 1) (-(x + 1)) <;> cases le_total x (-x) <;>
    cases le_total (y + 1) (-(y + 1)) <;> cases le_total y (-y) <;>
    simp_all only [max_eq_left, max_eq_right] <;> linarith

def mix (p : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  (1 - p) * ((1 - p) * φ x + p * φ (x + 1)) + p * ((1 - p) * φ (x - 1) + p * φ x)

theorem mix_conv {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {φ : ℝ → ℝ} (h : Conv φ) :
    Conv (mix p φ) := by
  intro x y hxy
  have h₀ := h hxy
  have h₁ := h (show x + 1 ≤ y + 1 by linarith)
  have h₂ := h (show x - 1 ≤ y - 1 by linarith)
  have hn := sub_nonneg.mpr hp'
  dsimp only [mix] at *
  simp only [sub_add_cancel, add_sub_cancel_right] at *
  linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (1 - p)),
    mul_le_mul_of_nonneg_left h₀ (sq_nonneg p),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp hn),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hn)]

variable [DistribLattice Ω]

/-- FKG with a constant shift so that the increment may have either sign. -/
theorem assoc {Y G : Ω → ℝ} (hy : Monotone Y) (hg : Monotone G) (h : ∀ i, 0 ≤ Y i) :
    E Y * E G ≤ E (fun i => Y i * G i) := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ G univ_nonempty
  let D := fun j => G j - G i
  have hd : Monotone D := fun _ _ hxy => sub_le_sub (hg hxy) le_rfl
  have h₀ : 0 ≤ D := fun j => sub_nonneg.mpr (hi j (mem_univ j))
  have H : E Y * E D ≤ E (fun j => Y j * D j) := by
    have H' := fkg (μ := fun _ : Ω => (1 : ℝ)) (f := Y) (g := D)
      (fun _ => zero_le_one) h h₀ hy hd (by intros; exact le_rfl)
    simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at H'
    have hc : (0 : ℝ) < Fintype.card Ω := by positivity
    unfold E
    field_simp
    linarith only [H']
  have eq : (fun j => Y j * D j) = (fun j => Y j * G j - G i * Y j) := by
    funext j; unfold D; ring
  rw [eq, sub, sub, mul, const] at H
  linarith

variable {T Y : Ω → ℝ}

/-- Split off one bit, leaving the distribution of the other bits intact. -/
theorem replace (ht : Monotone T) (hy : Monotone Y) (bit : ∀ i, Y i = 0 ∨ Y i = 1)
    {φ : ℝ → ℝ} (hc : Conv φ) :
    (1 - E Y) * E (fun i => φ (T i)) + E Y * E (fun i => φ (T i + 1)) ≤
      E (fun i => φ (T i + Y i)) := by
  have ha := assoc hy (hc.comp ht) (by intro i; rcases bit i with h|h <;> simp [h])
  change E Y * E (fun i => φ (T i + 1) - φ (T i)) ≤
    E (fun i => Y i * (φ (T i + 1) - φ (T i))) at ha
  have eq : (fun i => φ (T i + Y i)) =
      (fun i => φ (T i) + Y i * (φ (T i + 1) - φ (T i))) := by
    funext i
    rcases bit i with h|h <;> rw [h] <;> ring_nf
  rw [eq, add]
  rw [sub] at ha
  linarith only [ha]

def pair (φ : ℝ → ℝ) (T : Ω → ℝ) := E fun i => E fun j => φ (T i - T j)

theorem pair_replace (ht : Monotone T) (hy : Monotone Y) (bit : ∀ i, Y i = 0 ∨ Y i = 1)
    {φ : ℝ → ℝ} (hc : Conv φ) :
    pair (mix (E Y) φ) T ≤ pair φ (fun i => T i + Y i) := by
  let p := E Y
  let ψ := fun x => (1 - p) * φ x + p * φ (x + 1)
  have hp : 0 ≤ p := by
    rw [show p = E Y from rfl, ← const (Ω := Ω) 0]
    apply mono
    intro i
    rcases bit i with h|h <;> simp [h]
  have hp' : p ≤ 1 := by
    rw [show p = E Y from rfl, ← const (Ω := Ω) 1]
    apply mono
    intro i
    rcases bit i with h|h <;> simp [h]
  have hψ : Conv ψ := by
    intro x y h
    have h₁ := hc h
    have h₂ := hc (show x + 1 ≤ y + 1 by linarith)
    dsimp only [ψ] at *
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left h₂ hp]
  apply le_trans (b := E fun i => E fun j => ψ (T i - (T j + Y j)))
  · apply mono
    intro i
    have cv : Conv (fun x => ψ (T i - x)) := by
      intro x y h
      have H := hψ (show T i - (y + 1) ≤ T i - (x + 1) by linarith)
      dsimp only at H ⊢
      rw [show T i - (y + 1) + 1 = T i - y by ring, show T i - (x + 1) + 1 = T i - x by ring] at H
      linarith
    have H := replace ht hy bit cv
    change E (fun j => mix (E Y) φ (T i - T j)) ≤ _
    have eq : (fun j => mix (E Y) φ (T i - T j)) =
        (fun j => (1 - p) * ψ (T i - T j) + p * ψ (T i - (T j + 1))) := by
      funext j
      unfold mix ψ p
      rw [← sub_sub, sub_add_cancel]
    rw [eq, add, mul, mul]
    exact H
  · unfold pair
    rw [commute (fun i j => ψ (T i - (T j + Y j))),
        commute (fun i j => φ (T i + Y i - (T j + Y j)))]
    apply mono
    intro j
    let u := T j + Y j
    have cv : Conv (fun x => φ (x - u)) := by
      intro x y h
      dsimp only
      rw [show x + 1 - u = x - u + 1 by ring, show y + 1 - u = y - u + 1 by ring]
      exact hc (by linarith)
    have H := replace ht hy bit cv

    simp only [show ∀ i, T i + 1 - u = T i - u + 1 by intro i; ring] at H
    unfold ψ
    rw [add, mul, mul]
    exact H

end
end Shellsort.Uncertainty
