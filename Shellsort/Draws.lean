module

public import Shellsort.Sampling

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

variable {n : ℕ}

def resample (i : Fin n) : Equiv.Perm (Draws n × Fin n) :=
  let f : Draws n × Fin n → Draws n × Fin n := fun p =>
    (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨a, u⟩
    simp [f]
  ⟨f, f, inv, inv⟩

variable [NeZero n]

lemma independent (i : Fin n) (g : Fin n → ℝ) (f : Draws n → ℝ)
    (hf : ∀ a u, f (Function.update a i u) = f a) :
    E (fun a => g (a i) * f a) = E g * E f := by
  let F := fun p : Draws n × Fin n => g (p.1 i) * f p.1
  have H := Equiv.sum_comp (resample i) F
  have eq : ∀ p, F (resample i p) = g p.2 * f p.1 := by
    rintro ⟨a, u⟩
    change g (Function.update a i u i) * f (Function.update a i u) = g u * f a
    rw [Function.update_self, hf]
  simp only [eq] at H
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at H
  simp only [F, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at H
  simp only [mul_assoc, ← mul_sum] at H
  have hn : (0 : ℝ) < Fintype.card (Fin n) := by positivity
  have hc : (0 : ℝ) < Fintype.card (Draws n) := by positivity
  unfold E
  field_simp
  linarith only [H]

def indicator (n k : ℕ) (i : Fin n) : ℝ := if n - k ≤ i.val then 1 else 0

omit [NeZero n] in
lemma indicator_mean {k : ℕ} (hk : k ≤ n) : E (indicator n k) = (k : ℝ) / n := by
  have hc : (univ.filter fun i : Fin n => n - k ≤ i.val).card = k := by
    by_cases h : k = 0
    · subst k
      simp
    let u : Fin n := ⟨n - k, by omega⟩
    have he : (univ.filter fun i : Fin n => n - k ≤ i.val) = Ici u := by
      ext j
      rw [mem_filter, mem_Ici]
      exact ⟨fun t => t.2, fun t => ⟨mem_univ _, t⟩⟩
    rw [he, Fin.card_Ici]
    unfold u
    dsimp
    omega
  unfold E indicator
  rw [← sum_filter, sum_const, hc, Fintype.card_fin]
  simp

lemma draw_mean {k i : ℕ} (hk : k ≤ n) (hi : i < n) :
    E (draws n k i) = (k : ℝ) / n := by
  have H := independent ⟨i, hi⟩ (indicator n k) (fun _ => 1) (by intros; rfl)
  rw [const, indicator_mean hk, mul_one] at H
  have he : draws n k i = fun a => indicator n k (a ⟨i, hi⟩) := by
    funext a
    simp only [draws, dite_eq_left hi, indicator]
  rw [he]
  simpa only [mul_one] using H

lemma central_means (hn : 64 ≤ n) : ∀ k ∈ central n, ∀ i < n,
    1 / 5 ≤ E (draws n k i) ∧ E (draws n k i) ≤ 4 / 5 := by
  intro k hk i hi
  obtain ⟨hl, hr⟩ := mem_Icc.mp hk
  rw [draw_mean (by omega) hi]
  have h₁ : (n : ℝ) ≤ 5 * k := by exact_mod_cast (by omega : n ≤ 5 * k)
  have h₂ : 5 * (k : ℝ) ≤ 4 * n := by exact_mod_cast (by omega : 5 * k ≤ 4 * n)
  constructor <;> field_simp <;> linarith

lemma covariance {k i j : ℕ} (hk : k ≤ n) (hi : i < n) (hj : j < n) :
    let p := (k : ℝ) / n
    E (fun a => (draws n k i a - p) * (draws n k j a - p)) =
      if i = j then variance p else 0 := by
  intro p
  split
  · rename_i h
    subst j
    have e : (fun a => (draws n k i a - p) * (draws n k i a - p)) =
        (fun a => (1 - 2 * p) * draws n k i a + p ^ 2) := by
      funext a
      rcases (draws_shift (n := n) k).bits i a with h|h <;> rw [h] <;> ring
    rw [e, add, mul, const, draw_mean hk hi]
    unfold variance p
    ring
  · rename_i h
    let g := fun u => indicator n k u - p
    have hg : E g = 0 := by
      unfold g
      rw [sub, indicator_mean hk, const]
      exact sub_self _
    have H := independent ⟨i, hi⟩ g (fun a => draws n k j a - p) (by
      intro a u
      have hj' : (⟨j, hj⟩ : Fin n) ≠ ⟨i, hi⟩ := by simp [Ne.symm h]
      simp [draws, hj, hj'])
    rw [hg, zero_mul] at H
    simpa only [g, indicator, draws, dite_eq_left hi, dite_eq_left hj] using H

lemma draws_variance {k : ℕ} (hk : k ≤ n) :
    E (fun a => ((∑ i ∈ range n, draws n k i a) - k) ^ 2) ≤ n / 4 := by
  let p := (k : ℝ) / n
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have eq : ∀ a, (∑ i ∈ range n, draws n k i a) - k =
      ∑ i ∈ range n, (draws n k i a - p) := by
    intro a
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    unfold p
    rw [mul_div_cancel₀ _ hn]
  have H : ∀ i ∈ range n, ∑ j ∈ range n,
      E (fun a => (draws n k i a - p) * (draws n k j a - p)) = variance p := by
    intro i hi
    rw [sum_eq_single_of_mem i hi]
    · simpa [p] using covariance hk (mem_range.mp hi) (mem_range.mp hi)
    · intro j hj hji
      simpa [p, Ne.symm hji] using covariance hk (mem_range.mp hi) (mem_range.mp hj)
  simp only [eq, sq, sum_mul, mul_sum, average_sum]
  rw [sum_comm, sum_congr rfl H, sum_const, card_range, nsmul_eq_mul]
  have hv : variance p ≤ 1 / 4 := by unfold variance; nlinarith [sq_nonneg (p - 1 / 2)]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]

end
end Shellsort.Uncertainty
