module

public import Shellsort.Moments

/-! Interleaving two chains bounds the difference of their variance sums by a largest entry. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

lemma sum_lane (v : ℕ → ℝ) {h : ℕ} (hh : 0 < h) (n i : ℕ) :
    (∑ k ∈ lane n h i, v k) = ∑ k ∈ range n, v (k * h + i) := by
  unfold lane
  rw [sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_right hh (Nat.add_right_cancel hab)

def Peak (v : ℕ → ℝ) := ∀ i j k, i ≤ j → j ≤ k → min (v i) (v k) ≤ v j

lemma variance_peak {p : ℕ → ℝ} (hp : Antitone p) : Peak (fun k => variance (p k)) := by
  intro i j k hij hjk
  have h₁ := hp hij
  have h₂ := hp hjk
  dsimp only [variance]
  rcases le_total (p j) (1 / 2) with h|h
  · exact min_le_of_right_le (by nlinarith)
  · exact min_le_of_left_le (by nlinarith)

/-- Delete a maximum in lane i. Every remaining position can be paired
injectively with a position in lane j lying between that position and the maximum. -/
lemma interlaced {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (hu : Peak v)
    {n h i j : ℕ} (hn : 0 < n) (hi : i < h) (hj : j < h) :
    ∃ p ∈ lane n h i, (∑ k ∈ lane n h i, v k) ≤ (∑ k ∈ lane n h j, v k) + v p := by
  have hh : 0 < h := by omega
  obtain ⟨p, hp, hm⟩ :=
    exists_max_image (range n) (fun k => v (k * h + i)) (nonempty_range_iff.mpr hn.ne')
  refine ⟨p * h + i, mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
  rw [sum_lane v hh, sum_lane v hh, ← sum_erase_add _ _ hp]
  apply add_le_add_left
  let b := fun k : ℕ => if k < p then (if i ≤ j then k else k + 1)
    else (if i ≤ j then k - 1 else k)
  have hp' := mem_range.mp hp
  have hb : ∀ k ∈ (range n).erase p, b k < n := by
    intro k hk
    simp only [mem_erase, mem_range] at hk
    unfold b
    split_ifs <;> omega
  have inj : Set.InjOn b ↑((range n).erase p) := by
    intro x hx y hy e
    simp only [mem_coe, mem_erase, mem_range] at hx hy
    unfold b at e
    split_ifs at e <;> omega
  have step : ∀ x y : ℕ, x < y → x * h + h ≤ y * h := by
    intro x y hxy
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hxy
  calc
    _ ≤ ∑ k ∈ (range n).erase p, v (b k * h + j) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hne, hk⟩ := mem_erase.mp hk
      have hmax := hm k hk
      by_cases hkp : k < p
      · have hs := step k p hkp
        apply le_trans (le_min le_rfl hmax) (hu _ _ _ ?_ ?_) <;>
          unfold b <;> split_ifs <;> (try simp only [Nat.succ_mul]) <;> omega
      · have hs := step p k (by omega)
        have ht : (k - 1) * h + h = k * h := by rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
        apply le_trans (le_min hmax le_rfl) (hu _ _ _ ?_ ?_) <;>
          unfold b <;> split_ifs <;> omega
    _ = ∑ l ∈ ((range n).erase p).image b, v (l * h + j) := by rw [sum_image inj]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => hv _)
      intro l hl
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hl
      exact mem_range.mpr (hb k hk)

lemma overlap_bound {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (hu : Peak v)
    {n h : ℕ} (hn : 0 < n) :
    let W := fun i => ∑ k ∈ lane n h i, v k
    let B := fun i => (W i) ^ 2 - ∑ k ∈ lane n h i, (v k) ^ 2
    (h : ℝ) * (∑ i ∈ range h, B i) ≤ (∑ i ∈ range h, W i) ^ 2 := by
  intro W B
  let Q := fun i => ∑ k ∈ lane n h i, (v k) ^ 2
  have gap : ∀ i ∈ range h, ∀ j ∈ range h, W j ≤ W i → (W i - W j) ^ 2 ≤ Q i + Q j := by
    intro i hi j hj hle
    obtain ⟨p, hp, he⟩ := interlaced hv hu hn (mem_range.mp hi) (mem_range.mp hj)
    have hl : W i - W j ≤ v p := by unfold W; linarith only [he]
    have hs : (v p) ^ 2 ≤ Q i := single_le_sum (f := fun k => (v k) ^ 2) (fun _ _ => sq_nonneg _) hp
    have ht : 0 ≤ Q j := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have H : ∀ i ∈ range h, ∀ j ∈ range h, B i + B j ≤ 2 * W i * W j := by
    intro i hi j hj
    change W i ^ 2 - Q i + (W j ^ 2 - Q j) ≤ _
    rcases le_total (W j) (W i) with hle|hle
    · linarith only [gap i hi j hj hle]
    · linarith only [gap j hj i hi hle]
  have HH := sum_le_sum (s := range h) fun i hi => sum_le_sum (s := range h) (H i hi)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul] at HH
  linarith only [HH]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] [DistribLattice Ω]

/-- The uniform law on a finite distributive lattice includes any finite
product of independent uniform draws. Pad the last row with fixed zero bits. -/
theorem uncertainty (Y : ℕ → Ω → ℝ) (hy : ∀ i, Monotone (Y i))
    (bit : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1) (hp : Antitone fun i => E (Y i))
    (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    let U := ∑ j ∈ range h, V Y (lane n h j)
    U / Real.sqrt (1 + 6 * U / h) ≤
      (∑ j ∈ range h, pair abs (count Y (lane n h j))) / 2 := by
  intro U
  apply recurrence Y hy bit (range h) (lane n h) (by positivity) rfl (by ring)
  apply overlap_bound _ (variance_peak hp) hn
  intro k
  obtain ⟨h₀, h₁⟩ := prob Y bit k
  exact mul_nonneg h₀ (sub_nonneg.mpr h₁)

end
end Shellsort.Uncertainty
