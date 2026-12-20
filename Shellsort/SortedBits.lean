import Shellsort.Interlace

namespace Shellsort.Uncertainty
open Finset
noncomputable section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem average_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    E (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, E (f k) := by
  unfold E
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

theorem bit_distance {Y : Ω → ℝ} (hy : ∀ i, Y i = 0 ∨ Y i = 1) :
    pair abs Y = 2 * variance (E Y) := by
  have eq : ∀ i, E (fun j => |Y i - Y j|) = Y i + E Y - 2 * Y i * E Y := by
    intro i
    have e : (fun j => |Y i - Y j|) = fun j => Y i + Y j - 2 * Y i * Y j := by
      funext j
      rcases hy i with h|h <;> rcases hy j with h'|h' <;> rw [h,h'] <;> norm_num
    rw [e,sub,add,const,mul]
  have e' : (fun i => E fun j => |Y i - Y j|) = fun i =>
      Y i + E Y - (2*E Y)*Y i := by funext i; rw [eq]; ring
  rw [pair,e',sub,add,const,mul]
  unfold variance
  ring

/-- A binary chain sort preserves the count and places all ones first. -/
structure ChainSort (s : Finset ℕ) (Y Z : ℕ → Ω → ℝ) : Prop where
  same : ∀ ω, count Y s ω = count Z s ω
  ordered : ∀ ω, ∀ i ∈ s, ∀ j ∈ s, i ≤ j → Z j ω ≤ Z i ω
  bits : ∀ i ∈ s, ∀ ω, Z i ω = 0 ∨ Z i ω = 1

omit [Nonempty Ω] [Fintype Ω] in
theorem ChainSort.diff {s : Finset ℕ} {Y Z : ℕ → Ω → ℝ} (h : ChainSort s Y Z)
    (x y : Ω) : |count Y s x - count Y s y| = ∑ i ∈ s, |Z i x - Z i y| := by
  rw [h.same,h.same,count,count,← sum_sub_distrib]
  by_cases hn : ∀ i ∈ s, Z i x ≤ Z i y
  · rw [abs_of_nonpos (sum_nonpos fun i hi => sub_nonpos.mpr (hn i hi)),← sum_neg_distrib]
    exact sum_congr rfl fun i hi => (abs_of_nonpos (sub_nonpos.mpr (hn i hi))).symm
  push_neg at hn
  obtain ⟨i,hi,hlt⟩ := hn
  have hp : ∀ j ∈ s, 0 ≤ Z j x - Z j y := by
    intro j hj
    rcases le_total i j with hij|hji
    · have := h.ordered y i hi j hj hij
      rcases h.bits i hi y with a|a <;> rcases h.bits i hi x with b|b <;>
        rcases h.bits j hj x with c|c <;> linarith
    · have := h.ordered x j hj i hi hji
      rcases h.bits i hi y with a|a <;> rcases h.bits i hi x with b|b <;>
        rcases h.bits j hj y with c|c <;> linarith
  rw [abs_of_nonneg (sum_nonneg hp)]
  exact sum_congr rfl fun i hi => (abs_of_nonneg (hp i hi)).symm

theorem ChainSort.distance {s : Finset ℕ} {Y Z : ℕ → Ω → ℝ} (h : ChainSort s Y Z) :
    pair abs (count Y s) = 2 * V Z s := by
  unfold pair V
  simp only [h.diff,average_sum,mul_sum]
  exact sum_congr rfl fun i hi => bit_distance (h.bits i hi)

def U (n h : ℕ) (Y : ℕ → Ω → ℝ) := ∑ j ∈ range h, V Y (lane n h j)

variable [DistribLattice Ω]
/-- Lower recurrence for one pass on associated bits with decreasing means.
The n rows include any fixed zero padding on the right. -/
theorem lower_recurrence {Y Z : ℕ → Ω → ℝ} (hy : ∀ i, Monotone (Y i))
    (bit : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1) (hp : Antitone fun i => E (Y i))
    {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (hs : ∀ j ∈ range h, ChainSort (lane n h j) Y Z) :
    U n h Y / Real.sqrt (1+6*U n h Y/h) ≤ U n h Z := by
  have H := uncertainty Y hy bit hp n h hn hh
  have eq := sum_congr (s₁ := range h) rfl (fun j hj => (hs j hj).distance)
  rw [eq,← mul_sum] at H
  unfold U
  linarith only [H]

end
end Shellsort.Uncertainty
