import Shellsort.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Shellsort

/-- The near-half counterexample in the original real-valued scale.
The same finite instance defeats any prescribed positive constant. -/
theorem half_separation (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ m H, N ≤ 2*m ∧ Valid (2*m) H ∧ Dense m H ∧
      (∑ p : Inputs m, (cost (2*m) H (keys p) : ℝ)) / Fintype.card (Inputs m) <
        c * scale (2*m) H := by
  obtain ⟨C,hC⟩ := exists_nat_ge (1/c)
  obtain ⟨m,H,hm,hv,hd,hx⟩ := half_counterexample C N
  refine ⟨m,H,hm,hv,hd,?_⟩
  let μ := (∑ p : Inputs m, (cost (2*m) H (keys p) : ℝ)) / Fintype.card (Inputs m)
  have hu : 0 ≤ μ := by unfold μ; positivity
  have h₁ : (C:ℝ)*μ < ((2*m : ℕ):ℝ)*H.length := by
    unfold μ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    unfold pop at hx
    exact_mod_cast hx
  have h₂ : ((2*m : ℕ):ℝ)*H.length ≤ scale (2*m) H :=
    mul_le_mul_of_nonneg_left (ratio_lower hv.1 hv.2.2) (by positivity)
  have h₃ := (div_le_iff₀ hc).mp hC
  change μ < _
  linarith only [mul_le_mul_of_nonneg_right h₃ hu,mul_lt_mul_of_pos_left (h₁.trans_le h₂) hc]

end Shellsort
