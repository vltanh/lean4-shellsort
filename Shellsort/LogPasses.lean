module

public import Shellsort.Uniform

@[expose] public section

namespace Shellsort.Uncertainty

open Real

/-- Explicit constants in the fixed-K asymptotic statement. -/
private lemma log_scale {n K : ℝ} (q : ℕ) (hn : 4096 ≤ n)
    (hk : 0 < K) (hq : 2 ≤ q) (hlog : (q : ℝ) + 1 ≤ K * log n) :
    n ^ (1 / (q : ℝ)) ≤ 64 * (4 * K + 1) ^ 2 * ((n / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 := by
  have hn' : 0 < n := by linarith
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  let z := (n / 64) ^ (1 / (2 * (q : ℝ)))
  have hz : 0 < z := by unfold z; positivity
  have eq : 2 * (q : ℝ) * log z = log n - log 64 := by
    unfold z
    rw [log_rpow (by positivity), Real.log_div hn'.ne' (by norm_num)]
    field_simp
  have h₀ : 2 * log 64 ≤ log n := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 64 ^ 2) (show (64 : ℝ) ^ 2 ≤ n by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h₁ : 1 ≤ 4 * K * log z := by
    apply le_of_mul_le_mul_left _ hq₀
    linarith only [hlog, mul_le_mul_of_nonneg_left h₀ hk.le, congrArg (K * ·) eq]
  have h₂ : z ≤ (4 * K + 1) * (z - 1) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hk.le]
  have h₃ : n ^ (1 / (q : ℝ)) ≤ 64 * z ^ 2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hn', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    have h : 0 ≤ log 64 := Real.log_nonneg (by norm_num)
    apply le_of_mul_le_mul_left _ hq₀
    field_simp
    nlinarith
  apply h₃.trans
  have h₄ := pow_le_pow_left₀ hz.le h₂ 2
  rw [mul_pow] at h₄
  exact (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0 : ℝ) ≤ 64)).trans_eq (by
    ring)

/-- With p = q+1, this is Ω_K(n p n^(1/q)) on the stated interval. -/
theorem logarithmic_pass_bound {n q : ℕ} {K : ℝ} {X : Orders n → ℕ}
    (hn : 4096 ≤ n) (hq : 2 ≤ q) (hk : 0 < K) (hlog : (q : ℝ) + 1 ≤ K * log n)
    (plan : Plan n 0 (input n) q X) :
    (n : ℝ) * (q + 1) * ((n : ℝ) ^ (1 / (q : ℝ))) ≤ 6144 * (4 * K + 1) ^ 2 *
      ((∑ perm : Orders n, (X perm : ℝ)) / Fintype.card (Orders n)) := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have H := log_scale q (by exact_mod_cast hn) hk hq hlog
  have h := uniform_bound (by omega) hq plan
  have h₁ := mul_le_mul_of_nonneg_left (show (q : ℝ) + 1 ≤ 2 * q by linarith)
    (show 0 ≤ (n : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left H (show 0 ≤ (n : ℝ) * q by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h (sq_nonneg (4 * K + 1))
  linarith only [h₁, h₂, h₃]

end Shellsort.Uncertainty
