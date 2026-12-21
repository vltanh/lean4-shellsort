module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The scalar pass-count theorem for a potential with a per-pass charge bound.
The final unit pass is separate, so q counts all earlier passes. -/

@[expose] public section

namespace Shellsort

open Real

/-- Trace n w s F q X records the remaining passes. w is the preceding
reciprocal gap (initially zero), F the current potential,
s the scalar uncertainty estimate, and X the remaining mean exchange cost.
The lower bound applies while s is at least √n. The charge inequality
bounds the drop in potential by twice the gap times the mean pass cost. -/
inductive Trace (n : ℝ) : ℝ → ℝ → ℝ → ℕ → ℝ → Prop
  | last {w s F X : ℝ} (hw : w ≤ 1) (hf : 0 ≤ F)
      (lower : √n ≤ s → n * s ≤ 4 * F) (charge : F ≤ 2 * X) : Trace n w s F 0 X
  | step {w s F b x F' X : ℝ} {q : ℕ} (hw : w ≤ b) (hb : 0 < b)
      (hf : 0 ≤ F) (hx : 0 ≤ x) (lower : √n ≤ s → n * s ≤ 4 * F)
      (charge : b * F ≤ 2 * x + b * F')
      (tail : Trace n b (s / √(1 + 6 * s * b)) F' q X) : Trace n w s F (q + 1) (x + X)

namespace Trace

variable {n w s F b x F' X z t r : ℝ} {q : ℕ}

theorem total (h : Trace n w s F q X) : w * F ≤ 2 * X := by
  induction h with
  | last hw hf _ hc => nlinarith
  | step hw _ hf _ _ hc _ ih => nlinarith

private noncomputable def pot (z t s : ℝ) (q : ℕ) :=
  q * (z - 1) ^ 2 + 2 * z * (z - 1) * (log s - log t - q * log z)

private lemma tangent (hz : 1 ≤ z) (hr : 0 < r) :
    (z - 1) ^ 2 + 2 * z * (z - 1) * (log r - log z) ≤ (r - 1) ^ 2 := by
  have hz' : 0 < z := by linarith
  have H := Real.log_le_sub_one_of_pos (div_pos hr hz')
  rw [Real.log_div hr.ne' hz'.ne', div_sub_one hz'.ne'] at H
  have H' := (le_div_iff₀ hz').mp H
  nlinarith only [mul_le_mul_of_nonneg_left H' (sub_nonneg.mpr hz), sq_nonneg (r - z)]

private lemma padding (hz : 1 ≤ z) (_ht : 0 < t) (hs : 0 < s) (hst : s ≤ t) :
    pot z t s q ≤ 0 := by
  have h := tangent hz (by norm_num : (0 : ℝ) < 1)
  rw [log_one] at h
  have h₁ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * z * (z - 1) by
    have : 0 ≤ z - 1 := by linarith
    have : 0 < z := by linarith
    positivity) (sub_nonpos.mpr (Real.log_le_log hs hst))
  unfold pot
  linarith only [h₁, h₂]

private lemma drop (hs : 0 < s) (hb : 0 < b) (hz : 1 ≤ z) (q : ℕ) (t : ℝ) :
    let s' := s / √(1 + 6 * s * b)
    pot z t s (q + 1) ≤ 6 * b * (s - s') + pot z t s' q := by
  let R := √(1 + 6 * s * b)
  have hR : 0 < R := by unfold R; positivity
  have eq : R ^ 2 = 1 + 6 * s * b := Real.sq_sqrt (by positivity)
  have hr : 1 ≤ R := by nlinarith [mul_pos hs hb]
  have h : (R - 1) ^ 2 ≤ 6 * b * (s - s / R) := by
    apply le_of_mul_le_mul_right _ hR
    field_simp
    nlinarith only [sq_nonneg (R - 1), eq, congrArg (· * R) eq]
  have H := (tangent hz hR).trans h
  change pot z t s (q + 1) ≤ 6 * b * (s - s / R) + pot z t (s / R) q
  unfold pot
  rw [Real.log_div hs.ne' hR.ne', Nat.cast_add, Nat.cast_one]
  linarith only [H]

private lemma dichotomy (h : Trace n w s F q X) (hn : 0 < n) (hz : 1 ≤ z) (hs : 0 < s)
    (hw : 0 ≤ w) :
    6 * n*√n ≤ 48 * X ∨
    24 * w * F + n * (pot z (√n) s q - 6 * w * s) ≤ 48 * X := by
  induction h with
  | @last w s F X hw' hf lower charge =>
    by_cases hc : √n ≤ s
    · left
      nlinarith [lower hc]
    · right
      have hp := padding (q := 0) hz (by positivity : 0 < √n) hs (le_of_not_ge hc)
      have hh := mul_le_mul_of_nonneg_left hw' hf
      nlinarith only [charge, hh, mul_nonpos_of_nonneg_of_nonpos hn.le hp,
        mul_nonneg hw hs.le, mul_nonneg hn.le (mul_nonneg hw hs.le)]
  | @step w s F b x F' X q hw' hb hf hx lower charge tail ih =>
    by_cases hc : √n ≤ s
    · rcases ih (by positivity) hb.le with done | recBound
      · left
        linarith
      right
      have HH := mul_le_mul_of_nonneg_left (lower hc) (sub_nonneg.mpr hw')
      have hd := mul_le_mul_of_nonneg_left (drop hs hb hz q (√n)) hn.le
      linarith only [charge, recBound, HH, hd]
    · right
      have hp := padding (q := q + 1) hz (by positivity : 0 < √n) hs (le_of_not_ge hc)
      have hh := mul_le_mul_of_nonneg_right hw' hf
      linarith only [charge, tail.total, hh, mul_nonpos_of_nonneg_of_nonpos hn.le hp,
        mul_nonneg hn.le (mul_nonneg hw hs.le)]

lemma power_budget (hz : 1 ≤ z) (hq : 2 ≤ q) : q * (z - 1) ^ 2 ≤ 2 * z ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ q hq ih =>
    have h : z ≤ z ^ q := le_self_pow₀ hz (by omega)
    rw [pow_succ z q, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz), sq_nonneg (z - 1)]

/-- Root form of the finite estimate. -/
theorem bound_root (hn : 64 ≤ n) (hq : 2 ≤ q) (hz : 1 ≤ z) (he : z ^ q = √n / 8)
    (h : Trace n 0 (n / 8) F q X) : n * q / 48 * (z - 1) ^ 2 ≤ X := by
  have hn' : 0 < n := by linarith
  have hr : 0 < √n := by positivity
  rcases dichotomy h hn' hz (by positivity) le_rfl with h₁|h₂
  · have hh := power_budget hz hq
    rw [he] at hh
    linarith only [h₁, mul_le_mul_of_nonneg_left hh hn'.le, mul_pos hn' hr]
  · have eq : log (n / 8) - log (√n) - q * log z = 0 := by
      rw [← Real.log_pow, he, Real.log_div hn'.ne' (by norm_num),
        Real.log_div hr.ne' (by norm_num), Real.log_sqrt hn'.le]
      ring
    unfold pot at h₂
    rw [eq] at h₂
    linarith only [h₂]

/-- Section 6, including the constant 1/48 and the case of no crossing. -/
theorem pass_bound (hn : 64 ≤ n) (hq : 2 ≤ q) (h : Trace n 0 (n / 8) F q X) :
    n * q / 48 * ((n / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤ X := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn' : 0 < n := by linarith
  apply bound_root hn hq (Real.one_le_rpow (by linarith) (by positivity)) _ h
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ n / 64),
    show 1 / (2 * (q : ℝ)) * q = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hn'.le,
    show √(64 : ℝ) = 8 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]

end Trace
end Shellsort
