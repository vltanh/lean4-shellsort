import Shellsort.Pratt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

namespace Shellsort
open Finset

lemma cube_le_exp (k : ℕ) (hk : 10 ≤ k) : k*k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h₁ : 10*(k+1) ≤ 11*k := by omega
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₁
    nlinarith [Nat.zero_le (k*k*k)]

theorem large_gap_series {k : ℕ} (hk : 10 ≤ k) :
    let r := 2^k
    let n := r*r
    let H := block (n-1) r ++ pratt n (2*k)
    Valid n H ∧ r ≤ H.length ∧
    ∀ a, cost n H a ≤ (1+44*k*k)*n := by
  intro r n H
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
  have hrn : 4*r ≤ n := Nat.mul_le_mul_right _ hr
  have he : n ≤ 2^(2*k) := by rw [two_mul,pow_add]
  have hl : (block (n-1) r).length = r := by simp [block]
  refine ⟨table_valid (by omega) (by omega) (by omega) he (by omega), ?_, ?_⟩
  · simp [H,hl]
  intro a
  have hh : ∀ h ∈ block (n-1) r, n ≤ h+r := by
    intro h hm
    have := (block_mem (by omega : r ≤ n-1)).mp hm
    omega
  apply le_trans (prefix_bound _ _ (by omega : 2*r ≤ n) hh _ (pratt_bound he) a)
  rw [hl,show r*r = n from rfl]
  exact le_of_eq (by ring)

/-- The whole table, including the final unit gap. The quantifier over inputs
comes *after* the choice of the table. -/
theorem counterexample (C N : ℕ) :
    ∃ n H, N ≤ n ∧ Valid n H ∧ ∀ a, C * cost n H a < n * H.length := by
  let k := 46*C + N + 10
  let r := 2^k
  let n := r*r
  have hk : 10 ≤ k := by unfold k; omega
  have hc : 45*C < k := by unfold k; omega
  have h₀ : 1 ≤ k*k := Nat.mul_pos (by omega) (by omega)
  have h₁ : C*(1+44*k*k) < r := by
    calc
      _ ≤ C*(k*k+44*k*k) := Nat.mul_le_mul_left _ (by omega)
      _ = 45*C*(k*k) := by ring
      _ < k*(k*k) := Nat.mul_lt_mul_of_pos_right hc h₀
      _ = k*k*k := by ring
      _ ≤ r := cube_le_exp _ hk
  have hr : k ≤ r := (Nat.le_mul_of_pos_left k h₀).trans (cube_le_exp _ hk)
  have hn : r ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨hv,hl,hx⟩ := large_gap_series hk
  refine ⟨n,_,(show N ≤ k by unfold k; omega).trans (hr.trans hn),hv,fun a => ?_⟩
  calc
    _ ≤ C*((1+44*k*k)*n) := Nat.mul_le_mul_left _ (hx a)
    _ = n*(C*(1+44*k*k)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (h₁.trans_le hl) (by omega : 0 < n)

noncomputable def ratios (prev : ℕ) : List ℕ → ℝ
  | [] => 0
  | h::hs => (prev : ℝ)/h + ratios h hs

noncomputable def scale (n : ℕ) (H : List ℕ) := n * ratios n H

theorem ratio_lower {prev : ℕ} {H : List ℕ} (hv : (prev::H).Pairwise (· > ·))
    (hp : ∀ h ∈ H, 0 < h) : (H.length : ℝ) ≤ ratios prev H := by
  induction H generalizing prev with
  | nil => simp [ratios]
  | cons h hs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hv
    have h₁ : (1 : ℝ) ≤ (prev : ℝ)/h :=
      (one_le_div (by exact_mod_cast hp h (by simp) : (0:ℝ) < h)).mpr
        (by exact_mod_cast (hh h (by simp)).le)
    have h₂ := ih ht (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    rw [ratios,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add h₁ h₂

/-- Any finite nonempty sample, in particular the uniform ensemble of permutations. -/
theorem mean_separation (C N : ℕ) :
    ∃ n H, N ≤ n ∧ Valid n H ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Keys),
      (C : ℝ) * ((∑ i, (cost n H (A i) : ℝ)) / Fintype.card ι) < scale n H := by
  obtain ⟨n,H,hn,hv,hx⟩ := counterexample C N
  refine ⟨n,H,hn,hv,?_⟩
  intro ι _ _ A
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card ι),
    mul_sum]
  have ht : ∀ i : ι, (C : ℝ) * cost n H (A i) < scale n H := by
    intro i
    apply lt_of_lt_of_le (b := (n:ℝ)*H.length) (by exact_mod_cast hx (A i))
    exact mul_le_mul_of_nonneg_left (ratio_lower hv.1 hv.2.2) (by positivity)
  have := sum_lt_sum_of_nonempty (univ_nonempty (α := ι)) (fun i _ => ht i)
  simpa [mul_comm] using this

end Shellsort
