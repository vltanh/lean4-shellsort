module

public import Shellsort.Series
public import Mathlib.Data.List.Chain

@[expose] public section

namespace Shellsort

/-- For each positive constant and lower size limit there is a violating table. -/
theorem half_separation (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      (∑ p : Inputs m, (cost (2 * m) H (keys p) : ℝ)) / Fintype.card (Inputs m) <
        c * scale (2 * m) H := by
  obtain ⟨C, hC⟩ := exists_nat_ge (1 / c)
  obtain ⟨m, H, hm, hv, hd, hx⟩ := half_counterexample C N
  refine ⟨m, H, hm, hv, hd, ?_⟩
  let μ := (∑ p : Inputs m, (cost (2 * m) H (keys p) : ℝ)) / Fintype.card (Inputs m)
  have hu : 0 ≤ μ := by unfold μ; positivity
  have h₁ : (C : ℝ) * μ < ((2 * m : ℕ) : ℝ) * H.length := by
    unfold μ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    unfold pop at hx
    exact_mod_cast hx
  have h₂ : ((2 * m : ℕ) : ℝ) * H.length ≤ scale (2 * m) H :=
    mul_le_mul_of_nonneg_left (ratio_lower hv.1 hv.2.2) (by positivity)
  have h₃ := (div_le_iff₀ hc).mp hC
  change μ < _
  linarith only [mul_le_mul_of_nonneg_right h₃ hu, mul_lt_mul_of_pos_left (h₁.trans_le h₂) hc]

/-- Strict descent makes the next gap at least as large as any smaller gap in the table. -/
theorem Dense.adjacent {m : ℕ} {H : List ℕ} (hd : Dense m H) (hv : Valid (2 * m) H) :
    (2 * m :: H).IsChain (fun a b => a ≤ 2 * b) := by
  have inner : H.IsChain (fun a b => a ≤ 2 * b) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b l r e
    subst H
    obtain ⟨_, hs, cross⟩ := List.pairwise_append.mp (List.pairwise_cons.mp hv.1).2
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hs
    have hab := ha b (by simp)
    have hpos := hv.2.2 b (by simp)
    obtain ⟨g, hg, hga, h⟩ := hd.2.2 a (by simp) (by omega)
    rcases List.mem_append.mp hg with left | right
    · have := cross g left a (by simp)
      omega
    rcases List.mem_cons.mp right with rfl | right
    · omega
    rcases List.mem_cons.mp right with rfl | right
    · exact h
    have := (List.pairwise_cons.mp hb).1 g right
    omega
  cases H with
  | nil => simp
  | cons h t =>
    refine List.isChain_cons_cons.mpr ⟨?_, inner⟩
    rcases List.mem_cons.mp hd.1 with rfl | ht
    · exact le_rfl
    have := (List.pairwise_cons.mp (List.pairwise_cons.mp hv.1).2).1 m ht
    omega

/-- For prescribed positive c and ε, the fraction of inputs reaching c times the
ratio scale can be made smaller than ε on a table starting at half the length. -/
theorem half_tail (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) (N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      ((Finset.univ.filter fun p : Uncertainty.Orders (2 * m) =>
        c * scale (2 * m) H ≤ cost (2 * m) H (arrayOf p)).card : ℝ) <
          ε * Fintype.card (Uncertainty.Orders (2 * m)) := by
  obtain ⟨m, H, hn, hv, hd, hμ⟩ := half_separation (ε * c) (mul_pos he hc) N
  refine ⟨m, H, hn, hv, hd, ?_⟩
  let X := fun p : Uncertainty.Orders (2 * m) => (cost (2 * m) H (arrayOf p) : ℝ)
  let b := c * scale (2 * m) H
  let s := Finset.univ.filter fun p => b ≤ X p
  change (∑ p, X p) / Fintype.card (Uncertainty.Orders (2 * m)) < _ at hμ
  have h := (div_lt_iff₀ (by positivity)).mp hμ
  rw [mul_assoc ε c] at h
  have hb : 0 < b := by
    change _ < ε * b * _ at h
    have hpos := lt_of_le_of_lt (Finset.sum_nonneg (fun p _ => show 0 ≤ X p by
      unfold X; positivity)) h
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hpos (by positivity)) he.le
  apply lt_of_mul_lt_mul_right _ hb.le
  calc
    (s.card : ℝ) * b = ∑ _p ∈ s, b := by simp
    _ ≤ ∑ p ∈ s, X p := Finset.sum_le_sum fun _ hp => (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p, X p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => by unfold X; positivity)
    _ < _ := by rw [mul_right_comm ε]; exact h

end Shellsort
