module

public import Shellsort.Half

@[expose] public section

namespace Shellsort

open Finset

lemma cost_append_block (m r : ℕ) (a : Keys) (l : List ℕ) :
    cost (2 * m) (block m r ++ l) a =
    (∑ d ∈ range r, exchanges (2 * m) (m - d) (before m a d)) +
      cost (2 * m) l (before m a r) := by
  induction r generalizing l with
  | zero => simp [block, before]
  | succ r ih =>
    have eq : block m (r + 1) = block m r ++ [m - r] := by
      simp [block, List.range_succ]
    rw [eq, List.append_assoc, ih, List.singleton_append, cost, sum_range_succ, before, add_assoc]

noncomputable def X (m d : ℕ) :=
  ∑ p : Inputs m, exchanges (2 * m) (m - d) (before m (keys p) d)

lemma phase (m r C : ℕ) (hr : 3 * r ≤ m) :
    C * (∑ d ∈ range r, X m d) ≤
      (r * (C * (8 * r + 2) + m) + C * (C * m)) * pop m := by
  have part : ∀ d ∈ range r, C * X m d ≤
      (C * (8 * r + 2) + m) * pop m + (if d < C then C * m * pop m else 0) := by
    intro d hd
    rw [mem_range] at hd
    have h : (d + 1) * X m d ≤ ((d + 1) * (8 * d + 2) + m) * pop m := pass_total (by omega)
    have h' : C * ((d + 1) * X m d) ≤ C * (((d + 1) * (8 * d + 2) + m) * pop m) :=
      Nat.mul_le_mul_left _ h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d + 1 by omega)
    rw [Nat.mul_left_comm]
    apply h'.trans
    split
    · rename_i hd'
      have ht : C * m ≤ (d + 1) * (m + C * m) := by
        apply le_trans (Nat.le_add_left _ m)
        exact Nat.le_mul_of_pos_left _ (by omega)
      have h₁ := Nat.mul_le_mul_left (C * (d + 1)) (show 8 * d + 2 ≤ 8 * r + 2 by omega)
      nlinarith only [Nat.mul_le_mul_right (pop m) ht, Nat.mul_le_mul_right (pop m) h₁]
    · rename_i hd'
      have ht := Nat.mul_le_mul_right (m * pop m) (show C ≤ d + 1 by omega)
      have h₁ := Nat.mul_le_mul_left (C * (d + 1) * pop m) (show 8 * d + 2 ≤ 8 * r + 2 by omega)
      linarith only [ht, h₁]
  rw [mul_sum]
  apply (sum_le_sum part).trans
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
  have h : ((range r).filter (· < C)).card ≤ C := by
    apply le_trans _ (card_range C).le
    exact card_le_card (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  linarith only [Nat.mul_le_mul_right (C * m * pop m) h]

theorem half_upper {m r K : ℕ} (hr : 3 * r ≤ m) (hn : 2 * m ≤ 2 ^ K) (C : ℕ) :
    C * (∑ p : Inputs m, cost (2 * m) (block m r ++ pratt (2 * m) K) (keys p)) ≤
      (r * m + C * (r * (8 * r + 2) + C * m + K * K * (11 * (2 * m)))) * pop m := by
  simp only [cost_append_block, sum_add_distrib]
  rw [sum_comm, mul_add]
  have h := sum_le_sum (s := univ) (fun (p : Inputs m) _ => pratt_bound hn (before m (keys p) r))
  rw [sum_const, card_univ, smul_eq_mul] at h
  apply le_trans (Nat.add_le_add (phase m r C hr) (Nat.mul_le_mul_left C h))
  unfold pop
  exact le_of_eq (by ring)

lemma smaller_power (h : ℕ) (hh : 1 < h) : ∃ a : ℕ, 2 ^ a < h ∧ h ≤ 2 * 2 ^ a := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases he : h = 2
    · exact ⟨0, by simp [he]⟩
    obtain ⟨a, ha, hb⟩ := ih (h - 1) (by omega) (by omega)
    by_cases ht : h ≤ 2 * 2 ^ a
    · exact ⟨a, by omega, ht⟩
    exact ⟨a + 1, by rw [pow_succ]; omega⟩

lemma dense_block {m r K : ℕ} (hr : 2 ≤ r) (hrm : 3 * r ≤ m) (hn : 2 * m ≤ 2 ^ K)
    (hm : ∃ b : ℕ, m = 2 ^ (b + 1) + 1) : Dense m (block m r ++ pratt (2 * m) K) := by
  have hm' : m ∈ block m r := (block_mem (by omega)).mpr (by omega)
  have bound : ∀ h ∈ block m r ++ pratt (2 * m) K, h ≤ m := by
    intro h hh
    rcases List.mem_append.mp hh with h₁|h₂
    · exact ((block_mem (by omega : r ≤ m)).mp h₁).2
    · have := ((pratt_mem hn).mp h₂).2
      omega
  refine ⟨List.mem_append_left _ hm', bound, ?_⟩
  intro h hh ht
  have hb := bound _ hh
  by_cases he : h = m
  · exact ⟨m - 1, List.mem_append_left _ ((block_mem (by omega)).mpr (by omega)), by omega⟩
  obtain ⟨a, ha, ha'⟩ := smaller_power h ht
  obtain ⟨b, hb'⟩ := hm
  have hab : a < b + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ b by omega)
  rw [pow_succ] at hb'
  exact ⟨2 ^ a, List.mem_append_right _ ((pratt_mem hn).mpr
    ⟨⟨a, 0, by simp⟩, by omega⟩), ha, ha'⟩

lemma remainder_small {C k r m K : ℕ} (hk : 10 ≤ k) (hC : 400 * C < k)
    (hr : k * k * k ≤ r) (hm : m = r * r + 1) (hK : K = 2 * k + 2) :
    C * (r * (8 * r + 2) + C * m + K * K * (11 * (2 * m))) < r * m := by
  have hk' : k ≤ k * k := Nat.le_mul_of_pos_left _ (by omega)
  have hr' : k * k ≤ r := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < k)) hr
  have h₁ : r * (8 * r + 2) ≤ 10 * m := by nlinarith
  have h₂ : K * K ≤ 9 * (k * k) := by nlinarith
  have h₃ : 10 + C + 22 * (K * K) ≤ 400 * (k * k) := by omega
  have h₄ : C * (10 + C + 22 * (K * K)) < r := by
    calc
      _ ≤ C * (400 * (k * k)) := Nat.mul_le_mul_left _ h₃
      _ = 400 * C * (k * k) := by ring
      _ < k * (k * k) := Nat.mul_lt_mul_of_pos_right hC (by omega)
      _ = k * k * k := by ring
      _ ≤ _ := hr
  linarith only [Nat.mul_le_mul_left C h₁, Nat.mul_lt_mul_of_pos_right h₄
    (show 0 < m by omega)]

/-- Uniform permutations of 2m keys. All gaps are at most half the input
length. Dense gives a successor at least half as large for every nonunit gap. -/
theorem half_counterexample (C N : ℕ) :
    ∃ m H, N ≤ 2 * m ∧ Valid (2 * m) H ∧ Dense m H ∧
      C * (∑ p : Inputs m, cost (2 * m) H (keys p)) < (2 * m * H.length) * pop m := by
  let k := 400 * C + N + 10
  let K := 2 * k + 2
  let r := 2 ^ k
  let m := r * r + 1
  have hk : 10 ≤ k := by unfold k; omega
  have hr : k * k * k ≤ r := cube_le_exp _ hk
  have hkr : k ≤ r := (Nat.le_mul_of_pos_left k (Nat.mul_pos (by omega) (by omega))).trans hr
  have hm : m = r * r + 1 := rfl
  have hrm : 3 * r ≤ m := by nlinarith
  have hn : 2 * m ≤ 2 ^ K := by
    have h : 2 ^ K = r * r * 4 := by
      unfold K r
      rw [pow_add, two_mul, pow_add]; rfl
    omega
  have hpow : ∃ b : ℕ, m = 2 ^ (b + 1) + 1 := by
    refine ⟨2 * k - 1, ?_⟩
    rw [show 2 * k - 1 + 1 = 2 * k by omega, two_mul, pow_add]
  have H := table_valid (top := m) (r := r) (by omega) (by omega) (by omega) hn (by omega)
  refine ⟨m, _, (show N ≤ k by unfold k; omega).trans (by omega), H,
    dense_block (by omega) hrm hn hpow, ?_⟩
  have h := remainder_small hk (by unfold k; omega : 400 * C < k) hr hm (rfl : K = 2 * k + 2)
  have hl : r ≤ (block m r ++ pratt (2 * m) K).length := by simp [block]
  apply lt_of_le_of_lt (half_upper hrm hn C)
  apply Nat.mul_lt_mul_of_pos_right _ (show 0 < pop m from Fintype.card_pos)
  linarith only [h, Nat.mul_le_mul_left (2 * m) hl]

end Shellsort
