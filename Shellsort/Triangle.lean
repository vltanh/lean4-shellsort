module

public import Shellsort.Chains

/-! A swap in the triangular array of comparisons forces a ballot condition. -/

@[expose] public section

namespace Shellsort

open Finset

/-- On a two-key chain the order statistic is a comparator. -/
lemma pair_sort {n h i : ℕ} (a : Keys) (hi : i < h) (hj : i + h < n)
    (hk : n ≤ i + h + h) : sort n h a i = min (a i) (a (i + h)) ∧
    sort n h a (i + h) = max (a i) (a (i + h)) := by
  have aux : ∀ k, k = i ∨ k = i + h → ∀ t, score n h a k t =
      term h a k t i + term h a k t (i + h) := by
    intro k ek t
    have hk' : i ≡ k [MOD h] := by
      rcases ek with rfl|rfl
      · exact Nat.ModEq.refl _
      · simp [Nat.ModEq]
    have e : score n h a k t = ∑ j ∈ ({i, i + h} : Finset ℕ), term h a k t j := by
      symm
      apply sum_subset
      · intro j h'
        simp only [mem_insert, mem_singleton] at h'
        rw [mem_range]
        omega
      intro j hj' hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range] at hj'
      apply ite_eq_right
      intro hd
      have he := hk'.trans (Nat.modEq_iff_dvd.mpr hd)
      have he' : (i + h) ≡ j [MOD h] := by simpa [Nat.ModEq] using he
      have h₁ := he.le_of_lt_add (by omega)
      by_cases lt : j < i + h
      · have := he.symm.le_of_lt_add lt
        omega
      · have := he'.symm.le_of_lt_add (by omega)
        omega
    rw [e, sum_pair (by omega : i ≠ i + h)]
  have eq₁ : ∀ t, sort n h a i ≤ t ↔ min (a i) (a (i + h)) ≤ t := by
    intro t
    rw [cut (by omega : i < n), aux i (.inl rfl), min_le_iff]
    simp only [term, Nat.cast_add, sub_self, dvd_zero, ite_true, add_sub_cancel_left, dvd_refl]
    split_ifs <;> omega
  have eq₂ : ∀ t, sort n h a (i + h) ≤ t ↔ max (a i) (a (i + h)) ≤ t := by
    intro t
    rw [cut hj, aux (i + h) (.inr rfl), max_le_iff]
    simp only [term, Nat.cast_add, sub_self, dvd_zero, ite_true, sub_add_cancel_left,
      dvd_neg, dvd_refl]
    split_ifs <;> omega
  exact ⟨le_antisymm ((eq₁ _).mpr le_rfl) ((eq₁ _).mp le_rfl),
    le_antisymm ((eq₂ _).mpr le_rfl) ((eq₂ _).mp le_rfl)⟩

noncomputable def before (m : ℕ) (a : Keys) : ℕ → Keys
  | 0 => a
  | d + 1 => sort (2 * m) (m - d) (before m a d)

def bit (t x : ℕ) : ℕ := if x ≤ t then 1 else 0

def cols (m j t : ℕ) (a : Keys) (k : ℕ) :=
  bit t (a (j + k)) + bit t (a (m + j + k))

def Ballot (w : ℕ) (f : ℕ → ℕ) : Prop :=
  (∑ k ∈ range w, f k) = w ∧ ∀ u, 0 < u → u < w → u < ∑ k ∈ range u, f k

/-- A necessary strict prefix condition on the input columns of a swapping pair. -/
theorem swap_ballot {m j d : ℕ} {a : Keys} (h₁ : d < j) (h₂ : j + d < m - d)
    (hx : before m a d (m + j) < before m a d (j + d)) :
    ∃ t, Ballot (d + 1) (cols m j t a) := by
  let t := before m a d (m + j)
  let L := fun s k => before m a s (j + k)
  let R := fun s k => before m a s (m + j + k)
  have pair : ∀ s k, s + k ≤ d → L (s + 1) (s + k) = min (L s (s + k)) (R s k) ∧
      R (s + 1) k = max (L s (s + k)) (R s k) := by
    intro s k hsk
    have h := pair_sort (n := 2 * m) (i := j + (s + k)) (h := m - s) (before m a s)
      (by omega) (by omega) (by omega)
    rw [show j + (s + k) + (m - s) = m + j + k by omega] at h
    exact h
  have ends : ∀ s, s ≤ d → R s 0 ≤ t ∧ t < L s d := by
    intro s hs
    induction hs using Nat.decreasingInduction with
    | self => exact ⟨le_rfl, hx⟩
    | of_succ s hs ih =>
      obtain ⟨hr, hl⟩ := ih
      rw [(pair s 0 (by omega)).2, max_le_iff] at hr
      have hh := (pair s (d - s) (by omega)).1
      rw [Nat.add_sub_of_le (by omega : s ≤ d)] at hh
      rw [hh, lt_min_iff] at hl
      exact ⟨hr.2, hl.1⟩
  let S := fun s u => ∑ k ∈ range u, (bit t (L s (s + k)) + bit t (R s k))
  have step : ∀ s u, s + u ≤ d → S s (u + 1) =
      S (s + 1) u + 1 + bit t (R (s + 1) u) := by
    intro s u hu
    have E : S s (u + 1) =
        ∑ k ∈ range (u + 1), (bit t (L (s + 1) (s + k)) + bit t (R (s + 1) k)) := by
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      obtain ⟨hl, hr⟩ := pair s k (by omega)
      rw [hl, hr]
      rcases le_total (L s (s + k)) (R s k) with le|le
      · rw [min_eq_left le, max_eq_right le]
      · rw [min_eq_right le, max_eq_left le, add_comm]
    have lo : bit t (L (s + 1) (s + 0)) = 1 := by
      rw [(pair s 0 (by omega)).1]
      exact ite_eq_left ((min_le_right _ _).trans (ends s (by omega)).1)
    rw [E, sum_add_distrib, sum_range_succ' (fun k => bit t (L (s + 1) (s + k))),
      sum_range_succ (fun k => bit t (R (s + 1) k)), lo]
    unfold S
    rw [sum_add_distrib]
    have hL : (fun k => bit t (L (s + 1) (s + (k + 1)))) =
        (fun k => bit t (L (s + 1) (s + 1 + k))) := by
      funext k; rw [show s + (k + 1) = s + 1 + k by omega]
    rw [hL]
    omega
  have full : ∀ u s, s + u = d → S s (u + 1) = u + 1 := by
    intro u
    induction u with
    | zero =>
      intro s hs
      have hr := (ends s (by omega)).1
      have hl := (ends s (by omega)).2
      have e : s = d := by omega
      subst s
      simp [S, bit, hr, hl.not_ge]
    | succ u ih =>
      intro s hs
      have E := (pair s (u + 1) (by omega)).2
      rw [hs] at E
      have high : t < R (s + 1) (u + 1) := by
        rw [E]
        exact (ends s (by omega)).2.trans_le (le_max_left _ _)
      rw [step s (u + 1) (by omega), ih (s + 1) (by omega), bit, ite_eq_right high.not_ge]
  have strict : ∀ u s, s + u < d → u + 1 < S s (u + 1) := by
    intro u
    induction u with
    | zero =>
      intro s hs
      have low : bit t (R (s + 1) 0) = 1 := ite_eq_left (ends (s + 1) (by omega)).1
      rw [step s 0 (by omega), low]
      omega
    | succ u ih =>
      intro s hs
      rw [step s (u + 1) (by omega)]
      have := ih (s + 1) (by omega)
      omega
  have eq : ∀ u, (∑ k ∈ range u, cols m j t a k) = S 0 u := by
    intro u
    simp [S, L, R, cols, before]
  refine ⟨t, by rw [eq]; exact full d 0 (by omega), ?_⟩
  rintro (_|u) hu hu'
  · omega
  rw [eq]
  exact strict u 0 (by omega)

end Shellsort
