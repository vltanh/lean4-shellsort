module

public import Shellsort.Triangle

@[expose] public section

namespace Shellsort

open Finset

def rot (w c k : ℕ) := if c + k < w then c + k else c + k - w

lemma rot_lt {w c k : ℕ} (hc : c < w) (hk : k < w) : rot w c k < w := by
  unfold rot
  split <;> omega

lemma rot_inv {w c e : ℕ} (_hc : c ≤ w) (_he : e ≤ w) (h : c + e = w)
    {k : ℕ} (hk : k < w) : rot w e (rot w c k) = k := by
  unfold rot
  split_ifs <;> omega

/-- Distinct rotations cannot both be ballot words, even if their witnesses
are different cuts. Use the smaller cut on the overlapping segment. -/
lemma disjoint {w c e : ℕ} (hc : c < w) (he : e < w)
    {f g : ℕ → ℕ} (hfg : ∀ i, f i ≤ g i)
    (hf : Ballot w (fun k => f (rot w c k)))
    (hg : Ballot w (fun k => g (rot w e k))) : c = e := by
  by_contra hne
  let b := if e < c then c - e else w + c - e
  have hb : 0 < b ∧ b < w := by unfold b; split <;> omega
  have h₁ := hf.2 (w - b) (by omega) (by omega)
  have h₂ := hg.2 b hb.1 hb.2
  have h₃ : (∑ k ∈ range (w - b), f (rot w c k)) ≤
      ∑ k ∈ range (w - b), g (rot w e (b + k)) := by
    apply sum_le_sum
    intro k hk
    rw [mem_range] at hk
    have eq : rot w e (b + k) = rot w c k := by
      have hb' : e + b = c ∨ e + b = w + c := by unfold b; split <;> omega
      unfold rot
      split_ifs <;> omega
    rw [eq]
    apply hfg
  have h₄ := sum_range_add (fun k => g (rot w e k)) b (w - b)
  rw [Nat.add_sub_of_le hb.2.le, hg.1] at h₄
  dsimp only at h₁ h₂
  omega

def turn (m j w c i : ℕ) : ℕ :=
  if j ≤ i ∧ i < j + w then j + rot w c (i - j)
  else if m + j ≤ i ∧ i < m + j + w then m + j + rot w c (i - (m + j))
  else i

lemma turn_left {m j w c k : ℕ} (hk : k < w) :
    turn m j w c (j + k) = j + rot w c k := by
  simp [turn, hk]

lemma turn_right {m j w c k : ℕ} (hj : j + w ≤ m) (hk : k < w) :
    turn m j w c (m + j + k) = m + j + rot w c k := by
  rw [turn, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

lemma turn_lt {m j w c i : ℕ} (hj : j + w ≤ m) (hc : c ≤ w) (hi : i < 2 * m) :
    turn m j w c i < 2 * m := by
  unfold turn rot
  split_ifs <;> omega

lemma turn_inv {m j w c e : ℕ} (hj : j + w ≤ m) (hc : c ≤ w) (he : e ≤ w)
    (h : c + e = w) (i : ℕ) : turn m j w e (turn m j w c i) = i := by
  by_cases h₁ : j ≤ i ∧ i < j + w
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    have hk : rot w c k < w := by unfold rot; split <;> omega
    rw [turn_left (by omega : k < w), turn_left hk, rot_inv hc he h (by omega)]
  by_cases h₂ : m + j ≤ i ∧ i < m + j + w
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    have hk : rot w c k < w := by unfold rot; split <;> omega
    rw [turn_right hj (by omega : k < w), turn_right hj hk, rot_inv hc he h (by omega)]
  simp [turn, h₁, h₂]

abbrev Inputs (m : ℕ) := Equiv.Perm (Fin (2 * m))

def rotate {m j w c : ℕ} (hj : j + w ≤ m) (hc : c < w) : Inputs m where
  toFun i := ⟨turn m j w c i, turn_lt hj hc.le i.isLt⟩
  invFun i := ⟨turn m j w (w - c) i, turn_lt hj (by omega) i.isLt⟩
  left_inv i := Fin.ext (turn_inv hj hc.le (by omega : w - c ≤ w) (by omega) i)
  right_inv i := Fin.ext (turn_inv hj (by omega : w - c ≤ w) hc.le (by omega) i)

def keys {m : ℕ} (p : Inputs m) : Keys := fun i =>
  if hi : i < 2 * m then (p ⟨i, hi⟩).val else 0

lemma rotated_col {m j w c : ℕ} (hj : j + w ≤ m) (hc : c < w)
    (p : Inputs m) (t k : ℕ) (hk : k < w) :
    cols m j t (keys (p * rotate hj hc)) k = cols m j t (keys p) (rot w c k) := by
  have ht : ∀ i, i < 2 * m → keys (p * rotate hj hc) i = keys p (turn m j w c i) := by
    intro i hi
    rw [keys, dite_eq_left hi, keys, dite_eq_left (turn_lt hj hc.le hi)]
    rfl
  rw [cols, cols, ht _ (by omega), ht _ (by omega), turn_left hk, turn_right hj hk]

noncomputable def swap (m j d : ℕ) (a : Keys) : ℕ :=
  if before m a d (m + j) < before m a d (j + d) then 1 else 0

theorem pair_bound {m j d : ℕ} (h₁ : d < j) (h₂ : j + d < m - d) :
    (d + 1) * (∑ p : Inputs m, swap m j d (keys p)) ≤ Fintype.card (Inputs m) := by
  have hj : j + (d + 1) ≤ m := by omega
  let f := fun (p : Inputs m) (c : Fin (d + 1)) => swap m j d (keys (p * rotate hj c.isLt))
  have wit : ∀ p c, f p c ≠ 0 → ∃ t,
      Ballot (d + 1) (fun k => cols m j t (keys p) (rot (d + 1) c k)) := by
    intro p c h
    have H := swap_ballot (a := keys (p * rotate hj c.isLt)) h₁ h₂
    simp only [f, swap] at h
    split at h
    · rename_i hx
      obtain ⟨t, ht⟩ := H hx
      have eq : ∀ u, u ≤ d + 1 → (∑ k ∈ range u, cols m j t (keys (p * rotate hj c.isLt)) k) =
          ∑ k ∈ range u, cols m j t (keys p) (rot (d + 1) c k) := by
        intro u hu
        exact sum_congr rfl fun k hk => rotated_col hj c.isLt p t k ((mem_range.mp hk).trans_le hu)
      exact ⟨t, (eq _ le_rfl).symm.trans ht.1, fun u hu hl =>
        (ht.2 u hu hl).trans_eq (eq u hl.le)⟩
    · contradiction
  have mono : ∀ (p : Inputs m) (t u : ℕ), t ≤ u → ∀ k,
      cols m j t (keys p) k ≤ cols m j u (keys p) k := by
    intro p t u ht k
    unfold cols bit
    split_ifs <;> omega
  have one : ∀ p, ∑ c, f p c ≤ 1 := by
    intro p
    by_cases hx : ∃ c, f p c ≠ 0
    · obtain ⟨c, hc⟩ := hx
      rw [sum_eq_single c]
      · unfold f swap
        split <;> omega
      · intro e _ he
        by_contra hx
        obtain ⟨t, ht⟩ := wit p c hc
        obtain ⟨u, hu⟩ := wit p e hx
        apply he
        apply Fin.ext
        rcases le_total t u with h|h
        · exact (disjoint c.isLt e.isLt (mono p t u h) ht hu).symm
        · exact disjoint e.isLt c.isLt (mono p u t h) hu ht
      · simp
    · push Not at hx
      simp [hx]
  have eq : ∀ c, (∑ p, f p c) = ∑ p : Inputs m, swap m j d (keys p) :=
    fun c => Equiv.sum_comp (Equiv.mulRight (rotate hj c.isLt)) (fun p => swap m j d (keys p))
  have H := sum_le_sum (s := univ) (fun p _ => one p)
  rw [sum_comm] at H
  simpa [eq] using H

end Shellsort
