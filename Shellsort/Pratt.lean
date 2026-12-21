module

public import Shellsort.Chains
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Shellsort

open Finset

def smooth (h : ℕ) : Prop := ∃ a b : ℕ, h = 2 ^ a * 3 ^ b

/-- Strict cutoff 4h < n, with redundant exponent bounds to make the set finite. -/
def grid (n K : ℕ) : Finset ℕ :=
  (((range K) ×ˢ (range K)).image (fun p => 2 ^ p.1 * 3 ^ p.2)).filter (fun h => 4 * h < n)

def pratt (n K : ℕ) := (grid n K).sort (· ≥ ·)

theorem smooth_pos {h : ℕ} (hs : smooth h) : 0 < h := by
  obtain ⟨a, b, rfl⟩ := hs
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem pratt_mem {h n K : ℕ} (hn : n ≤ 2 ^ K) :
    h ∈ pratt n K ↔ smooth h ∧ 4 * h < n := by
  rw [pratt, mem_sort, grid, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨⟨a, b⟩, _, rfl⟩, hh⟩
    exact ⟨⟨a, b, rfl⟩, hh⟩
  · rintro ⟨⟨a, b, rfl⟩, hh⟩
    have ha := Nat.le_mul_of_pos_right (2 ^ a) (Nat.pow_pos (by decide : 0 < 3) (n := b))
    have hb := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) b).trans
      (Nat.le_mul_of_pos_left (3 ^ b) (Nat.pow_pos (by decide : 0 < 2) (n := a)))
    refine ⟨⟨(a, b), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, rfl⟩, hh⟩ <;>
      dsimp only <;> apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <;> omega

theorem pratt_size (n K : ℕ) : (pratt n K).length ≤ K * K := by
  rw [pratt, length_sort, grid]
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

/-- All required larger smooth gaps are either already enforced, or still to come. -/
theorem suffix_bound {n : ℕ} (l : List ℕ) (a : Keys) (hl : l.Pairwise (· > ·))
    (hs : ∀ h ∈ l, smooth h)
    (inv : ∀ j, smooth j → 4 * j < n → j ∉ l → Ordered n j a) :
    cost n l a ≤ l.length * (11 * n) := by
  induction l generalizing a with
  | nil => simp [cost]
  | cons h l ih =>
    obtain ⟨ht, hp⟩ := List.pairwise_cons.mp hl
    have sh := hs h (by simp)
    have hh := smooth_pos sh
    have step : exchanges n h a ≤ 11 * n := by
      by_cases large : n ≤ 12 * h
      · rw [Nat.mul_comm]
        exact short_chains a large (by omega)
      have prior : ∀ j, h < j → smooth j → 4 * j < n → Ordered n j a := by
        intro j hj sj hsmall
        apply inv j sj hsmall
        simp only [List.mem_cons]
        rintro (rfl | hm)
        · omega
        · have := ht _ hm
          omega
      obtain ⟨u, v, e⟩ := sh
      have s₂ : smooth (2 * h) := ⟨u + 1, v, by rw [e, pow_succ]; ring⟩
      have s₃ : smooth (3 * h) := ⟨u, v + 1, by rw [e, pow_succ]; ring⟩
      have b := two_three (prior _ (by omega) s₂ (by omega)) (prior _ (by omega) s₃ (by omega))
      omega
    have tail := ih (sort n h a) hp (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    have H : cost n l (sort n h a) ≤ l.length * (11 * n) := by
      apply tail
      intro j sj lt hj
      by_cases eq : j = h
      · subst j
        exact ordered_sort _ (dvd_refl _)
      exact preserve (inv j sj lt (by simp [eq, hj])) _
    rw [cost, List.length_cons, Nat.succ_mul]
    omega

theorem pratt_bound {n K : ℕ} (hn : n ≤ 2 ^ K) (a : Keys) :
    cost n (pratt n K) a ≤ K * K * (11 * n) := by
  refine le_trans (suffix_bound _ _ (sortedGT_sort _).pairwise ?_ ?_)
    (Nat.mul_le_mul_right _ (pratt_size n K))
  · exact fun _ hj => ((pratt_mem hn).mp hj).1
  · exact fun _ sj hl hm => False.elim (hm ((pratt_mem hn).mpr ⟨sj, hl⟩))

def block (top r : ℕ) : List ℕ := (List.range r).map (top - ·)

lemma block_mem {top r h : ℕ} (hr : r ≤ top) :
    h ∈ block top r ↔ top - r < h ∧ h ≤ top := by
  simp only [block, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · exact fun hh => ⟨top - h, by omega, by omega⟩

lemma block_desc {top r : ℕ} (hr : r ≤ top) :
    (block top r).Pairwise (· > ·) := by
  rw [block, List.pairwise_map]
  apply List.pairwise_lt_range.imp_of_mem
  intro i j hi hj hij
  simp only [List.mem_range] at hi hj
  omega

theorem table_valid {top r n K : ℕ} (hr : r ≤ top) (ht : top < n)
    (hmin : n ≤ 4 * (top - r + 1)) (hn : n ≤ 2 ^ K) (hn' : 4 < n) :
    Valid n (block top r ++ pratt n K) := by
  have head := fun {h} => (block_mem (h := h) hr).mp
  have tail := fun {h} => (pratt_mem (h := h) hn).mp
  refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr
    ⟨block_desc hr, (sortedGT_sort _).pairwise, ?_⟩⟩, List.mem_append_right _
      ((pratt_mem hn).mpr ⟨⟨0, 0, rfl⟩, by omega⟩), ?_⟩
  · intro h hm
    rcases List.mem_append.mp hm with hb|hp
    · exact (head hb).2.trans_lt ht
    · have := (tail hp).2
      omega
  · intro i hi j hj
    have := head hi
    have := (tail hj).2
    omega
  · intro h hm
    rcases List.mem_append.mp hm with hb|hp
    · exact lt_of_le_of_lt (Nat.zero_le _) (head hb).1
    · exact smooth_pos (tail hp).1

theorem prefix_bound {n r : ℕ} (l t : List ℕ) (hr : 2 * r ≤ n)
    (hl : ∀ h ∈ l, n ≤ h + r) (B : ℕ) (ht : ∀ a, cost n t a ≤ B) (a : Keys) :
    cost n (l ++ t) a ≤ l.length * r + B := by
  induction l generalizing a with
  | nil => simpa using ht a
  | cons h l ih =>
    have H := hl h (by simp)
    have H₁ := short_chains (n := n) (h := h) (b := r) (c := 1) a (by omega) (by omega)
    have H₂ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (sort n h a)
    rw [List.cons_append, cost, List.length_cons, Nat.succ_mul]
    omega

end Shellsort
