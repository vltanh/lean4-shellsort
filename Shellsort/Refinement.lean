module

public import Shellsort.Inversions
public import Shellsort.LogPasses
public import Shellsort.Pratt

/-! Connect the order-statistic cost used by both counterexamples to the
coupled rank-cut execution model. Every gap sort admits an execution with
exactly as many adjacent exchanges as input chain inversions. -/

@[expose] public section

namespace Shellsort

open Finset Uncertainty

noncomputable section

variable {n h i j : ℕ}

def encode (n : ℕ) (a : Keys) (k i : ℕ) : ℝ :=
  if i < n then (if a i < k then 1 else 0) else 0

lemma realize (a : Keys) (hh : 0 < h) :
    Moves n h (encode n a) (encode n (sort n h a)) (exchanges n h a) := by
  induction a using WellFounded.induction (measure (exchanges n h)).wf with
  | h a ih =>
    by_cases ord : Ordered n h a
    · have e : pairs n h a = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨u, v⟩ hm
        obtain ⟨hm, hl, he, hx⟩ := mem_filter.mp hm
        exact hx.not_ge (along ord (mem_range.mp (mem_product.mp hm).2) he hl.le)
      rw [ordered_fixed ord, ← pairs_card _ _ hh, e, card_empty]
      exact Moves.done _
    unfold Ordered at ord
    push Not at ord
    obtain ⟨i, hi, hx⟩ := ord
    have hd := exchange_drop hh hi hx
    have t := ih (a ∘ flip i h) (by change exchanges _ _ _ < exchanges _ _ _; omega)
    rw [sort_flip a hh hi] at t
    rw [← hd]
    refine Moves.step i hi hh ?_ ?_ ?_ t
    · intro k
      simp [encode, hi, show i < n by omega, flip, hh.ne']
    · intro k
      simp [encode, hi, show i < n by omega, flip]
    · intro k j hj hj'
      simp [encode, flip, hj, hj']

lemma lane_mod (hj : j < h) (hi : i < n) : i ∈ lane n h j ↔ i % h = j := by
  constructor
  · intro he
    obtain ⟨u, _, rfl⟩ := mem_image.mp he
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · intro he
    apply mem_image.mpr
    refine ⟨i / h, mem_range.mpr ((Nat.div_le_self i h).trans_lt hi), ?_⟩
    rw [Nat.mul_comm, ← he, Nat.div_add_mod]

lemma lane_conserve {x : ℕ} {A B : ℕ → ℕ → ℝ} (m : Moves n h A B x)
    (k : ℕ) (hj : j < h) :
    ∑ i ∈ lane n h j, A k i = ∑ i ∈ lane n h j, B k i := by
  induction m with
  | done => rfl
  | @step A B D x i hi hh left right rest tail ih =>
    rw [← ih]
    have eq : i + h ∈ lane n h j ↔ i ∈ lane n h j := by
      rw [lane_mod hj hi, lane_mod hj (by omega : i < n), Nat.add_mod_right]
    by_cases he : i ∈ lane n h j
    · rw [← sub_eq_zero, ← sum_sub_distrib]
      have sub : ({i, i + h} : Finset ℕ) ⊆ lane n h j := by
        simp [insert_subset_iff, he, eq]
      have H := sum_subset (f := fun u => A k u - B k u) sub (by
        intro u _ hu
        simp only [mem_insert, mem_singleton, not_or] at hu
        rw [rest _ _ hu.1 hu.2, sub_self])
      rw [← H, sum_pair (by omega : i ≠ i + h), left, right]
      ring
    apply sum_congr rfl
    intro u hu
    exact rest k u (by rintro rfl; contradiction) (by rintro rfl; exact he (eq.mp hu))

def cuts (n : ℕ) (A : Orders n → Keys) : Bits (Orders n) :=
  fun k i p => encode n (A p) k i

lemma sorted_stage (A : Orders n → Keys) (hh : 0 < h) :
    Stage n h (range (n + 1)) (cuts n A) (cuts n (fun p => sort n h (A p)))
      (fun p => exchanges n h (A p)) := by
  refine ⟨hh, ?_, ?_, fun p => realize (A p) hh⟩
  · intro k _
    constructor
    · intro i p
      unfold cuts encode
      split_ifs <;> simp
    · intro i hi p
      exact ite_eq_right hi.not_gt
  · intro k _ j hj
    rw [mem_range] at hj
    refine ⟨fun p => lane_conserve (realize (A p) hh) k hj, ?_, ?_⟩
    · intro p u hu v hv huv
      unfold cuts encode
      by_cases h₁ : v < n
      · have h₂ := huv.trans_lt h₁
        have he : u ≡ v [MOD h] := ((lane_mod hj h₂).mp hu).trans ((lane_mod hj h₁).mp hv).symm
        have ho := along (ordered_sort (n := n) (h := h) (g := h) (A p) (dvd_refl _)) h₁ he huv
        rw [ite_eq_left h₁, ite_eq_left h₂]
        split_ifs <;> norm_num
        rename_i hv' hu'
        exact hu' (ho.trans_lt hv')
      rw [ite_eq_right h₁]
      split_ifs <;> norm_num
    · intro u _ p
      unfold cuts encode
      split_ifs <;> simp

lemma planned (l : List ℕ) (hs : l.Pairwise (· > ·)) (hu : 1 ∈ l)
    (hp : ∀ h ∈ l, 0 < h) (w : ℝ) (hw : ∀ h ∈ l, w ≤ (h : ℝ)⁻¹)
    (A : Orders n → Keys) : Plan n w (cuts n A) (l.length - 1) (fun p => cost n l (A p)) := by
  induction l generalizing w A with
  | nil => simp at hu
  | cons h l ih =>
    obtain ⟨hl, hs⟩ := List.pairwise_cons.mp hs
    have hh := hp h (by simp)
    have h₁ := hw h (by simp)
    cases l with
    | nil =>
      simp at hu
      subst h
      simp only [Nat.cast_one, inv_one] at h₁
      simp only [cost, Nat.add_zero, List.length_cons, List.length_nil, Nat.add_sub_cancel]
      exact Plan.last h₁ (sorted_stage A (by decide))
    | cons j l =>
      have hp' : ∀ u ∈ j :: l, 0 < u := fun u he => hp u (List.mem_cons_of_mem _ he)
      have hu' : 1 ∈ j :: l := by
        rcases List.mem_cons.mp hu with e|e
        · have := hl j (by simp)
          have := hp' j (by simp)
          omega
        exact e
      have hw' : ∀ u ∈ j :: l, (h : ℝ)⁻¹ ≤ (u : ℝ)⁻¹ := by
        intro u he
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by exact_mod_cast hp' u he : (0 : ℝ) < u)
          (by exact_mod_cast (hl u he).le)
      exact Plan.step h₁ (sorted_stage A hh)
        (ih hs hu' hp' _ hw' (fun p => sort n h (A p)))

theorem valid_plan {H : List ℕ} (hv : Valid n H) :
    Plan n 0 (input n) (H.length - 1) (fun p => cost n H (arrayOf p)) := by
  have e : input n = cuts n arrayOf := by
    funext k i p
    by_cases hi : i < n <;> simp [input, cuts, encode, arrayOf, hi]
  rw [e]
  exact planned H (List.pairwise_cons.mp hv.1).2 hv.2.1 hv.2.2 0 (by intros; positivity) _

/-- Theorem 1.2. Finite lower bound for the uniform mean exchange count. -/
theorem lower_bound {H : List ℕ} (hv : Valid n H) (hn : 64 ≤ n) (hp : 3 ≤ H.length) :
    let q := H.length - 1
    (n : ℝ) * q / 48 * (((n : ℝ) / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤ meanCost n H :=
  uniform_bound hn (by omega) (valid_plan hv)

/-- Explicit asymptotic constant for every fixed K. -/
theorem lower_log {H : List ℕ} (hv : Valid n H) (hn : 4096 ≤ n) (hp : 3 ≤ H.length)
    {K : ℝ} (hk : 0 < K) (hl : (H.length : ℝ) ≤ K * Real.log n) :
    (n : ℝ) * H.length * ((n : ℝ) ^ (1 / ((H.length - 1 : ℕ) : ℝ))) ≤
      6144 * (4 * K + 1) ^ 2 * meanCost n H := by
  have he : ((H.length - 1 : ℕ) : ℝ) + 1 = H.length := by
    exact_mod_cast (by omega : H.length - 1 + 1 = H.length)
  have ht := logarithmic_pass_bound hn (by omega) hk (he.le.trans hl) (valid_plan hv)
  rw [he] at ht
  exact ht

end
end Shellsort
