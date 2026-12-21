module

public import Shellsort.Execution
public import Shellsort.Draws

/-! Transfer from independent finite draws to the uniform input permutation.
The cost on each permutation is retained while thresholding its keys. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

variable {n h q : ℕ} {w : ℝ}

def input (n : ℕ) : Bits (Orders n) := fun k i p =>
  if hi : i < n then (if (p ⟨i, hi⟩).val < k then 1 else 0) else 0

/-- The execution uses one fixed gap list on all permutations. At every gap
there is one sequence of swaps per permutation. That sequence has to realize
the chain sort at *all* rank cuts. It may include unnecessary exchanges. -/
inductive Plan (n : ℕ) : ℝ → Bits (Orders n) → ℕ → (Orders n → ℕ) → Prop
  | last {w : ℝ} {Y Z : Bits (Orders n)} {x : Orders n → ℕ}
      (hw : w ≤ 1) (stage : Stage n 1 (range (n + 1)) Y Z x) :
      Plan n w Y 0 x
  | step {w : ℝ} {Y Z : Bits (Orders n)} {h : ℕ} {x : Orders n → ℕ} {q : ℕ} {X : Orders n → ℕ}
      (hw : w ≤ (h : ℝ)⁻¹) (stage : Stage n h (range (n + 1)) Y Z x)
      (next : Plan n (h : ℝ)⁻¹ Z q X) :
      Plan n w Y (q + 1) (fun p => x p + X p)

def sample (r : Orders n) (Y : Bits (Orders n)) : Bits (Draws n) :=
  fun k i a => Y (high (reindex r a) k).card i (randomized r a)

lemma sampled_input (r : Orders n) : sample r (input n) = draws n := by
  funext k i a
  unfold sample input draws randomized
  by_cases hi : i < n
  · rw [dite_eq_left hi, dite_eq_left hi, Equiv.Perm.mul_apply]
    simp only [rank_cut]
    simp [reindex]
  · rw [dite_eq_right hi, dite_eq_right hi]

lemma Moves.project {A B : ℕ → ℕ → ℝ} {x : ℕ} (m : Moves n h A B x) (f : ℕ → ℕ) :
    Moves n h (fun k i => A (f k) i) (fun k i => B (f k) i) x := by
  induction m with
  | done => exact Moves.done _
  | step i hi hh left right rest _ ih =>
    exact Moves.step i hi hh (fun k => left (f k)) (fun k => right (f k))
      (fun k => rest (f k)) ih

variable {Y Z : Bits (Orders n)} {x X : Orders n → ℕ}

lemma Stage.sampled (p : Stage n h (range (n + 1)) Y Z x) (r : Orders n) :
    Stage n h (central n) (sample r Y) (sample r Z) (fun a => x (randomized r a)) := by
  have hc : ∀ (a : Draws n) k, (high a k).card ∈ range (n + 1) := by
    intro a k
    rw [mem_range, Nat.lt_succ_iff]
    simpa using (card_le_univ (high a k))
  refine ⟨p.positive, ?_, ?_, fun a => (p.moves (randomized r a)).project
    (fun k => (high (reindex r a) k).card)⟩
  · intro k _
    exact ⟨fun i a => (p.output _ (hc (reindex r a) k)).bits i (randomized r a),
      fun i hi a => (p.output _ (hc (reindex r a) k)).pad i hi (randomized r a)⟩
  · intro k _ j hj
    have H := fun a => p.sorts _ (hc (reindex r a) k) j hj
    exact ⟨fun a => (H a).same (randomized r a),
      fun a => (H a).ordered (randomized r a),
      fun i hi a => (H a).bits i hi (randomized r a)⟩

lemma Plan.sampled (plan : Plan n w Y q X) (r : Orders n) :
    Execution n (central n) w (sample r Y) q (E fun a => (X (randomized r a) : ℝ)) := by
  induction plan with
  | last hw stage => exact .last hw (stage.sampled r)
  | step hw stage _ ih =>
    simp only [Nat.cast_add, add]
    exact .step hw (stage.sampled r) ih

/-- A plan with q passes before the unit pass satisfies the finite mean bound. -/
theorem uniform_bound (hn : 64 ≤ n) (hq : 2 ≤ q) (plan : Plan n 0 (input n) q X) :
    (n : ℝ) * q / 48 * (((n : ℝ) / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤
      (∑ π : Orders n, (X π : ℝ)) / Fintype.card (Orders n) := by
  let : NeZero n := ⟨by omega⟩
  apply averaging (fun π => (X π : ℝ))
  intro r
  have H := plan.sampled r
  rw [sampled_input] at H
  have hc : ∀ k ∈ central n, k ≤ n := by
    intro k hk
    have := (mem_Icc.mp hk).2
    omega
  exact H.bound hn hq (central_size n) hc (fun k _ => draws_shift k)
    (fun k hk => draws_variance (hc k hk)) (central_means hn)

end
end Shellsort.Uncertainty
