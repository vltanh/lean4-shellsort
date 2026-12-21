module

public import Shellsort.PassBound
public import Shellsort.Cuts

/-! The potential at cut k subtracts the expected fluctuation left after the final sort
from the error relative to k. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset Real

noncomputable section

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {n h q : ℕ} {c : Finset ℕ} {Y Z : Bits Ω} {w s X : ℝ}

def potential (n : ℕ) (c : Finset ℕ) (Y : Bits Ω) :=
  max 0 (loss n c Y - c.card * (√(n : ℝ) / 2))

lemma fluctuation {A : Ω → ℝ} (hn : 0 < n)
    (hv : E (fun ω => (A ω) ^ 2) ≤ n / 4) : E A ≤ √(n : ℝ) / 2 := by
  let t := √(n : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ 2 = n := Real.sq_sqrt (by positivity)
  have h : E (fun ω => t * A ω) ≤ E (fun ω => (A ω) ^ 2 + t ^ 2 / 4) := by
    apply mono
    intro ω
    nlinarith [sq_nonneg (A ω - t / 2)]
  rw [mul, add, const] at h
  apply le_of_mul_le_mul_left _ ht
  change t * E A ≤ t * (t / 2)
  linarith only [hv, he, h]

/-- The terminal error of a sorted binary word is the absolute deviation
of its count from k. The squared deviation is invariant under sorting. -/
def Finished (n : ℕ) (c : Finset ℕ) (Y : Bits Ω) :=
  ∀ k ∈ c, E (fun ω => (∑ i ∈ range n, err k i (Y k i ω)) ^ 2) ≤ n / 4

lemma end_zero (hn : 0 < n) (hf : Finished n c Y) : potential n c Y = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  unfold loss errors
  rw [average_sum]
  apply le_trans (sum_le_sum fun k hk => fluctuation hn (hf k hk))
  simp

lemma reached (hc : (n : ℝ) ≤ 2 * c.card) (hs : √(n : ℝ) ≤ s)
    (hm : ∀ k ∈ c, s ≤ mass n (Y k)) : n * s ≤ 4 * potential n c Y := by
  have h₁ := (sum_le_sum hm).trans (loss_lower (Y := Y) (n := n))
  rw [sum_const, nsmul_eq_mul] at h₁
  have h₂ : 0 ≤ s := (Real.sqrt_nonneg _).trans hs
  have hp : loss n c Y - c.card * (√(n : ℝ) / 2) ≤ potential n c Y := le_max_right _ _
  linarith only [h₁, hp, mul_le_mul_of_nonneg_right hc h₂,
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg c.card)]

lemma monotone_step {u b : ℝ} (hs : 0 < s) (hb : 0 < b) (hu : s ≤ u) :
    s / √(1 + 6 * s * b) ≤ u / √(1 + 6 * u * b) := by
  have hu' := hs.trans_le hu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have sq : (s*√(1 + 6 * u * b)) ^ 2 ≤ (u*√(1 + 6 * s * b)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ s * u * b by positivity),
      pow_le_pow_left₀ hs.le hu 2]
  exact le_of_sq_le_sq sq (by positivity)

variable [DistribLattice Ω]

/-- A pass on coupled binary cuts. The exchange sequence is allowed to
depend on the input but must simultaneously implement every cut. -/
structure Pass (n h : ℕ) (c : Finset ℕ) (Y Z : Bits Ω) (x : Ω → ℕ) : Prop where
  positive : 0 < h
  regular : ∀ k ∈ c, Regular n (Y k)
  sorts : ∀ k ∈ c, ∀ j ∈ range h, ChainSort (lane n h j) (Y k) (Z k)
  moves : ∀ ω, Moves n h (fun k i => Y k i ω) (fun k i => Z k i ω) (x ω)

variable {x : Ω → ℕ}

lemma Pass.drop (p : Pass n h c Y Z x) :
    (h : ℝ)⁻¹ * potential n c Y ≤
      2 * E (fun ω => (x ω : ℝ)) + (h : ℝ)⁻¹ * potential n c Z := by
  have hh : (0 : ℝ) < h := by exact_mod_cast p.positive
  have hx : 0 ≤ E (fun ω => (x ω : ℝ)) := by
    rw [← const (Ω := Ω) 0]
    exact mono fun ω => Nat.cast_nonneg _
  have hz : 0 ≤ potential n c Z := le_max_left _ _
  have hb : loss n c Z - c.card * (√(n : ℝ) / 2) ≤ potential n c Z := le_max_right _ _
  have h₁ := loss_charge p.regular x p.moves
  have h₂ : potential n c Y ≤ 2 * h * E (fun ω => (x ω : ℝ)) + potential n c Z :=
    max_le (by positivity) (by linarith only [h₁, hb])
  field_simp
  linarith only [h₂]

lemma Pass.propagate (p : Pass n h c Y Z x) (hn : 0 < n) (hs : 0 < s)
    (hm : ∀ k ∈ c, s ≤ mass n (Y k)) (hz : ∀ k ∈ c, Regular n (Z k)) :
    ∀ k ∈ c, s / √(1 + 6 * s * (h : ℝ)⁻¹) ≤ mass n (Z k) := by
  intro k hk
  have hy := p.regular k hk
  have H := lower_recurrence hy.isotone hy.bits hy.means hn p.positive (p.sorts k hk)
  rw [hy.flat p.positive, (hz k hk).flat p.positive, div_eq_mul_inv (6 * _)] at H
  have hh : (0 : ℝ) < h := by exact_mod_cast p.positive
  exact (monotone_step hs (by positivity) (hm k hk)).trans H

/-- A nonincreasing gap table ending at 1. The terminal second moment
and the distributional properties of each prefix are explicit inputs. -/
inductive Run (n : ℕ) (c : Finset ℕ) : ℝ → Bits Ω → ℕ → ℝ → Prop
  | last {w : ℝ} {Y Z : Bits Ω} {x : Ω → ℕ} (hw : w ≤ 1)
      (p : Pass n 1 c Y Z x) (done : Finished n c Z) :
      Run n c w Y 0 (E fun ω => (x ω : ℝ))
  | step {w : ℝ} {Y Z : Bits Ω} {h : ℕ} {x : Ω → ℕ} {q : ℕ} {X : ℝ}
      (hw : w ≤ (h : ℝ)⁻¹) (p : Pass n h c Y Z x)
      (next : Run n c (h : ℝ)⁻¹ Z q X) : Run n c w Y (q + 1) (E (fun ω => (x ω : ℝ)) + X)

omit [Nonempty Ω] in
lemma Run.valid (r : Run n c w Y q X) : ∀ k ∈ c, Regular n (Y k) := by
  cases r with
  | last _ p _ | step _ p _ => exact p.regular

lemma Run.trace (r : Run n c w Y q X) (hn : 0 < n) (hc : (n : ℝ) ≤ 2 * c.card)
    (hs : 0 < s) (hm : ∀ k ∈ c, s ≤ mass n (Y k)) :
    Trace n w s (potential n c Y) q X := by
  induction r generalizing s with
  | last hw p done =>
    apply Trace.last hw (le_max_left _ _) (fun h => reached hc h hm)
    have H := p.drop
    rw [end_zero hn done, Nat.cast_one, inv_one, one_mul, mul_zero, add_zero] at H
    exact H
  | @step w Y Z h x q X hw p next ih =>
    have hpos : (0 : ℝ) < h := by exact_mod_cast p.positive
    refine Trace.step hw (by positivity) (le_max_left _ _) ?_ (fun t => reached hc t hm)
      p.drop (ih (by positivity) (p.propagate hn hs hm next.valid))
    rw [← const (Ω := Ω) 0]
    exact mono fun ω => Nat.cast_nonneg _

/-- Central marginals in the interval [1/5, 4/5] give the finite exchange bound. -/
theorem exchange_bound (r : Run n c 0 Y q X) (hn : 64 ≤ n) (hq : 2 ≤ q)
    (hc : (n : ℝ) ≤ 2 * c.card)
    (initial : ∀ k ∈ c, ∀ i < n, 1 / 5 ≤ E (Y k i) ∧ E (Y k i) ≤ 4 / 5) :
    (n : ℝ) * q / 48 * (((n : ℝ) / 64) ^ (1 / (2 * (q : ℝ))) - 1) ^ 2 ≤ X := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply Trace.pass_bound (by exact_mod_cast hn) hq
    (r.trace (by omega) hc (by positivity : (0 : ℝ) < n / 8) ?_)
  intro k hk
  apply le_trans (b := ∑ _i ∈ range n, (1 : ℝ) / 8)
  · simp [div_eq_mul_inv]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl, hu⟩ := initial k hk i (mem_range.mp hi)
  unfold variance
  nlinarith

end
end Shellsort.Uncertainty
