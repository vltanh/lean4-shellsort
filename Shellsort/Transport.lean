module

public import Shellsort.Cuts

/-! Binary comparison of two runs with an offset of zero or one slot. -/

@[expose] public section

namespace Shellsort.Uncertainty

open Finset

noncomputable section

variable {Ω : Type} {n h : ℕ} {Y Z : ℕ → Ω → ℝ}

structure Word (n : ℕ) (Y : ℕ → Ω → ℝ) : Prop where
  bits : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1
  pad : ∀ i, n ≤ i → ∀ ω, Y i ω = 0

lemma Word.bounds (w : Word n Y) (i : ℕ) (ω : Ω) : 0 ≤ Y i ω ∧ Y i ω ≤ 1 := by
  rcases w.bits i ω with e|e <;> simp [e]

lemma sorted_rank {i j : ℕ} (hh : 0 < h) (hi : i < n) (ω : Ω)
    (s : ChainSort (lane n h j) Y Z) :
    (Z (i * h + j) ω = 1 → (i : ℝ) + 1 ≤ count Y (lane n h j) ω) ∧
    (Z (i * h + j) ω = 0 → count Y (lane n h j) ω ≤ (i : ℝ)) := by
  have mem : ∀ k, k < n → k * h + j ∈ lane n h j := fun k hk =>
    mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
  have hi' := mem i hi
  rw [s.same, count, sum_lane (fun k => Z k ω) hh]
  constructor
  · intro he
    have hl : ∀ k ∈ range n, (if k < i + 1 then (1 : ℝ) else 0) ≤ Z (k * h + j) ω := by
      intro k hk
      have hm := mem k (mem_range.mp hk)
      split
      · rename_i hki
        rw [← he]
        exact s.ordered ω _ hm _ hi' (Nat.add_le_add_right (Nat.mul_le_mul_right h (by omega)) _)
      · rcases s.bits _ hm ω with a|a <;> simp [a]
    have eq : ((range n).filter (· < i + 1)) = range (i + 1) := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    have := sum_le_sum hl
    rw [← sum_filter, eq] at this
    simpa using this
  · intro he
    have hl : ∀ k ∈ range n, Z (k * h + j) ω ≤ (if k < i then (1 : ℝ) else 0) := by
      intro k hk
      have hm := mem k (mem_range.mp hk)
      split
      · rcases s.bits _ hm ω with a|a <;> simp [a]
      · rename_i hki
        rw [← he]
        exact s.ordered ω _ hi' _ hm (Nat.add_le_add_right (Nat.mul_le_mul_right h (by omega)) _)
    have eq : ((range n).filter (· < i)) = range i := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    have := sum_le_sum hl
    rw [← sum_filter, eq] at this
    simpa using this

lemma transport (hh : 0 < h) (s : ∀ j ∈ range h, ChainSort (lane n h j) Y Z)
    (wy : Word n Y) (wz : Word n Z) {d : ℕ} (hd : d ≤ 1) {x y : Ω}
    (le : ∀ i, Y (i + d) x ≤ Y i y) : ∀ i, Z (i + d) x ≤ Z i y := by
  intro i
  by_contra! hlt
  have hi : i + d < n := by
    by_contra! h
    rw [wz.pad _ h] at hlt
    exact hlt.not_ge (wz.bounds i y).1
  have h₁ : Z (i + d) x = 1 := (wz.bits _ _).resolve_left (by
    have := (wz.bounds i y).1; linarith)
  have h₀ : Z i y = 0 := (wz.bits _ _).resolve_right (by
    have := (wz.bounds (i + d) x).2; linarith)
  let k := i / h
  let j := i % h
  have hj : j < h := Nat.mod_lt _ hh
  have he : k * h + j = i := by unfold j k; rw [Nat.mul_comm, Nat.div_add_mod]
  have hk : k < n := (Nat.div_le_self _ _).trans_lt (by omega)
  have H₀ := (sorted_rank hh hk y (s j (mem_range.mpr hj))).2 (he.symm ▸ h₀)
  rw [count, sum_lane (fun l => Y l y) hh] at H₀
  by_cases hjd : j + d < h
  · have H₁ := (sorted_rank hh hk x (s (j + d) (mem_range.mpr hjd))).1 (by
      rw [← Nat.add_assoc, he]; exact h₁)
    rw [count, sum_lane (fun l => Y l x) hh] at H₁
    have hl := sum_le_sum (s := range n) fun u _ => le (u * h + j)
    simp only [Nat.add_assoc] at hl
    linarith only [H₀, H₁, hl]
  · have e : k * h + j + d = (k + 1) * h + 0 := by rw [Nat.succ_mul]; omega
    have hk' : k + 1 < n := by
      have : k + 1 ≤ (k + 1) * _ := Nat.le_mul_of_pos_right _ hh
      omega
    have H₁ := (sorted_rank hh hk' x (s 0 (mem_range.mpr hh))).1 (by
      rw [← e, he]; exact h₁)
    rw [count, sum_lane (fun l => Y l x) hh, Nat.cast_succ] at H₁
    have hl : (∑ u ∈ range n, Y ((u + 1) * h + 0) x) ≤ ∑ u ∈ range n, Y (u * h + j) y := by
      apply sum_le_sum
      intro u _
      rw [Nat.succ_mul, show u * h + h + 0 = u * h + j + d by omega]
      exact le _
    have e' := sum_range_succ' (fun u => Y (u * h + 0) x) n
    rw [sum_range_succ] at e'
    linarith only [H₀, H₁, hl, e', (wy.bounds (n * h + 0) x).1, (wy.bounds (0 * h + 0) x).2]

variable [Fintype Ω]

/-- Keep a single input rotation as a witness through the whole table. -/
structure Shifted (n : ℕ) (Y : ℕ → Ω → ℝ) (ρ : Equiv.Perm Ω) [DistribLattice Ω]
    : Prop extends Word n Y where
  iso : ∀ i, Monotone (Y i)
  shift : ∀ i ω, Y (i + 1) (ρ ω) ≤ Y i ω

variable [DistribLattice Ω] {ρ : Equiv.Perm Ω}

lemma Shifted.regular (a : Shifted n Y ρ) : Regular n Y := by
  refine ⟨a.bits, a.iso, antitone_nat_of_succ_le ?_, a.pad⟩
  intro i
  have H := mono (f := fun ω => Y (i + 1) (ρ ω)) (g := Y i) (a.shift i)
  unfold E at *
  rw [Equiv.sum_comp ρ (Y (i + 1))] at H
  exact H

omit [Fintype Ω] in
lemma Shifted.after (a : Shifted n Y ρ) (hh : 0 < h) (wz : Word n Z)
    (s : ∀ j ∈ range h, ChainSort (lane n h j) Y Z) : Shifted n Z ρ := by
  refine ⟨wz, ?_, ?_⟩
  · intro i x y hxy
    exact transport hh s a.toWord wz (Nat.zero_le 1) (fun j => a.iso j hxy) i
  · intro i ω
    exact transport hh s a.toWord wz le_rfl (fun j => a.shift j ω) i

end
end Shellsort.Uncertainty
