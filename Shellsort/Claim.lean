import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two independent failures of the same-sign displacement argument. -/
namespace Shellsort.Claim

/-- Insertion of one key by adjacent exchanges on its chain.
The fuel argument bounds the number of predecessor positions. -/
def insertAt (h : ℕ) : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0, _, a => (a, 0)
  | fuel+1, i, a =>
    let u := a[i-h]?.getD 0
    let v := a[i]?.getD 0
    if h ≤ i ∧ v < u then
      let r := insertAt h fuel (i-h) ((a.set (i-h) v).set i u)
      (r.1, r.2 + 1)
    else (a, 0)

def pass (h : ℕ) (a : List ℕ) : List ℕ × ℕ :=
  (List.range a.length).foldl (fun (b,c) i =>
    let r := insertAt h i i b
    (r.1, c + r.2)) (a, 0)

def cycle20 : List ℕ := (((List.range 20).set 0 8).set 5 0).set 8 5
def trans20 : List ℕ := ((List.range 20).set 0 10).set 10 0

set_option maxRecDepth 20000 in
theorem exchange_trace :
    pass 8 cycle20 = (((List.range 20).set 0 5).set 5 0, 1) ∧
    pass 5 (pass 8 cycle20).1 = (List.range 20, 1) ∧
    pass 1 (List.range 20) = (List.range 20, 0) := by decide +kernel

def displacements (a : List ℕ) : List ℕ :=
  ((List.range a.length).map fun i => let v := a[i]?.getD 0; i-v+(v-i)).filter (· != 0)

theorem distances :
    displacements cycle20 = [8, 5, 3] ∧ displacements trans20 = [10, 10] := by
  decide +kernel

/-- The numbers a,b,c count steps of lengths 2k−2,k,1. -/
def Minimum (k d m : ℕ) : Prop :=
  (∃ a b c : ℕ, (2*k-2)*a + k*b + c = d ∧ a+b+c = m) ∧
  ∀ a b c : ℕ, (2*k-2)*a + k*b + c = d → m ≤ a+b+c

theorem cycle_lengths (k : ℕ) (hk : 5 ≤ k) :
    Minimum k (2*k-2) 1 ∧ Minimum k k 1 ∧ Minimum k (k-2) (k-2) := by
  have one : ∀ d : ℕ, 0 < d → ∀ a b c : ℕ, (2*k-2)*a+k*b+c=d → 1 ≤ a+b+c := by
    intro d hd a b c he
    by_contra! h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha,hb] at he
    omega
  refine ⟨⟨⟨1,0,0,by simp⟩, one _ (by omega)⟩, ⟨⟨0,1,0,by simp⟩, one _ (by omega)⟩,
    ⟨⟨0,0,k-2,by simp⟩, ?_⟩⟩
  intro a b c he
  have ha : a = 0 := by
    by_contra! h
    have := Nat.le_mul_of_pos_right (2*k-2) (Nat.pos_of_ne_zero h)
    omega
  have hb : b = 0 := by
    by_contra! h
    have := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero h)
    omega
  simp [ha,hb] at he
  omega

theorem unique_shortest (k : ℕ) (hk : 5 ≤ k) :
    Minimum k (2*k) 2 ∧
    (∀ a b c : ℕ, (2*k-2)*a+k*b+c=2*k → a+b+c ≤ 2 → a=0 ∧ b=2 ∧ c=0) ∧
    2*k > 2*k-2 := by
  have hu : ∀ a b c : ℕ, (2*k-2)*a+k*b+c=2*k → a+b+c ≤ 2 → a=0 ∧ b=2 ∧ c=0 := by
    intro a b c he hl
    have h : (a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 0 ∨ b = 1 ∨ b = 2) := by omega
    rcases h with ⟨rfl|rfl|rfl,rfl|rfl|rfl⟩ <;> simp only [Nat.mul_zero,
      Nat.mul_succ] at he <;> omega
  refine ⟨⟨⟨0,2,0,by simp [Nat.mul_comm]⟩, ?_⟩,hu,by omega⟩
  intro a b c he
  by_contra! h
  have := hu a b c he (by omega)
  omega

theorem claim_i_fails :
    Minimum 5 8 1 ∧ Minimum 5 5 1 ∧ Minimum 5 3 3 ∧
    2 * ((pass 8 cycle20).2 + (pass 5 (pass 8 cycle20).1).2 +
      (pass 1 (List.range 20)).2) < 1 + 1 + 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := cycle_lengths 5 (by decide)
  exact ⟨h₁,h₂,h₃,by rw [exchange_trace.2.1,exchange_trace.1,exchange_trace.2.2]; decide⟩

end Shellsort.Claim
