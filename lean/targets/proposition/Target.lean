import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

abbrev Pt66 := ℝ × ℝ

def turn66 (a b c : Pt66) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def general66 {n : ℕ} (p : Fin n → Pt66) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → turn66 (p i) (p j) (p k) ≠ 0

def next66 {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def simple66 {n : ℕ} (q : Fin n → Pt66) : Prop :=
  ∀ i j, i ≠ j → Disjoint (openSegment ℝ (q i) (q (next66 i)))
    (openSegment ℝ (q j) (q (next66 j)))

noncomputable def twiceArea66 {n : ℕ} (q : Fin n → Pt66) : ℝ :=
  ∑ i, turn66 (0,0) (q i) (q (next66 i))

noncomputable def reflex66 {n : ℕ} (q : Fin n → Pt66) : ℕ := by
  classical
  exact (Finset.univ.filter fun i =>
    turn66 (q i) (q (next66 i)) (q (next66 (next66 i))) * twiceArea66 q < 0).card

def upper66 (n k : ℕ) : Prop :=
  ∀ p : Fin n → Pt66, general66 p → ∃ σ : Equiv.Perm (Fin n),
    simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) ≤ k

def lower66 (n k : ℕ) : Prop :=
  ∃ p : Fin n → Pt66, general66 p ∧ ∃ σ : Equiv.Perm (Fin n),
    simple66 (p ∘ σ) ∧ ∀ τ : Equiv.Perm (Fin n),
      simple66 (p ∘ τ) → k ≤ reflex66 (p ∘ τ)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → upper66 n (n / 4) ∧ lower66 n (n / 4)