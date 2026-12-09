import Mathlib

/-- The one-based labels of the symmetric group in the paper. -/
abbrev WachsProblemOne.Label (n : ℕ) := {i : ℕ // i ∈ Set.Icc 1 n}

def WachsProblemOne.labelEquiv (n : ℕ) : Fin n ≃ WachsProblemOne.Label n where
  toFun i := ⟨i.val + 1, by
    have hi := i.isLt
    change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
    omega⟩
  invFun i := ⟨i.val - 1, by
    have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
    change i.val - 1 < n
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Subtype.ext (by
    have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
    change i.val - 1 + 1 = i.val
    omega)

instance WachsProblemOne.labelFintype (n : ℕ) : Fintype (WachsProblemOne.Label n) :=
  Fintype.ofEquiv (Fin n) (WachsProblemOne.labelEquiv n)

/-- The involution pairing consecutive values and fixing the last value in odd degree. -/
def WachsProblemOne.star {n : ℕ} (i : WachsProblemOne.Label n) : WachsProblemOne.Label n :=
  ⟨if i.val % 2 = 0 then i.val - 1
    else if i.val + 1 ≤ n then i.val + 1
    else n, by
    have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
    change 1 ≤ _ ∧ _ ≤ n
    split_ifs <;> omega⟩

def WachsProblemOne.IsWachs {n : ℕ} (w : Equiv.Perm (WachsProblemOne.Label n)) : Prop :=
  ∀ i : WachsProblemOne.Label n, i.val < n →
    |((w.symm i).val : ℤ) - (w.symm (WachsProblemOne.star i)).val| ≤ 1

def WachsProblemOne.Wachs (n : ℕ) :=
  {w : Equiv.Perm (WachsProblemOne.Label n) // WachsProblemOne.IsWachs w}

/-- Coxeter length in type A counts inversions of positions. -/
def WachsProblemOne.inversions {α : Type*} [Fintype α] [LinearOrder α]
    (w : Equiv.Perm α) : Finset (α × α) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1

def WachsProblemOne.length {α : Type*} [Fintype α] [LinearOrder α]
    (w : Equiv.Perm α) : ℕ :=
  (WachsProblemOne.inversions w).card

def WachsProblemOne.leftWeakLE {α : Type*} [Fintype α] [LinearOrder α]
    (u v : Equiv.Perm α) : Prop :=
  WachsProblemOne.length (v * u⁻¹) + WachsProblemOne.length u = WachsProblemOne.length v

instance WachsProblemOne.wachsLE {n : ℕ} : LE (WachsProblemOne.Wachs n) :=
  ⟨fun u v => WachsProblemOne.leftWeakLE u.val v.val⟩

/-- Problem 1 of arXiv:2212.04932v1. The bounds are taken inside the Wachs set. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (u v : WachsProblemOne.Wachs (2 * m + 1)),
    (∃ j, IsLUB ({u, v} : Set (WachsProblemOne.Wachs (2 * m + 1))) j) ∧
    (∃ k, IsGLB ({u, v} : Set (WachsProblemOne.Wachs (2 * m + 1))) k)
