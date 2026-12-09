import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- The edges `{a, b}`, `a < b ≤ n`, of the complete graph on the vertices `0, …, n` of the
`n`-simplex. They index the `n (n + 1) / 2` coordinates of the `n`-simplex equation: the paper's
matrix `MI_n` numbers them so that its row `v` lists the edges at `v`. -/
abbrev BardakovSimplex.Edge (n : ℕ) : Type := {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ n}

/-- The edge in slot `j` at the vertex `v`: the edge from `v` to the `j`-th of the other `n`
vertices in increasing order, which is `j` when `j < v` and `j + 1` otherwise. -/
def BardakovSimplex.slotEdge {n : ℕ} (v : Fin (n + 1)) (j : Fin n) : BardakovSimplex.Edge n :=
  if h : j.val < v.val then ⟨(j.val, v.val), h, by have := v.isLt; omega⟩
  else ⟨(v.val, j.val + 1), by omega, by have := j.isLt; omega⟩

/-- The operator `R_v`: it applies `T` to the coordinates on the `n` edges at the vertex `v`,
taken in slot order, and leaves the other coordinates unchanged. -/
def BardakovSimplex.opR {X : Type*} {n : ℕ} (T : (Fin n → X) → Fin n → X) (v : Fin (n + 1))
    (x : BardakovSimplex.Edge n → X) (e : BardakovSimplex.Edge n) : X :=
  if e.1.1 = v.val then T (fun j => x (BardakovSimplex.slotEdge v j)) ⟨e.1.2 - 1, by have := e.2; omega⟩
  else if e.1.2 = v.val then T (fun j => x (BardakovSimplex.slotEdge v j)) ⟨e.1.1, by have := e.2; omega⟩
  else x e

/-- The product `R_0 R_1 ⋯ R_(k-1)` of the first `k` vertex operators, as a composition of maps
of `X^N`. -/
def BardakovSimplex.lhs {X : Type*} {n : ℕ} (T : (Fin n → X) → Fin n → X) : ℕ → (BardakovSimplex.Edge n → X) → BardakovSimplex.Edge n → X
  | 0 => id
  | k + 1 => if h : k < n + 1 then BardakovSimplex.lhs T k ∘ BardakovSimplex.opR T ⟨k, h⟩ else BardakovSimplex.lhs T k

/-- The product `R_(k-1) ⋯ R_1 R_0` of the first `k` vertex operators in reverse order. -/
def BardakovSimplex.rhs {X : Type*} {n : ℕ} (T : (Fin n → X) → Fin n → X) : ℕ → (BardakovSimplex.Edge n → X) → BardakovSimplex.Edge n → X
  | 0 => id
  | k + 1 => if h : k < n + 1 then BardakovSimplex.opR T ⟨k, h⟩ ∘ BardakovSimplex.rhs T k else BardakovSimplex.rhs T k

/-- The `n`-simplex equation `R_0 R_1 ⋯ R_n = R_n ⋯ R_1 R_0` for the map `T : X^n → X^n`. -/
def BardakovSimplex.IsSolution {X : Type*} (n : ℕ) (T : (Fin n → X) → Fin n → X) : Prop :=
  BardakovSimplex.lhs T (n + 1) = BardakovSimplex.rhs T (n + 1)

/-- The simple map `T_s(x_1, …, x_n) = (x_{s(1)}, …, x_{s(n)})`. -/
def BardakovSimplex.simpleMap {X : Type*} {n : ℕ} (s : Fin n → Fin n) (y : Fin n → X) : Fin n → X :=
  fun j => y (s j)

/-- The classification of dimensions in Bardakov et al., arXiv v1, Question 4.15(2). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 < n →
    ((∃ s : Equiv.Perm (Fin n), (∀ i, s i ≠ i) ∧
      ∀ X : Type, BardakovSimplex.IsSolution n (BardakovSimplex.simpleMap (X := X) s)) ↔ Even n)
