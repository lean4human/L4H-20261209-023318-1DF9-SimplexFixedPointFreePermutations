-- trureturing-ref: 63185f022feaf2e0fd83ec4ad53ca657f4ea77f2
import Target
import D5.S3.StatisticalMechanics.VertexModels.SimplexFixedPointFreePermutations

open D5.S3.StatisticalMechanics.VertexModels.SimplexFixedPointFreePermutations

private theorem sameLhs {X : Type*} {n : ℕ} (T : (Fin n → X) → Fin n → X) (k : ℕ) :
    BardakovSimplex.lhs T k = lhs T k := by
  have hOp (v : Fin (n + 1)) : BardakovSimplex.opR T v = opR T v := rfl
  induction k with
  | zero => rfl
  | succ k ih => simp only [BardakovSimplex.lhs, lhs, ih, hOp]

private theorem sameRhs {X : Type*} {n : ℕ} (T : (Fin n → X) → Fin n → X) (k : ℕ) :
    BardakovSimplex.rhs T k = rhs T k := by
  have hOp (v : Fin (n + 1)) : BardakovSimplex.opR T v = opR T v := rfl
  induction k with
  | zero => rfl
  | succ k ih => simp only [BardakovSimplex.rhs, rhs, ih, hOp]

theorem wishpool_solution : wishpool_target_prop := by
  have hMap (n : ℕ) (X : Type) (s : Fin n → Fin n) :
      BardakovSimplex.simpleMap (X := X) s = simpleMap s := rfl
  simpa only [wishpool_target_prop, claim, BardakovSimplex.IsSolution, IsSolution,
    sameLhs, sameRhs, hMap] using result
