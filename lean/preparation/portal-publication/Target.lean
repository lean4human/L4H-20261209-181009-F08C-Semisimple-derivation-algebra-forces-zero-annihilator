import Mathlib

open Matrix

/-- note.tex §1: "An evolution algebra over a field $k$ is a vector space with a bilinear product
and a basis $(e_i)$ such that $e_ie_j=0$ for $i\ne j$."  The (finite-dimensional) algebra is
modelled on the coordinate space `ι → k` with the bilinear product `mul`. -/
def IsEvolution {k ι : Type} [Field k] (mul : (ι → k) →ₗ[k] (ι → k) →ₗ[k] (ι → k)) : Prop :=
  ∃ e : Module.Basis ι k (ι → k), ∀ i j, i ≠ j → mul (e i) (e j) = 0

/-- note.tex §1: `Ann(A) = {x : xA = 0}`; this predicate says `Ann(A) = 0`. -/
def AnnZero {k ι : Type} [Field k] (mul : (ι → k) →ₗ[k] (ι → k) →ₗ[k] (ι → k)) : Prop :=
  ∀ x, (∀ y, mul x y = 0) → x = 0

/-- `Der(A)`: the Lie algebra of derivations `D(xy) = D(x)y + xD(y)` of `A = (ι → k, mul)`,
as a Lie subalgebra of the matrix Lie algebra `𝔤𝔩(ι → k)` (commutator bracket). -/
def evoDer {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (mul : (ι → k) →ₗ[k] (ι → k) →ₗ[k] (ι → k)) :
    @LieSubalgebra k (Matrix ι ι k) _ LieRing.ofAssociativeRing _ :=
  letI : LieRing (Matrix ι ι k) := LieRing.ofAssociativeRing
  { carrier := {D | ∀ x y, D *ᵥ (mul x y) = mul (D *ᵥ x) y + mul x (D *ᵥ y)}
    add_mem' := by
      intro D E hD hE x y
      simp only [Set.mem_ofPred_eq] at *
      simp only [Matrix.add_mulVec, hD, hE, map_add, LinearMap.add_apply]
      abel
    zero_mem' := by intro x y; simp
    smul_mem' := by
      intro c D hD x y
      simp only [Set.mem_ofPred_eq] at *
      simp [Matrix.smul_mulVec, hD, smul_add]
    lie_mem' := by
      intro D E hD hE x y
      simp only [Set.mem_ofPred_eq] at *
      simp only [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        hD, hE, Matrix.mulVec_add, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
      abel }

/-- Lemma `lem:ann`: over an algebraically closed field of characteristic zero, if `Der(A)` is
semisimple (trivial solvable radical) then `Ann(A) = 0`. -/
def wishpool_target_prop : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ)
    (mul : (Fin d → k) →ₗ[k] (Fin d → k) →ₗ[k] (Fin d → k)),
    IsEvolution mul →
    LieAlgebra.HasTrivialRadical k (evoDer mul) →
    AnnZero mul
