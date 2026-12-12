-- trureturing-ref: 940169d0e189a9874fb5205ef4506118131a970f
import Target
import Mathlib.Algebra.Lie.Matrix
import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

private theorem EvolutionBridge.comm {k : Type} [Field k] {d : ℕ}
    {mul : (Fin d → k) →ₗ[k] (Fin d → k) →ₗ[k] (Fin d → k)}
    (b : Module.Basis (Fin d) k (Fin d → k))
    (hb : ∀ i j, i ≠ j → mul (b i) (b j) = 0) :
    ∀ x y, mul x y = mul y x := by
  have hs : mul = mul.flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change mul (b i) (b j) = mul (b j) (b i)
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [hb i j h, hb j i h.symm]
  exact fun x y => congrArg (fun f : (Fin d → k) →ₗ[k] (Fin d → k) →ₗ[k] (Fin d → k) => f x y) hs

private theorem EvolutionBridge.semisimple {k : Type} [Field k] [CharZero k] {d : ℕ}
    (mul : (Fin d → k) →ₗ[k] (Fin d → k) →ₗ[k] (Fin d → k))
    (h : LieAlgebra.HasTrivialRadical k (evoDer mul)) :
    LieAlgebra.IsSemisimple k (derivations mul) := by
  let : LieRing (Matrix (Fin d) (Fin d) k) := LieRing.ofAssociativeRing
  let : LieRing (Module.End k (Fin d → k)) := LieRing.ofAssociativeRing
  let e := (lieEquivMatrix' (R := k) (n := Fin d)).symm
  have hmap : (evoDer mul).map e.toLieHom = derivations mul := by
    ext D
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact hM
    · intro hD
      refine ⟨e.symm D, ?_, e.apply_symm_apply D⟩
      change ∀ x y, e (e.symm D) (mul x y) =
        mul (e (e.symm D) x) y + mul x (e (e.symm D) y)
      rw [e.apply_symm_apply]
      exact hD
  let f : evoDer mul ≃ₗ⁅k⁆ derivations mul :=
    hmap ▸ (evoDer mul).equivMapOfInjective e.toLieHom e.injective
  let : LieAlgebra.HasTrivialRadical k (evoDer mul) := h
  let : LieAlgebra.IsKilling k (derivations mul) := LieAlgebra.isKilling_of_equiv f
  infer_instance

theorem wishpool_solution : wishpool_target_prop := by
  intro k _ _ _ d mul he hr
  classical
  obtain ⟨b, hb⟩ := he
  let : LieAlgebra.IsSemisimple k (derivations mul) := EvolutionBridge.semisimple mul hr
  have hc := EvolutionBridge.comm b hb
  intro x hx
  apply b.repr.injective
  ext i
  have hterm (j : Fin d) :
      b.repr x j • mul (b j) (b i) =
        if j = i then b.repr x j • mul (b j) (b i) else 0 := by
    split_ifs with hij
    · rfl
    · rw [hb j i hij, smul_zero]
  have hcoeff := hx (b i)
  rw [← b.sum_repr x, map_sum, LinearMap.sum_apply] at hcoeff
  simp only [LinearMap.map_smul₂] at hcoeff
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq'] at hcoeff
  simp only [Finset.mem_univ, ite_true] at hcoeff
  have hnonzero := Annihilator.semisimple_natural_squares_ne_zero mul hc b hb i
  simpa using (smul_eq_zero.mp hcoeff).resolve_right hnonzero
