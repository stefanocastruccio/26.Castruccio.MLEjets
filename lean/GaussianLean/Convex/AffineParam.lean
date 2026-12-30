import Mathlib

/-!
# Affine parametrization of a compact convex set by its affine hull

A compact convex set `H ∋ η₀` of a finite-dimensional space has nonempty interior **in its affine hull** (of dimension
`r`, possibly `0`). It is reparametrized by an injective affine map `φ(p) = L p + η₀`, `L : ℝ^r →L[ℝ] N` a linear
isomorphism onto the direction of the affine hull; `H' = φ⁻¹(H) ⊆ ℝ^r` is convex, compact, with nonempty interior and
`φ(H') = H` (for `r = 0`, `ℝ^0` is a point).

* `AffParam H η₀ L`: the properties of such an `L` (injective, `H'` convex compact with nonempty interior, onto `H`).
* `exists_affParam`: every compact convex `H ∋ η₀` in a finite-dimensional space has one (`r = dim` of the direction
  of `affineSpan ℝ H`; the intrinsic interior is automatically nonempty).
* `stdBasis`: the standard basis of `(Fin q → ℝ) × ℝ^r`.

Split from the MLE-jets file `MLEJets.AffineParam` (December 2026), where it reparametrizes the nuisance set for the
Morrey route.
-/

namespace GaussianLean

open Set

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **An affine parametrization of `H` by `ℝ^r`**: `φ(p) = L p + η₀` with `L` injective, the parameter set
`H' = {p | L p + η₀ ∈ H}` convex, compact, with nonempty interior, and every `η ∈ H` of the form `φ(p)`. -/
structure AffParam (H : Set N) (η₀ : N) {r : ℕ} (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) : Prop where
  inj : Function.Injective L
  convex : Convex ℝ {p | L p + η₀ ∈ H}
  compact : IsCompact {p | L p + η₀ ∈ H}
  interior_nonempty : (interior {p | L p + η₀ ∈ H}).Nonempty
  onto : ∀ η ∈ H, ∃ p, L p + η₀ = η

/-- **Existence of the affine parametrization** (the affine hull of `H`): `r = dim (affineSpan ℝ H).direction`,
`L` a linear isomorphism `ℝ^r ≃ direction` followed by the inclusion. -/
theorem exists_affParam [FiniteDimensional ℝ N] {H : Set N} {η₀ : N} (hc : Convex ℝ H) (hk : IsCompact H)
    (h0 : η₀ ∈ H) : ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N), AffParam H η₀ L := by
  set D := (affineSpan ℝ H).direction
  set r := Module.finrank ℝ D
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = Module.finrank ℝ D := by simp [r]
  let e : EuclideanSpace ℝ (Fin r) ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq hdim
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] N := D.subtypeL.comp (e : EuclideanSpace ℝ (Fin r) →L[ℝ] D)
  have hL : ∀ p, L p = (e p : N) := fun _ => rfl
  have hinj : Function.Injective L := fun p p' h => e.injective (Subtype.ext (by simpa [hL] using h))
  have h0A : η₀ ∈ affineSpan ℝ H := subset_affineSpan ℝ H h0
  have hmemA : ∀ p, L p + η₀ ∈ affineSpan ℝ H := fun p => by
    rw [hL, ← vadd_eq_add]; exact AffineSubspace.vadd_mem_of_mem_direction (e p).2 h0A
  have honto : ∀ η ∈ H, ∃ p, L p + η₀ = η := by
    intro η hη
    have hd : η -ᵥ η₀ ∈ D := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ H hη) h0A
    refine ⟨e.symm ⟨η -ᵥ η₀, hd⟩, ?_⟩
    rw [hL, ContinuousLinearEquiv.apply_symm_apply]; simp
  refine ⟨r, L, hinj, ?_, ?_, ?_, honto⟩
  · intro p hp p' hp' a b ha hb hab
    have := hc hp hp' ha hb hab
    simp only [mem_ofPred_eq, map_add, map_smul] at this ⊢
    convert this using 1
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  · -- `L` is a closed embedding; `H'` is the preimage of the compact `H - η₀`
    have hce : Topology.IsClosedEmbedding L :=
      LinearMap.isClosedEmbedding_of_injective (f := (L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] N))
        (LinearMap.ker_eq_bot.2 hinj)
    have hK : IsCompact ((fun η => η - η₀) '' H) := hk.image (continuous_sub_right η₀)
    have e1 : {p | L p + η₀ ∈ H} = L ⁻¹' ((fun η => η - η₀) '' H) := by
      ext p; simp only [mem_ofPred_eq, mem_preimage, mem_image]
      constructor
      · intro hp; exact ⟨_, hp, by abel⟩
      · rintro ⟨η, hη, he⟩; rw [← he]; simpa using hη
    rw [e1]; exact hce.isCompact_preimage hK
  · obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hc ⟨η₀, h0⟩
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hx
    let g : EuclideanSpace ℝ (Fin r) → affineSpan ℝ H := fun p => ⟨L p + η₀, hmemA p⟩
    have hg : Continuous g := ((L.continuous.add continuous_const).subtype_mk _)
    obtain ⟨p₁, hp₁⟩ := honto (y : N) (intrinsicInterior_subset hx)
    refine ⟨p₁, ?_⟩
    have hgp : g p₁ = y := Subtype.ext hp₁
    have hopen : IsOpen (g ⁻¹' interior (((↑) : affineSpan ℝ H → N) ⁻¹' H)) := isOpen_interior.preimage hg
    refine interior_maximal (fun p hp => ?_) hopen (by simpa [hgp] using hy)
    exact interior_subset (s := ((↑) : affineSpan ℝ H → N) ⁻¹' H) hp

/-- The **standard basis** of `(Fin q → ℝ) × ℝ^r`, indexed by `Fin q ⊕ Fin r`: `(eₐ, 0)` and `(0, eₖ)`. -/
noncomputable def stdBasis (q r : ℕ) : Module.Basis (Fin q ⊕ Fin r) ℝ ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) :=
  (Pi.basisFun ℝ (Fin q)).prod (EuclideanSpace.basisFun (Fin r) ℝ).toBasis

@[simp] lemma stdBasis_inl (q r : ℕ) (a : Fin q) :
    stdBasis q r (Sum.inl a) = (Pi.single a 1, 0) := by
  simp [stdBasis, Module.Basis.prod_apply]

@[simp] lemma stdBasis_inr (q r : ℕ) (k : Fin r) :
    stdBasis q r (Sum.inr k) = (0, EuclideanSpace.single k 1) := by
  simp [stdBasis, Module.Basis.prod_apply]

end GaussianLean
