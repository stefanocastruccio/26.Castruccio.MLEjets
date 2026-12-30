import MLEJets.Bridge.NuisStage_58a
import MLEJets.Bridge.GridSliceModel
import MLEJets.Bridge.PcSymbHi_56n

/-!
# `lem:pc-nuis`: the stage hypotheses `NuisStage_58a` in both smoothness settings (58g)

`stage_of_pull_58g`: the pull-back of a jointly `C²` log-density along `u ↦ x₀ + Φu`, `Φe_a = δ_av_a`.
`stage_known_58g`: Assumption H, smoothness known (Assumptions A–B at every `η ∈ H`, common constants).
`stage_unknown_58g`: Assumption H, smoothness unknown (centred coordinates, Assumptions E–F at every `η ∈ H`, common constants).
The constant does not depend on `h`, `δ = Δ_h`, `η`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {p q r d : ℕ}

section slices
variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : W × V → ℝ} {S : Set W} {H' : Set V}

lemma slice_a_58g (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W} (hx : x ∈ S) {e : V} (he : e ∈ H') (v : W) :
    fderiv ℝ φ (x, e) (v, 0) = dirD_56a (fun y => φ (y, e)) x v := by
  have h2 : HasFDerivAt (fun y => φ (y, e)) _ x :=
    ((hφ.contDiffAt ((hS.prod hH).mem_nhds ⟨hx, he⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const e x))
  rw [dirD_eq_56a h2.differentiableAt, h2.fderiv]; simp

lemma slice_e_58g (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W} (hx : x ∈ S) {e : V} (he : e ∈ H') (w : V) :
    fderiv ℝ φ (x, e) (0, w) = fderiv ℝ (fun e' => φ (x, e')) e w := by
  have h2 : HasFDerivAt (fun e' => φ (x, e')) _ e :=
    ((hφ.contDiffAt ((hS.prod hH).mem_nhds ⟨hx, he⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp e
      ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))
  rw [h2.fderiv]; simp

lemma slice_ea_58g (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W} (hx : x ∈ S) {e : V} (he : e ∈ H') (v : W) (w : V) :
    fderiv ℝ (fderiv ℝ φ) (x, e) (0, w) (v, 0) = fderiv ℝ (fun e' => dirD_56a (fun y => φ (y, e')) x v) e w := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) (x, e) :=
    ((hφ.contDiffAt ((hS.prod hH).mem_nhds ⟨hx, he⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : (fun e' => dirD_56a (fun y => φ (y, e')) x v) =ᶠ[𝓝 e] fun e' => fderiv ℝ φ (x, e') (v, 0) :=
    eventually_of_mem (hH.mem_nhds he) fun e' he' => (slice_a_58g hS hH hφ hx he' v).symm
  have h3 := hdd.hasFDerivAt.comp e ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))
  have h4 := h3.clm_apply (hasFDerivAt_const ((v, 0) : W × V) e)
  rw [h1.fderiv_eq]
  erw [h4.fderiv]
  simp

lemma slice_ab_58g (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W} (hx : x ∈ S) {e : V} (he : e ∈ H') (v v' : W) :
    fderiv ℝ (fderiv ℝ φ) (x, e) (v', 0) (v, 0) = dirD2_56a (fun y => φ (y, e)) x v' v := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) (x, e) :=
    ((hφ.contDiffAt ((hS.prod hH).mem_nhds ⟨hx, he⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : (fun y => dirD_56a (fun y => φ (y, e)) y v) =ᶠ[𝓝 x] fun y => fderiv ℝ φ (y, e) (v, 0) :=
    eventually_of_mem (hS.mem_nhds hx) fun y hy => (slice_a_58g hS hH hφ hy he v).symm
  have h3 := hdd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const e x))
  have h4 := h3.clm_apply (hasFDerivAt_const ((v, 0) : W × V) x)
  have h5 : HasFDerivAt (fun y => dirD_56a (fun y => φ (y, e)) y v) _ x := h4.congr_of_eventuallyEq h1
  show _ = dirD_56a (fun y => dirD_56a (fun y => φ (y, e)) y v) x v'
  rw [dirD_eq_56a h5.differentiableAt, h5.fderiv]
  simp

lemma slice_ee_58g (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W} (hx : x ∈ S) {e : V} (he : e ∈ H') (w w' : V) :
    fderiv ℝ (fderiv ℝ φ) (x, e) (0, w) (0, w') = fderiv ℝ (fderiv ℝ (fun e' => φ (x, e'))) e w w' := by
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) (x, e) :=
    ((hφ.contDiffAt ((hS.prod hH).mem_nhds ⟨hx, he⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : DifferentiableAt ℝ (fderiv ℝ (fun e' => φ (x, e'))) e :=
    have hc : ContDiffAt ℝ 2 (fun e' => φ (x, e')) e :=
      ContDiffAt.comp (g := φ) (f := fun e' : V => (x, e')) e (hφ.contDiffAt ((hS.prod hH).mem_nhds ⟨hx, he⟩))
        (contDiffAt_const.prodMk contDiffAt_id)
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : (fun e' => fderiv ℝ φ (x, e') (0, w')) =ᶠ[𝓝 e] fun e' => fderiv ℝ (fun e' => φ (x, e')) e' w' :=
    eventually_of_mem (hH.mem_nhds he) fun e' he' => slice_e_58g hS hH hφ hx he' w'
  have h3 := hdd.hasFDerivAt.comp e ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))
  have h4 := h3.clm_apply (hasFDerivAt_const ((0, w') : W × V) e)
  have h5 := hs.hasFDerivAt.clm_apply (hasFDerivAt_const w' e)
  have h6 := h4.fderiv.symm.trans (h1.fderiv_eq.trans h5.fderiv)
  have h7 := congrArg (fun D : V →L[ℝ] ℝ => D w) h6
  simpa using h7

end slices

section pull
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `(u,η) ↦ (Φu,η)`. -/
def PhiE_58g (r : ℕ) (Φ : (Fin q → ℝ) →L[ℝ] W) : ((Fin q → ℝ) × P3Vec r) →L[ℝ] W × P3Vec r :=
  Φ.prodMap (ContinuousLinearMap.id ℝ (P3Vec r))

@[simp] lemma PhiE_apply_58g (Φ : (Fin q → ℝ) →L[ℝ] W) (z : (Fin q → ℝ) × P3Vec r) : PhiE_58g r Φ z = (Φ z.1, z.2) := rfl

variable {φ : W × P3Vec r → ℝ} {O : Set W} {H' : Set (P3Vec r)}

lemma pull_c2_58g (hφ : ContDiffOn ℝ 2 φ (O ×ˢ H')) (x₀ : W) (Φ : (Fin q → ℝ) →L[ℝ] W) :
    ContDiffOn ℝ 2 (fun z : (Fin q → ℝ) × P3Vec r => φ (x₀ + Φ z.1, z.2)) (((fun u => x₀ + Φ u) ⁻¹' O) ×ˢ H') := by
  refine hφ.comp (f := fun z : (Fin q → ℝ) × P3Vec r => (x₀ + Φ z.1, z.2)) (ContDiff.contDiffOn ?_) fun z hz => ⟨hz.1, hz.2⟩
  exact (contDiff_const.add (Φ.contDiff.comp contDiff_fst)).prodMk contDiff_snd

lemma pull_has_58g (x₀ : W) (Φ : (Fin q → ℝ) →L[ℝ] W) (z : (Fin q → ℝ) × P3Vec r) :
    HasFDerivAt (fun z : (Fin q → ℝ) × P3Vec r => (x₀ + Φ z.1, z.2)) (PhiE_58g r Φ) z := by
  have h1 : HasFDerivAt (fun z => ((x₀, 0) : W × P3Vec r) + PhiE_58g r Φ z) (PhiE_58g r Φ) z := (PhiE_58g r Φ).hasFDerivAt.const_add _
  have e1 : (fun z : (Fin q → ℝ) × P3Vec r => (x₀ + Φ z.1, z.2)) = fun z => ((x₀, 0) : W × P3Vec r) + PhiE_58g r Φ z := by
    funext z; simp
  rw [e1]; exact h1

lemma pull_first_58g (hO : IsOpen O) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (O ×ˢ H')) (x₀ : W) (Φ : (Fin q → ℝ) →L[ℝ] W)
    {u : Fin q → ℝ} (hu : x₀ + Φ u ∈ O) {e : P3Vec r} (he : e ∈ H') :
    fderiv ℝ (fun z : (Fin q → ℝ) × P3Vec r => φ (x₀ + Φ z.1, z.2)) (u, e) = (fderiv ℝ φ (x₀ + Φ u, e)).comp (PhiE_58g r Φ) :=
  (((hφ.contDiffAt ((hO.prod hH).mem_nhds ⟨hu, he⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp (u, e)
    (pull_has_58g x₀ Φ (u, e))).fderiv

lemma pull_second_58g (hO : IsOpen O) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (O ×ˢ H')) (x₀ : W) (Φ : (Fin q → ℝ) →L[ℝ] W)
    {u : Fin q → ℝ} (hu : x₀ + Φ u ∈ O) {e : P3Vec r} (he : e ∈ H') (v w : (Fin q → ℝ) × P3Vec r) :
    fderiv ℝ (fderiv ℝ (fun z : (Fin q → ℝ) × P3Vec r => φ (x₀ + Φ z.1, z.2))) (u, e) v w =
      fderiv ℝ (fderiv ℝ φ) (x₀ + Φ u, e) (Φ v.1, v.2) (Φ w.1, w.2) := by
  have hS : IsOpen ((fun u => x₀ + Φ u) ⁻¹' O) := hO.preimage (by fun_prop)
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) (x₀ + Φ u, e) :=
    ((hφ.contDiffAt ((hO.prod hH).mem_nhds ⟨hu, he⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdL : DifferentiableAt ℝ (fderiv ℝ (fun z : (Fin q → ℝ) × P3Vec r => φ (x₀ + Φ z.1, z.2))) (u, e) :=
    (((pull_c2_58g hφ x₀ Φ).contDiffAt ((hS.prod hH).mem_nhds (Set.mk_mem_prod (show u ∈ (fun u => x₀ + Φ u) ⁻¹' O from hu) he))).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : (fun z => fderiv ℝ (fun z : (Fin q → ℝ) × P3Vec r => φ (x₀ + Φ z.1, z.2)) z w) =ᶠ[𝓝 (u, e)]
      fun z => fderiv ℝ φ (x₀ + Φ z.1, z.2) (Φ w.1, w.2) :=
    eventually_of_mem ((hS.prod hH).mem_nhds (Set.mk_mem_prod (show u ∈ (fun u => x₀ + Φ u) ⁻¹' O from hu) he)) fun z hz => by
      show fderiv ℝ _ (z.1, z.2) w = _
      rw [pull_first_58g hO hH hφ x₀ Φ hz.1 hz.2]; rfl
  have h2 : HasFDerivAt (fun z : (Fin q → ℝ) × P3Vec r => fderiv ℝ φ (x₀ + Φ z.1, z.2)) _ (u, e) :=
    hdd.hasFDerivAt.comp (u, e) (pull_has_58g x₀ Φ (u, e))
  have h3 := h2.clm_apply (hasFDerivAt_const ((Φ w.1, w.2) : W × P3Vec r) (u, e))
  have h4 := hdL.hasFDerivAt.clm_apply (hasFDerivAt_const w (u, e))
  have h5 := h4.fderiv.symm.trans (h1.fderiv_eq.trans h3.fderiv)
  have h6 := congrArg (fun D : ((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ => D v) h5
  simpa using h6

/-- **The stage hypotheses from the bounds of the original model**, `Φe_a = δ_av_a`. -/
theorem stage_of_pull_58g {φ : (Fin d → ℝ) → W × P3Vec r → ℝ} {H : Set (P3Vec r)} {η₀ : P3Vec r} {g : Fin q → ℝ} {k : Fin q → ℕ}
    {γ' A h : ℝ} {δ : Fin q → ℝ} {v : Fin q → W} (x₀ : W) (Φ : (Fin q → ℝ) →L[ℝ] W) (hΦ : ∀ a, Φ (Pi.single a 1) = δ a • v a)
    (hO : IsOpen O) (hH : IsOpen H') (hHc : Convex ℝ H') (hHs : H ⊆ H') (hη : η₀ ∈ H) (hg : ∀ a, 0 ≤ g a) (hk : ∀ a, k a ≤ 1)
    (hγ' : 0 ≤ γ') (hδ : ∀ a, 0 ≤ δ a) (hA : 0 ≤ A) (hh : 0 < h) (hh1 : h ≤ 1) (hφ : ∀ ξ, ContDiffOn ℝ 2 (φ ξ) (O ×ˢ H'))
    (b1 : ∀ x ∈ O, ∀ ξ a, |dirD_56a (fun y => φ ξ (y, η₀)) x (v a)| ≤ A * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a))
    (b2 : ∀ x ∈ O, ∀ e ∈ H', ∀ ξ, ‖fderiv ℝ (fun e => φ ξ (x, e)) e‖ ≤ A * GaussianLean.wEnv γ' ξ)
    (b3 : ∀ x ∈ O, ∀ e ∈ H', ∀ ξ a, ‖fderiv ℝ (fun e => dirD_56a (fun y => φ ξ (y, e)) x (v a)) e‖ ≤
      A * (GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a * GaussianLean.wEnv γ' ξ))
    (b4 : ∀ x ∈ O, ∀ e ∈ H, ∀ ξ a b, |dirD2_56a (fun y => φ ξ (y, e)) x (v b) (v a)| ≤
      A * ((GaussianLean.wEnv (g a) ξ * lamH h ξ ^ k a) * (GaussianLean.wEnv (g b) ξ * lamH h ξ ^ k b))) :
    NuisStage_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ((fun u => x₀ + Φ u) ⁻¹' O) H H' η₀ g k γ' δ A h where
  S_open := hO.preimage (by fun_prop)
  H'_open := hH
  H'_convex := hHc
  H_sub := hHs
  η0_mem := hη
  g_nonneg := hg
  k_le := hk
  γ'_nonneg := hγ'
  δ_nonneg := hδ
  A_nonneg := hA
  h_pos := hh
  h_le := hh1
  c2 ξ := pull_c2_58g (hφ ξ) x₀ Φ
  b1 u hu ξ a := by
    have e1 : fderiv ℝ (lz_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ξ) (u, η₀) (eA_58a r a) =
        δ a * dirD_56a (fun y => φ ξ (y, η₀)) (x₀ + Φ u) (v a) := by
      erw [pull_first_58g hO hH (hφ ξ) x₀ Φ hu (hHs hη)]
      rw [← slice_a_58g hO hH (hφ ξ) hu (hHs hη), ← smul_eq_mul, ← map_smul]
      simp [hΦ]
    rw [e1, abs_mul, abs_of_nonneg (hδ a)]
    exact (mul_le_mul_of_nonneg_left (b1 _ hu ξ a) (hδ a)).trans (le_of_eq (by ring))
  b2 u hu e he ξ w := by
    have e1 : fderiv ℝ (lz_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ξ) (u, e) (0, w) = fderiv ℝ (fun e => φ ξ (x₀ + Φ u, e)) e w := by
      erw [pull_first_58g hO hH (hφ ξ) x₀ Φ hu he]
      rw [← slice_e_58g hO hH (hφ ξ) hu he]
      simp
    rw [e1, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (b2 _ hu e he ξ) (norm_nonneg _))
  b3 u hu e he ξ a w := by
    have e1 : fderiv ℝ (fderiv ℝ (lz_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ξ)) (u, e) (0, w) (eA_58a r a) =
        δ a * fderiv ℝ (fun e => dirD_56a (fun y => φ ξ (y, e)) (x₀ + Φ u) (v a)) e w := by
      erw [pull_second_58g hO hH (hφ ξ) x₀ Φ hu he]
      rw [← slice_ea_58g hO hH (hφ ξ) hu he, ← smul_eq_mul, ← map_smul]
      simp [hΦ]
    rw [e1, abs_mul, abs_of_nonneg (hδ a), ← Real.norm_eq_abs]
    have h2 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun e => dirD_56a (fun y => φ ξ (y, e)) (x₀ + Φ u) (v a)) e) w).trans
      (mul_le_mul_of_nonneg_right (b3 _ hu e he ξ a) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h2 (hδ a)).trans (le_of_eq (by ring))
  b4 u hu e he ξ a b := by
    have e1 : fderiv ℝ (fderiv ℝ (lz_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ξ)) (u, e) (eA_58a r b) (eA_58a r a) =
        δ b * (δ a * dirD2_56a (fun y => φ ξ (y, e)) (x₀ + Φ u) (v b) (v a)) := by
      erw [pull_second_58g hO hH (hφ ξ) x₀ Φ hu (hHs he)]
      rw [← slice_ab_58g hO hH (hφ ξ) hu (hHs he)]
      have t1 : ((δ b • v b, 0) : W × P3Vec r) = δ b • (v b, 0) := by simp
      have t2 : ((δ a • v a, 0) : W × P3Vec r) = δ a • (v a, 0) := by simp
      simp only [hΦ]
      rw [t1, t2, map_smul, map_smul]
      show δ a * (δ b * (fderiv ℝ (fderiv ℝ (φ ξ)) (x₀ + Φ u, e) (v b, 0) (v a, 0))) = _
      ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg (hδ a), abs_of_nonneg (hδ b)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b4 _ hu e he ξ a b) (hδ a)) (hδ b)).trans (le_of_eq (by ring))

/-- The extra bound of (iii). -/
theorem second_of_pull_58g {φ : (Fin d → ℝ) → W × P3Vec r → ℝ} {γ' A : ℝ} (x₀ : W) (Φ : (Fin q → ℝ) →L[ℝ] W)
    (hO : IsOpen O) (hH : IsOpen H') (hφ : ∀ ξ, ContDiffOn ℝ 2 (φ ξ) (O ×ˢ H'))
    (b5 : ∀ x ∈ O, ∀ e ∈ H', ∀ ξ, ‖fderiv ℝ (fderiv ℝ (fun e => φ ξ (x, e))) e‖ ≤ A * GaussianLean.wEnv γ' ξ) :
    NuisSecond_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ((fun u => x₀ + Φ u) ⁻¹' O) H' γ' A := by
  intro u hu e he ξ w w'
  have e1 : fderiv ℝ (fderiv ℝ (lz_58a (fun u e ξ => φ ξ (x₀ + Φ u, e)) ξ)) (u, e) (0, w) (0, w') =
      fderiv ℝ (fderiv ℝ (fun e => φ ξ (x₀ + Φ u, e))) e w w' := by
    erw [pull_second_58g hO hH (hφ ξ) x₀ Φ hu he]
    rw [← slice_ee_58g hO hH (hφ ξ) hu he]
    simp
  rw [e1, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b5 _ hu e he ξ)
    (norm_nonneg _)) (norm_nonneg _))

end pull

/-! ### Smoothness known -/

/-- `u ↦ ∑_aδ_au_ae_a`. -/
def PhiK_58g (δ : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] P3Vec q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun a => δ a * u a
      map_add' := fun u v => by ext a; simp [mul_add]
      map_smul' := fun c u => by ext a; simp; ring }

lemma PhiK_apply_58g (δ u : Fin q → ℝ) : PhiK_58g δ u = WithLp.toLp 2 fun a => δ a * u a := rfl

lemma PhiK_single_58g (δ : Fin q → ℝ) (a : Fin q) : PhiK_58g δ (Pi.single a 1) = δ a • (EuclideanSpace.single a 1 : P3Vec q) := by
  rw [PhiK_apply_58g]; ext j
  by_cases hj : j = a
  · subst hj; simp
  · simp [hj]

/-- **`NuisStage_58a`, smoothness known**: Assumption H(i), and Assumptions A–B at every `η ∈ H` with common constants
(H(ii)). `A` does not depend on `h`, `δ`, `θ₀`. -/
theorem nuisStage_known_58g {L : P3Vec r → P3Vec q → (Fin d → ℝ) → ℝ} {Θ' : Set (P3Vec q)} {H H' : Set (P3Vec r)}
    {η₀ : P3Vec r} {γ : Fin q → ℝ} {γ' CN c C β : ℝ} (hH : AssHi_56a L Θ' H H' η₀ γ γ' CN)
    (hAB : ∀ e ∈ H, AssAB_56a Θ' (fun θ ω => Real.exp (L e θ ω)) γ c C β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (θ₀ : P3Vec q) (δ : Fin q → ℝ), (∀ a, 0 ≤ δ a) → ∀ h : ℝ, 0 < h → h ≤ 1 →
      let pt := fun u : Fin q → ℝ => θ₀ + WithLp.toLp 2 (fun b => δ b * u b)
      NuisStage_58a (fun u e ω => L e (pt u) ω) {u | pt u ∈ Θ'} H H' η₀ γ (fun _ => 0) γ' δ A h ∧
      ((∀ θ ∈ Θ', ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => L e θ ω)) e‖ ≤ CN * Partials19b.wEnv γ' ω) →
        NuisSecond_58a (fun u e ω => L e (pt u) ω) {u | pt u ∈ Θ'} H' γ' A) := by
  have hγ' : 0 ≤ γ' := le_trans (by positivity) hH.γ'_gt.le
  have hAB0 := hAB η₀ hH.η0_mem
  have hγ := fun a => (hAB0.order a).1
  have hCN := hH.CN_nonneg
  have hC0 := abs_nonneg C
  have hCC := mul_nonneg hC0 hC0
  have hA : 0 ≤ |C| + CN + |C| * |C| := by positivity
  have hle := fun η => wEnvE_le_wEnv (d := d) hγ' η
  have hle' := fun a η => wEnvE_le_wEnv (d := d) (hγ a) η
  have hw := fun (t : ℝ) (η : Fin d → ℝ) => Partials19b.wEnv_nonneg t η
  have hW := fun (t : ℝ) (η : Fin d → ℝ) => GaussianLean.wEnv_nonneg t η
  have hd2 : ∀ ω, ∀ e ∈ H', ContDiffOn ℝ 2 (fun θ => L e θ ω) Θ' := fun ω e he =>
    (hH.C2 ω).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun θ hθ => ⟨hθ, he⟩
  have hd1 : ∀ ω, ∀ e ∈ H', ∀ θ ∈ Θ', DifferentiableAt ℝ (fun θ => L e θ ω) θ := fun ω e he θ hθ =>
    ((hd2 ω e he).contDiffAt (hH.Θ_open.mem_nhds hθ)).differentiableAt (by norm_num)
  have first : ∀ e ∈ H, ∀ θ ∈ Θ', ∀ ω a, |dirD_56a (fun θ => L e θ ω) θ (EuclideanSpace.single a 1)| ≤ |C| * GaussianLean.wEnv (γ a) ω := by
    intro e he θ hθ ω a
    have h1 := (hAB e he).b1 θ hθ ω a
    rw [dirD_exp_56a (hd1 ω e (hH.H_sub he) θ hθ), abs_mul, abs_of_pos (Real.exp_pos _), mul_comm] at h1
    exact (le_of_mul_le_mul_right h1 (Real.exp_pos _)).trans (mul_le_mul (le_abs_self C) (hle' a ω) (hw _ _) hC0)
  refine ⟨|C| + CN + |C| * |C|, hA, fun θ₀ δ hδ h hh hh1 => ⟨?_, fun h2 => ?_⟩⟩
  · refine stage_of_pull_58g (φ := fun ξ z => L z.2 z.1 ξ) (v := fun a => (EuclideanSpace.single a 1 : P3Vec q)) θ₀ (PhiK_58g δ)
      (PhiK_single_58g δ) hH.Θ_open hH.isOpen hH.convex hH.H_sub hH.η0_mem hγ (fun _ => zero_le_one) hγ' hδ hA hh hh1 hH.C2
      (fun x hx ξ a => ?_) (fun x hx e he ξ => ?_) (fun x hx e he ξ a => ?_) (fun x hx e he ξ a b => ?_)
    · rw [pow_zero, mul_one]
      exact (first η₀ hH.η0_mem x hx ξ a).trans (mul_le_mul_of_nonneg_right (by linarith) (hW _ _))
    · exact (hH.bd x hx e he ξ).trans (mul_le_mul (by linarith) (hle ξ) (hw _ _) hA)
    · rw [pow_zero, mul_one, mul_comm (GaussianLean.wEnv (γ a) ξ)]
      exact (hH.bd_a x hx e he ξ a).trans (mul_le_mul (by linarith) (mul_le_mul (hle ξ) (hle' a ξ) (hw _ _) (hW _ _))
        (mul_nonneg (hw _ _) (hw _ _)) hA)
    · have h1 := (hAB e he).b1' x hx ξ b a
      rw [dirD2_exp_56a hH.Θ_open (hd2 ξ e (hH.H_sub he)) hx, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm] at h1
      have h3 := le_of_mul_le_mul_right h1 (Real.exp_pos _)
      have h4 := first e he x hx ξ a
      have h5 := first e he x hx ξ b
      have h6 := mul_le_mul h5 h4 (abs_nonneg _) ((abs_nonneg _).trans h5)
      rw [← abs_mul] at h6
      have h7 : C * (Partials19b.wEnv (γ b) ξ * Partials19b.wEnv (γ a) ξ) ≤ |C| * (GaussianLean.wEnv (γ b) ξ * GaussianLean.wEnv (γ a) ξ) :=
        mul_le_mul (le_abs_self C) (mul_le_mul (hle' b ξ) (hle' a ξ) (hw _ _) (hW _ _)) (mul_nonneg (hw _ _) (hw _ _)) hC0
      have h9 := mul_nonneg (hW (γ b) ξ) (hW (γ a) ξ)
      simp only [pow_zero, mul_one]
      set D := dirD2_56a (fun y => L e y ξ) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
      set P := dirD_56a (fun y => L e y ξ) x (EuclideanSpace.single b 1) * dirD_56a (fun y => L e y ξ) x (EuclideanSpace.single a 1)
      have h8 : |D| ≤ |D + P| + |P| := by
        have := abs_sub (D + P) P
        rwa [add_sub_cancel_right] at this
      have h10 := mul_nonneg hCN h9
      have h11 : |D + P| ≤ _ := h3
      calc |D| ≤ |C| * (GaussianLean.wEnv (γ b) ξ * GaussianLean.wEnv (γ a) ξ) +
            |C| * GaussianLean.wEnv (γ b) ξ * (|C| * GaussianLean.wEnv (γ a) ξ) := h8.trans (add_le_add (h11.trans h7) h6)
        _ ≤ (|C| + CN + |C| * |C|) * (GaussianLean.wEnv (γ a) ξ * GaussianLean.wEnv (γ b) ξ) := by linarith
  · refine second_of_pull_58g (φ := fun ξ z => L z.2 z.1 ξ) θ₀ (PhiK_58g δ) hH.Θ_open hH.isOpen hH.C2 fun x hx e he ξ => ?_
    exact (h2 x hx e he ξ).trans (mul_le_mul (by linarith) (hle ξ) (hw _ _) hA)

/-! ### Smoothness unknown -/

/-- `u ↦ A_h(δu)`: the raw increment of the centred local coordinate. -/
def PhiU_58g (h : ℝ) (δ : Fin (p + 2) → ℝ) : (Fin (p + 2) → ℝ) →L[ℝ] Jet p :=
  (centLinCLM h).comp ((EuclideanSpace.equiv (Fin (p + 2)) ℝ).toContinuousLinearMap.comp (PhiK_58g δ))

lemma PhiU_apply_58g (h : ℝ) (δ u : Fin (p + 2) → ℝ) : PhiU_58g h δ u = centLin h (WithLp.toLp 2 fun a => δ a * u a) := rfl

lemma PhiU_single_58g (h : ℝ) (δ : Fin (p + 2) → ℝ) (a : Fin (p + 2)) :
    PhiU_58g h δ (Pi.single a 1) = δ a • centLin h (EuclideanSpace.single a 1) := by
  have e2 : (centLin h (EuclideanSpace.single a 1) : Jet p) = centLinCLM h (Pi.single a 1) := rfl
  show centLinCLM h ((EuclideanSpace.equiv (Fin (p + 2)) ℝ) (PhiK_58g δ (Pi.single a 1))) = _
  rw [PhiK_single_58g, map_smul, map_smul, e2]; rfl

/-- `x₀ + A_h(δu)` is the raw point of the centred parameter `ϑ₀^c + δu`. -/
lemma cent_PhiU_58g (x₀ : Jet p) (h : ℝ) (δ u : Fin (p + 2) → ℝ) :
    cent x₀.2.2 h (ofJet x₀ + WithLp.toLp 2 fun a => δ a * u a) = x₀ + PhiU_58g h δ u := by
  have h1 := cent_add_smul x₀.2.2 h (ofJet x₀) (WithLp.toLp 2 fun a => δ a * u a) 1
  rw [one_smul, one_smul] at h1
  rw [h1, PhiU_apply_58g]
  congr 1
  simp [cent]

/-- The centred score is differentiable in the nuisance, with derivative `O(w'w_a)`. -/
lemma centScore_nuis_58g {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η₀ : P3Vec r} {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hH : AssHS L x₀ U γ H H' η₀ γ' CN dηL dηpd)
    (hU : IsOpen U) (hLS : ∀ e ∈ H', ∀ x ω, L e x ω = x.1 + L e (0, x.2) ω) (h : ℝ) {x : Jet p} (hxU : x ∈ U) (a : Fin (p + 2))
    (ω : Fin d → ℝ) {e : P3Vec r} (he : e ∈ H') :
    ‖fderiv ℝ (fun e => pd (L e) x (centLin h (EuclideanSpace.single a 1)) ω) e‖ ≤
      CN * (GaussianLean.wEnv γ' ω * GaussianLean.wEnv (cgam γ a) ω) := by
  have hγ' : 0 ≤ γ' := le_trans (by positivity) hH.γ'_gt.le
  have hle := fun η => wEnvE_le_wEnv (d := d) hγ' η
  have hγ := fun j => ((hH.F η₀ hH.η0_mem).order j).1
  have hCN := hH.CN_nonneg
  have hd2 : ∀ e' ∈ H', DifferentiableAt ℝ (fun y => L e' y ω) x := fun e' he' =>
    (((hH.C2 ω).contDiffAt ((hU.prod hH.isOpen).mem_nhds ⟨hxU, he'⟩)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hnhds := hH.isOpen.mem_nhds he
  have hw0 := GaussianLean.wEnv_nonneg γ' ω
  induction a using Fin.cases with
  | zero =>
    rw [((hasFDerivAt_const (1 : ℝ) e).congr_of_eventuallyEq (eventually_of_mem hnhds fun e'' he'' =>
      pd_centLin_tau (hd2 e'' he'') (hLS e'' he'') h)).fderiv, norm_zero]
    exact mul_nonneg hCN (mul_nonneg hw0 (GaussianLean.wEnv_nonneg _ _))
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      rw [(((hH.hasDeriv_pd x hxU e he eBe ω).add_const (2 * Real.log (1 / h))).congr_of_eventuallyEq
        (eventually_of_mem hnhds fun e'' he'' => pd_centLin_beta (hd2 e'' he'') (hLS e'' he'') h)).fderiv,
        cgam_beta, wEnv_zero_56a, mul_one]
      exact (hH.bd_be x hxU e he ω).trans (mul_le_mul_of_nonneg_left (hle ω) hCN)
    | cast j =>
      rw [((hH.hasDeriv_pd x hxU e he (eTh j) ω).congr_of_eventuallyEq
        (eventually_of_mem hnhds fun e'' he'' => pd_centLin_theta (hd2 e'' he'') (hLS e'' he'') h j)).fderiv, cgam_theta]
      exact (hH.bd_th x hxU e he j ω).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hle ω) (wEnvE_le_wEnv (hγ j) ω)
        (Partials19b.wEnv_nonneg _ _) hw0) hCN)

/-- `abs_pd2_centLin_le` with the constant of F(ii). -/
lemma abs_pd2_centLin_unif_58g {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) {C : ℝ}
    (hC : ∀ x ∈ U, ∀ ω, (∀ j k, |pd2 L x (eTh j) (eTh k) ω| ≤ C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv (γ k) ω)) ∧
      (∀ j, |pd2 L x (eTh j) eBe ω| ≤ C * Partials19b.wEnv (γ j) ω ∧ |pd2 L x eBe (eTh j) ω| ≤ C * Partials19b.wEnv (γ j) ω) ∧
      |pd2 L x eBe eBe ω| ≤ C) (h : ℝ) {y : Jet p} (hy : y ∈ U) (a b : Fin (p + 2)) (η : Fin d → ℝ) :
    |pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η| ≤
      |C| * GaussianLean.wEnv (cgam γ a + cgam γ b) η := by
  obtain ⟨t, ht⟩ := centLin_eq_cdir h a
  obtain ⟨t', ht'⟩ := centLin_eq_cdir h b
  have hD : ∀ z w, pd2 L y z w η = fderiv ℝ (fderiv ℝ (fun x => L x η)) y z w := fun z w => pd2_eq_D2 hF.smooth hU hy z w η
  have h1 : ∀ w, fderiv ℝ (fderiv ℝ (fun x => L x η)) y eTau w = 0 := fun w => by
    rw [← hD]; exact pd2_tau_left hLS y w η
  have h2 : ∀ z, fderiv ℝ (fderiv ℝ (fun x => L x η)) y z eTau = 0 := fun z => by
    rw [← hD]; exact pd2_tau_right hLS y z η
  have e : pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η =
      pd2 L y (cdir b) (cdir a) η := by
    rw [ht, ht', hD, hD]
    simp [h1, h2]
  rw [e]
  exact abs_pd2_cdir_le hF hU hC hy a b η

/-- **`NuisStage_58a`, smoothness unknown** (centred coordinates): Assumption H with constants common to `η ∈ H`
(`AssHSU`), and the model `f_{ϑ,η} = e^τg_{θ,β,η}` for `η ∈ H'`. `A` does not depend on `h`, `δ`. -/
theorem nuisStage_unknown_58g {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η₀ : P3Vec r} {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hHU : AssHSU L x₀ U γ H H' η₀ γ' CN dηL dηpd)
    (hU : IsOpen U) (hLS : ∀ e ∈ H', ∀ x ω, L e x ω = x.1 + L e (0, x.2) ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : Fin (p + 2) → ℝ, (∀ a, 0 ≤ δ a) → ∀ h : ℝ, 0 < h → h ≤ 1 →
      let pt := fun u : Fin (p + 2) → ℝ => cent x₀.2.2 h (ofJet x₀ + WithLp.toLp 2 (fun b => δ b * u b))
      NuisStage_58a (fun u e ω => L e (pt u) ω) {u | pt u ∈ U} H H' η₀ (cgam γ) ck γ' δ A h ∧
      ((∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => L e x ω)) e‖ ≤ CN * Partials19b.wEnv γ' ω) →
        NuisSecond_58a (fun u e ω => L e (pt u) ω) {u | pt u ∈ U} H' γ' A) := by
  have hH := hHU.toAssHS
  obtain ⟨C, hC⟩ := hHU.second_unif
  have hγ' : 0 ≤ γ' := le_trans (by positivity) hH.γ'_gt.le
  have hη₀ := hH.H_sub hH.η0_mem
  have hF0 := hH.F η₀ hH.η0_mem
  have hg := cgam_nonneg fun j => (hF0.order j).1
  have hCN := hH.CN_nonneg
  have hC0 := abs_nonneg C
  obtain ⟨A₁, hA₁, hp1⟩ := abs_pd_centLin_le hF0 hU (hLS η₀ hη₀)
  have hA : 0 ≤ A₁ + CN + |C| := by positivity
  have hle := fun η => wEnvE_le_wEnv (d := d) hγ' η
  have hw := fun (t : ℝ) (η : Fin d → ℝ) => Partials19b.wEnv_nonneg t η
  have hW := fun (t : ℝ) (η : Fin d → ℝ) => GaussianLean.wEnv_nonneg t η
  refine ⟨A₁ + CN + |C|, hA, fun δ hδ h hh hh1 => ?_⟩
  simp only [cent_PhiU_58g]
  refine ⟨?_, fun h2 => ?_⟩
  · have hl := fun (ξ : Fin d → ℝ) (a : Fin (p + 2)) => (one_le_pow₀ (one_le_lamH h ξ) : 1 ≤ lamH h ξ ^ ck a)
    refine stage_of_pull_58g (φ := fun ξ z => L z.2 z.1 ξ) (v := fun a => (centLin h (EuclideanSpace.single a 1) : Jet p)) x₀
      (PhiU_58g h δ) (PhiU_single_58g h δ) hU hH.isOpen hH.convex hH.H_sub hH.η0_mem hg ck_le_one hγ' hδ hA hh hh1 hH.C2
      (fun x hx ξ a => ?_) (fun x hx e he ξ => ?_) (fun x hx e he ξ a => ?_) (fun x hx e he ξ a b => ?_)
    · have h1 := hp1 h hh x hx a ξ
      rw [mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hW _ _) (by linarith [hl ξ a])))
    · rw [show fderiv ℝ (fun e => L e x ξ) e = dηL e x ξ from (hH.hasDeriv_L x hx e he ξ).fderiv]
      exact (hH.bd_L x hx e he ξ).trans (mul_le_mul (by linarith) (hle ξ) (hw _ _) hA)
    · refine (centScore_nuis_58g hH hU hLS h hx a ξ he).trans ?_
      refine mul_le_mul (by linarith) ?_ (mul_nonneg (hW _ _) (hW _ _)) hA
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hW _ _) (hl ξ a)) (hW _ _)
    · refine (abs_pd2_centLin_unif_58g (hH.F e he) hU (hLS e (hH.H_sub he)) (hC e he) h hx a b ξ).trans ?_
      rw [GaussianLean.wEnv_add]
      exact mul_le_mul (by linarith) (mul_le_mul (le_mul_of_one_le_right (hW _ _) (hl ξ a))
        (le_mul_of_one_le_right (hW _ _) (hl ξ b)) (hW _ _) (mul_nonneg (hW _ _) (by linarith [hl ξ a])))
        (mul_nonneg (hW _ _) (hW _ _)) hA
  · refine second_of_pull_58g (φ := fun ξ z => L z.2 z.1 ξ) x₀ (PhiU_58g h δ) hU hH.isOpen hH.C2 fun x hx e he ξ => ?_
    exact (h2 x hx e he ξ).trans (mul_le_mul (by linarith) (hle ξ) (hw _ _) hA)

end MLEJets.Bridge
