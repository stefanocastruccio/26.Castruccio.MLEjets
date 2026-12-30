import MLEJets.Bridge.P3LanS
import GaussianLean.Lattice.FoldSumV

/-!
# `sec:unknown`: the `C²` of (E) for the centred model (continuity of `∂_u∂_ur_u` in `u`)

Paper: `supp/part3.tex`, Assumption `ass:F` (`ϑ ↦ log f_ϑ(ω)` is `C²` on `U`), `lem:pc-local` (E–G case, (E):
`r_u` is `C²` in `u`), used in `prop:uniform` / `thm:onestep` (unknown smoothness).

* `continuousOn_pd`, `continuousOn_pd2`: `y ↦ ∂_wL(y,ω)` and `y ↦ ∂_z∂_wL(y,ω)` are continuous on the open `U`
  (`L(·,ω)` is `C²` on `U`; general in the jet coordinates);
* `continuousOn_centD2`: `v ↦ ∂_a∂_bf^c(v)` (`centD2`) is continuous on `{v : cent v ∈ U}`;
* `centModel_D2r_contOn`: **the `C²` of (E) for the `L²(C_h)` representation of `centModel`**: eventually, on every
  ball, `u ↦ ∂_u∂_{u_a}r_u(x)` (`D2rN centD2N`) is continuous (dominated lattice sum, `abs_centD2_le`), from
  `Δₙ → 0` and `Δ_ββlog(1/h) → 0`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Cont

variable {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}

/-- `y ↦ ∂_wL(y,ω)` is continuous on the open `U` (`L(·,ω)` `C²` on `U`). -/
lemma continuousOn_pd (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U) (hU : IsOpen U) (w : Jet p) (ω : Fin d → ℝ) :
    ContinuousOn (fun y => pd L y w ω) U := by
  have h1 : ContinuousOn (fderiv ℝ (fun x => L x ω)) U :=
    (hS ω).continuousOn_fderiv_of_isOpen hU (by norm_num)
  refine (h1.clm_apply (continuousOn_const (c := w))).congr fun y hy => ?_
  exact pd_eq_fderiv (diffAt_L hS hU hy ω) w

/-- `y ↦ ∂_z∂_wL(y,ω)` is continuous on the open `U` (`L(·,ω)` `C²` on `U`). -/
lemma continuousOn_pd2 (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U) (hU : IsOpen U) (z w : Jet p)
    (ω : Fin d → ℝ) : ContinuousOn (fun y => pd2 L y z w ω) U := by
  set G := fderiv ℝ (fun x => L x ω)
  have hG1 : ContDiffOn ℝ 1 G U := (hS ω).fderiv_of_isOpen hU (by norm_num)
  have hG2 : ContinuousOn (fderiv ℝ G) U := hG1.continuousOn_fderiv_of_isOpen hU le_rfl
  refine ((hG2.clm_apply (continuousOn_const (c := z))).clm_apply (continuousOn_const (c := w))).congr
    fun y hy => ?_
  have hd : DifferentiableAt ℝ G y := (hG1.differentiableOn (by norm_num) y hy).differentiableAt (hU.mem_nhds hy)
  have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  have he : (fun x => pd L x w ω) =ᶠ[𝓝 y] fun x => G x w :=
    Filter.mem_of_superset (hU.mem_nhds hy) fun x hx => pd_eq_fderiv (diffAt_L hS hU hx ω) w
  show pd2 L y z w ω = fderiv ℝ G y z w
  rw [pd2_eq_fderiv hS hU hy, he.fderiv_eq, hh.fderiv]
  simp

/-- `v ↦ ∂_a∂_bf^c(v)` is continuous on `{v : cent v ∈ U}`. -/
lemma continuousOn_centD2 (hS : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U) (hU : IsOpen U) (β₀ h : ℝ)
    (a b : Fin (p + 2)) (ω : Fin d → ℝ) :
    ContinuousOn (fun v => centD2 L β₀ h v a b ω) {v | cent β₀ h v ∈ U} := by
  have hc : ContinuousOn (cent (p := p) β₀ h) {v | cent β₀ h v ∈ U} := (continuous_cent β₀ h).continuousOn
  have hm : Set.MapsTo (cent (p := p) β₀ h) {v | cent β₀ h v ∈ U} U := fun v hv => hv
  have hL : ContinuousOn (fun v => L (cent β₀ h v) ω) {v | cent β₀ h v ∈ U} := (hS ω).continuousOn.comp hc hm
  have hpd : ∀ w, ContinuousOn (fun v => pd L (cent β₀ h v) w ω) {v | cent β₀ h v ∈ U} := fun w =>
    (continuousOn_pd hS hU w ω).comp hc hm
  have hpd2 : ∀ z w, ContinuousOn (fun v => pd2 L (cent β₀ h v) z w ω) {v | cent β₀ h v ∈ U} := fun z w =>
    (continuousOn_pd2 hS hU z w ω).comp hc hm
  unfold centD2
  exact hL.rexp.mul (((hpd _).mul (hpd _)).add (hpd2 _ _))

end Cont

section centC2

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The `C²` of (E) for `centModel`**: eventually, on every ball, `u ↦ ∂_u∂_{u_a}r_u(x)` is continuous, for the
`L²(C_h)` representation with `∂_u∂_ur = D2rN centD2N` (any envelopes and radius), from `Δₙ → 0` and
`Δ_ββlog(1/h) → 0` (the ball lies in `{u : ϑ₀ + Δₙu ∈ Θ'ₙ}`, where `ptS` is affine in `u` and the second derivatives
are continuous and dominated uniformly by `abs_centD2_le`). -/
theorem centModel_D2r_contOn (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0))
    (Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) (T : ℝ) :
    let M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) Me ρ
    ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T) := by
  intro M R
  obtain ⟨K, hK0, hK⟩ := abs_centD2_le hE hF hU hUc hx₀ hLS
  filter_upwards [centModel_ball_sub hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm hΔ0 hΔlog T]
    with n hn a x
  set S : Set (Fin (p + 2) → ℝ) := {u | M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n}
  have hsub : Metric.closedBall (0 : Fin (p + 2) → ℝ) T ⊆ S := fun u hu => (hn hu).1
  set ℓ : (Fin (p + 2) → ℝ) → P3Vec (p + 2) := fun u => WithLp.toLp 2 (p3Loc (WithLp.ofLp M.ϑ0) (M.Δ n) u)
  have hℓ : Continuous ℓ := (PiLp.continuous_toLp 2 _).comp (continuous_p3Loc _ _)
  have hS : ∀ u ∈ S, ℓ u ∈ M.Θ' n := fun u hu => by
    rw [show ℓ u = M.pt n (WithLp.toLp 2 u) from (M.pt_toLp_eq n u).symm]; exact hu
  have hfold : ∀ b, ContinuousOn (fun u => foldSum (M.h n)
      (fun ξ => centD2N L x₀ h n (ℓ u) a b ξ) (WithLp.ofLp x.1)) S := fun b =>
    continuousOn_foldSumV_param (G := fun u ξ => centD2N L x₀ h n (ℓ u) a b ξ)
      (B := K * (1 + 2 * |Real.log (1 / h n)|) ^ 2) (M.s_gt n) (M.hh n)
      (fun ξ => (continuousOn_centD2 hF.smooth hU x₀.2.2 (h n) a b ξ).comp hℓ.continuousOn
        fun u hu => (hS u hu).1.1)
      (fun t ht ξ => by rw [Real.norm_eq_abs]; exact hK (h n) _ (hS t ht) a b ξ) _
  have hg : ContinuousOn (fun u => ∑ b, (M.Δ n a * M.Δ n b * foldSum (M.h n)
      (fun ξ => centD2N L x₀ h n (ℓ u) a b ξ) (WithLp.ofLp x.1) / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) b) S :=
    continuousOn_finsetSum _ fun b _ =>
      (((continuousOn_const.mul (hfold b)).div_const _).smul continuousOn_const)
  refine (hg.mono hsub).congr fun u hu => ?_
  show M.D2rN (centD2N L x₀ h) n a u M.η0 x = _
  unfold P3FoldModelN.D2rN
  rw [M.ptS_of_mem (hsub hu)]
  rfl

end centC2

end MLEJets.Bridge
