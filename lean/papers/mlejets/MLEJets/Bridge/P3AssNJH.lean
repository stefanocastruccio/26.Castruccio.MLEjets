import MLEJets.Bridge.P3AssNJ
import MLEJets.Bridge.L2PaperWrap

/-!
# Assumption (H) without the slice condition `{ϑ₀} × H' ⊆ Θ'`

`P3AssNJ` extends `P3AssN`, whose field `slice` asks for Assumptions A–B on `{ϑ₀} × H'` (`(ϑ₀,η) ∈ Θ'` for every
`η ∈ H'`). The paper's `ass:H`(ii) (`supp/part3.tex` l. 465) asks for Assumptions A–B only for `η ∈ H`. This file
states (H) exactly as in the paper (`P3AssNJH`: (i) on `U × H'`, (ii) for `η ∈ H` through `U × H ⊆ Θ'`, nothing on
`{ϑ₀} × (H' \ H)`), and reproves (N), (E) and `P3AllMatchesL2.nuis` for `l2RepN` from it.

The representation `l2RepN` reads `η` through `ηs`, which tests `(ϑ₀,η) ∈ Θ'`; the region of (N) is therefore
`NRegionH = NRegion ∧ (ϑ₀,η) ∈ Θ'`, and on `U × H` it is implied by (ii) (`nRegionH_of_mem`).

* `P3AssNJH`, `P3AssNJ.toH` (the old form implies the new one);
* `l2RepN_HN1on_JH`, `l2RepN_HE_JH`, `nuisAtomsH`, `l2RepN_nuis_JH`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Assumption (H) (`ass:H`), smoothness known, as in the paper** (`supp/part3.tex` l. 465): `H'` open convex,
`H ⊆ H'` compact, `η₀ ∈ H`, `γ' > d/2`; `U` (the paper's `Θ'` for the jet) open convex, `ϑ₀ ∈ U`;
(i) on `U × H'`: `f > 0`, `C²` in `(ϑ,η)`, `dθ = ∂_{ϑ_a}f`, `η`-derivatives `dηfJ`, `dηdJ` of `f`, `∂_af` with
`‖∂_ηf‖ ≤ C_Nw_{γ'}f`, `‖∂_η∂_af‖ ≤ C_Nw_{γ'}w_af`; (ii) for `η ∈ H` Assumptions A–B: `U × H ⊆ Θ'`.
No condition at `(ϑ₀,η)` for `η ∈ H' \ H`. -/
structure P3AssNJH (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H H' : Set (P3Vec r)) (γ' CN : ℝ)
    (dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen H'
  convex : Convex ℝ H'
  γ'_gt : (d : ℝ) < 2 * γ'
  CN_nonneg : 0 ≤ CN
  U_open : IsOpen U
  U_convex : Convex ℝ U
  ϑ0_mem : M.ϑ0 ∈ U
  H_compact : IsCompact H
  H_sub : H ⊆ H'
  η0_memH : M.η0 ∈ H
  pos : ∀ θ ∈ U, ∀ e ∈ H', ∀ ω, 0 < M.fθ (θ, e) ω
  C2 : ∀ ω, ContDiffOn ℝ 2 (fun p : P3Vec q × P3Vec r => M.fθ p ω) (U ×ˢ H')
  hasDeriv_a : ∀ θ ∈ U, ∀ e ∈ H', ∀ a ω, HasDerivAt
    (fun τ : ℝ => M.fθ ((θ, e) + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ω) (M.dθ (θ, e) a ω) 0
  hasDeriv_fJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ ω, HasFDerivAt (fun e' => M.fθ (θ, e') ω) (dηfJ (θ, e) ω) e
  hasDeriv_dJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ a ω, HasFDerivAt (fun e' => M.dθ (θ, e') a ω) (dηdJ (θ, e) a ω) e
  bd_fJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ ω, ‖dηfJ (θ, e) ω‖ ≤
    CN * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * M.fθ (θ, e) ω
  bd_dJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ a ω, ‖dηdJ (θ, e) a ω‖ ≤
    CN * ((1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * M.fθ (θ, e) ω
  AB : ∀ θ ∈ U, ∀ e ∈ H, (θ, e) ∈ M.Θ'

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The earlier transcription (with the slice condition) implies the paper's form. -/
theorem P3AssNJ.toH (hJ : P3AssNJ M U H H' γ' CN dηf dηd dηfJ dηdJ) : P3AssNJH M U H H' γ' CN dηfJ dηdJ :=
  { hJ with }

/-- The region of (N) for the paper's form of (H): `NRegion` and `(ϑ₀,η) ∈ Θ'` (where `l2RepN` reads `η`). -/
def NRegionH (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H' : Set (P3Vec r)) (n : ℕ) (u : Fin q → ℝ)
    (η : P3Vec r) : Prop :=
  M.NRegion U H' n u η ∧ (M.ϑ0, η) ∈ M.Θ'

/-- On `U × H`, Assumption (H)(ii) puts the point in the region of (N). -/
lemma nRegionH_of_mem (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) {n : ℕ} {u : Fin q → ℝ}
    (hu : WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u) ∈ U) {e : P3Vec r} (he : e ∈ H) : M.NRegionH U H' n u e :=
  ⟨⟨hu, hJ.H_sub he, hJ.AB _ hu e he⟩, hJ.AB _ hJ.ϑ0_mem e he⟩

/-- **(E) on `𝒰ₙ × H₀`** for `l2RepN C_s`, paper's form of (H). -/
theorem l2RepN_HE_JH (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H' n u η) :
    (M.l2RepN Cs).HE 𝒰 H₀ :=
  h𝒰.mono fun _ hn u hu η hη => l2RepN_ept hB hCs (hn u hu η hη).2 (hn u hu η hη).1.2.2

/-- **(N), first order, on `𝒰ₙ × H₀`, paper's form of (H)** (proof of `l2RepN_HN1on_J`) for `l2RepN C_s` (any `C_s`), when `ϑ₀ + Δₙu ∈ U` on `𝒰ₙ`: at `θ = ϑ₀ + Δₙu`,
`r_{u,e} = f_{θ,e,h}/f_{0,h} - 1` for `e ∈ H`; on `S = H' ∩ B(e,1)` the bound `‖∂_ηf‖ ≤ C_N f` gives
`f_{θ,t} ≤ e^{C_N} f_{θ,e}` (`le_mul_exp_of_norm_fderiv_le_mul`), so the folding is differentiated termwise in `η`
(`hasFDerivAt_foldSum_param_of_preconnected`) and `fold_value_div_le` gives `‖∂_ηr‖ ≤ C_NC₁/c'·m_{γ'} = C_NC₁/c'·w'(ρ)`. -/
theorem l2RepN_HN1on_JH (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)}
    {H₀ : Set (P3Vec r)} (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H' n u η) :
    (M.l2RepN Cs).HN1on (wN γ') 𝒰 H₀ := by
  set R := M.l2RepN Cs
  have hK := M.foldOneConst_pos
  have hγ0 : 0 ≤ γ' := by linarith [hJ.γ'_gt, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hCN := hJ.CN_nonneg
  have hC0 := M.C_nonneg
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hKN : 0 ≤ M.KN CN := mul_nonneg hCN (div_nonneg hK.le hcS.le)
  have hwS : ∀ ω : Fin d → ℝ, 0 ≤ (1 + ‖ω‖) ^ (-M.s) := fun ω => by positivity
  have heu : ∀ (ω : Fin d → ℝ), (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') ≤ 1 := fun ω =>
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))])
      (by linarith)
  have hbase := M.sup_bounds M.mem0
  refine ⟨M.KN CN, h𝒰.mono fun n hn u hu x => ?_⟩
  set θ := WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u)
  have hR : ∀ e ∈ H₀, M.NRegion U H' n u e := fun e he => (hn u hu e he).1
  have hR0 : ∀ e ∈ H₀, (M.ϑ0, e) ∈ M.Θ' := fun e he => (hn u hu e he).2
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hZ : 0 < Z := (fold_ratio_bounds hcS hbase.1 hbase.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).1
  have hρ : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
  -- termwise differentiation in `η` at `e ∈ H`
  have key : ∀ e ∈ H₀, ∃ L : P3Vec r →L[ℝ] ℝ,
      HasFDerivAt (fun v => foldSum (M.h n) (M.fθ (θ, v)) ω) L e ∧
        ∀ w, L w = foldSum (M.h n) (fun ξ => dηfJ (θ, e) ξ w) ω := by
    intro e he
    obtain ⟨hθ, heH', hmem⟩ := hR e he
    set S := H' ∩ Metric.ball e 1
    have hSo : IsOpen S := hJ.isOpen.inter Metric.isOpen_ball
    have hSc : Convex ℝ S := hJ.convex.inter (convex_ball e 1)
    have heS : e ∈ S := ⟨heH', Metric.mem_ball_self one_pos⟩
    have hpe := M.sup_bounds hmem
    have hgrow : ∀ t ∈ S, ∀ ξ, M.fθ (θ, t) ξ ≤ M.fθ (θ, e) ξ * exp CN := fun t ht ξ => by
      have h1 := le_mul_exp_of_norm_fderiv_le_mul (g := fun t => M.fθ (θ, t) ξ) (g' := fun t => dηfJ (θ, t) ξ)
        (K := CN) hSc (fun t ht => hJ.pos θ hθ t ht.1 ξ) (fun t ht => hJ.hasDeriv_fJ θ hθ t ht.1 ξ)
        (fun t ht => (hJ.bd_fJ θ hθ t ht.1 ξ).trans (by
          have := hJ.pos θ hθ t ht.1 ξ
          have := heu ξ
          nlinarith [mul_le_mul_of_nonneg_left (heu ξ) hCN])) heS ht
      refine h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hJ.pos θ hθ e heH' ξ).le)
      have hd : ‖t - e‖ < 1 := by rw [← dist_eq_norm]; exact ht.2
      nlinarith [norm_nonneg (t - e)]
    have hB0 : 0 ≤ M.C * (1 + CN * exp CN) := mul_nonneg hC0 (by positivity)
    exact hasFDerivAt_foldSum_param_of_preconnected (G := fun t => M.fθ (θ, t)) (G' := fun t => dηfJ (θ, t))
      (B := M.C * (1 + CN * exp CN)) hSo hSc.isPreconnected M.hAB.s_gt (M.hh n)
      (fun t ht ξ => hJ.hasDeriv_fJ θ hθ t ht.1 ξ) heS
      (fun ξ => by
        rw [abs_of_pos (hJ.pos θ hθ e heH' ξ)]
        refine (hpe.2 ξ).trans (mul_le_mul_of_nonneg_right ?_ (hwS ξ))
        nlinarith [mul_nonneg hCN (exp_pos CN).le])
      (fun t ht ξ => by
        refine (hJ.bd_fJ θ hθ t ht.1 ξ).trans ?_
        have h1 := heu ξ
        have h2 := hgrow t ht ξ
        have h3 := (hJ.pos θ hθ t ht.1 ξ).le
        have h4 := hpe.2 ξ
        have h5 := (exp_pos CN).le
        have hX := hwS ξ
        calc CN * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * M.fθ (θ, t) ξ
            ≤ CN * 1 * (M.fθ (θ, e) ξ * exp CN) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hCN) h2 h3 (by linarith)
          _ ≤ CN * 1 * ((M.C * (1 + ‖ξ‖) ^ (-M.s)) * exp CN) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h5) (by linarith)
          _ ≤ M.C * (1 + CN * exp CN) * (1 + ‖ξ‖) ^ (-M.s) := by
              nlinarith [mul_nonneg hC0 hX, mul_nonneg (mul_nonneg hC0 hX) (mul_nonneg hCN h5)])
      heS ω
  choose! Lf hLf using key
  refine ⟨fun e => Z⁻¹ • Lf e, fun e he => ⟨?_, ?_⟩⟩
  · have core := ((hLf e he).1.mul_const Z⁻¹).sub_const 1
    refine core.hasFDerivWithinAt.congr (fun v hv => ?_) ?_
    · show R.r n u v x = _
      rw [l2RepN_r, ptS_eta (hR0 v hv) (hR v hv).2.2, div_eq_mul_inv]
    · show R.r n u e x = _
      rw [l2RepN_r, ptS_eta (hR0 e he) (hR e he).2.2, div_eq_mul_inv]
  · obtain ⟨hθ, heH', hmem⟩ := hR e he
    have hpe := M.sup_bounds hmem
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKN (wN_nonneg _ _)) fun w => ?_
    change ‖Z⁻¹ • (Lf e w)‖ ≤ _
    rw [(hLf e he).2 w, smul_eq_mul, Real.norm_eq_abs, ← div_eq_inv_mul, hρ]
    have hv := fold_value_div_le (g := fun ξ => dηfJ (θ, e) ξ w) (A := CN * ‖w‖) hcS hpe.1 hpe.2 hbase.1
      hbase.2 M.hAB.s_gt hγ0 (M.hh n) (M.hh1 n) (mul_nonneg hCN (norm_nonneg w)) (fun ξ => by
        rw [← Real.norm_eq_abs]; refine ((dηfJ (θ, e) ξ).le_opNorm w).trans ?_
        have := hJ.bd_fJ θ hθ e heH' ξ
        have hw := euclidW_le_wEnv hγ0 ξ
        have h3 := (hJ.pos θ hθ e heH' ξ).le
        calc ‖dηfJ (θ, e) ξ‖ * ‖w‖ ≤ CN * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
              M.fθ (θ, e) ξ * ‖w‖ := mul_le_mul_of_nonneg_right this (norm_nonneg w)
          _ ≤ CN * wEnv γ' ξ * M.fθ (θ, e) ξ * ‖w‖ := by gcongr
          _ = CN * ‖w‖ * wEnv γ' ξ * M.fθ (θ, e) ξ := by ring) ω
    refine hv.trans (le_of_eq ?_)
    unfold KN; ring

/-- The nuisance atoms read as `NRegionH` (the region of (N) for the paper's form of (H)). -/
noncomputable def nuisAtomsH (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H' : Set (P3Vec r))
    (A : P3Atoms q r M.N) : P3Atoms q r M.N :=
  { A with
    nuis1 := fun n u η => M.NRegionH U H' n u.ofLp η
    nuis2 := fun n u η => M.NRegionH U H' n u.ofLp η }

/-- **`P3AllMatchesL2.nuis` for `l2RepN`, paper's form of (H)** (as `l2RepN_nuis_J`). -/
theorem l2RepN_nuis_JH (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) (Cs : ℝ) (A : P3Atoms q r M.N)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.nuisAtomsH U H' (A.withL2Local (M.l2RepN Cs) d Sig))
    ∀ (calU : ℕ → Set (P3Vec q)) (H₀ : Set (P3Vec r)), P.HypF5 → P.HypN calU H₀ →
      ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
        (M.l2RepN Cs).HF5 C₀ d' ∧ (M.l2RepN Cs).HW w ∧ (M.l2RepN Cs).RegEnv w ∧
          (M.l2RepN Cs).BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H₀ ∧
          (M.l2RepN Cs).HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H₀ := by
  intro P calU H₀ h5 hN
  obtain ⟨C₀, hC₀⟩ := h5
  obtain ⟨n₀, hn₀⟩ := hC₀.exists
  refine ⟨wN γ', C₀, d, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩, l2RepN_hW hJ.γ'_gt Cs,
    l2RepN_regEnv Cs γ', l2RepN_bddOn Cs _ H₀, l2RepN_HN1on_JH hJ Cs ?_⟩
  exact hN.mono fun n hn u hu η hη => (hn _ hu η hη).1

/-- **`P3RepMatchesL2` for `l2RepN` with the nuisance atoms `nuisAtomsH`** (as `l2RepN_repMatchesL2`). -/
theorem l2RepN_repMatchesL2H {Cs : ℝ} (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N) (U : Set (P3Vec q))
    (H' : Set (P3Vec r)) (nobs : ℕ → ℝ) :
    P3RepMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H' (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)))
      nobs M.toFoldCov.toCovData.toCovData (M.l2RepN Cs) M.sqrtW where
  whitens := l2RepN_whitens Cs
  η₀_eq := rfl
  η₀_M := rfl
  deriv := M.toFoldCov.toCovData.toCovData_isDeriv
  sigD_le := fun _ _ _ _ => le_rfl
  hf4 := fun _ => hL.2.1

end P3FoldModelAB

end MLEJets.Bridge
