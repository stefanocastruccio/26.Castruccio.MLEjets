import MLEJets.Bridge.P3AssNJH

/-!
# Assumption (H)(i) on `U × H'` for a density `g` that agrees with the model on `U × H`

`P3AssNJH` states `ass:H`(i) for the model's own `fθ` on `U × H'`, and the model (`P3FoldModelAB`) needs
Assumptions A–B on an open `Θ' ⊇ U × H`, hence at nuisance values outside `H`. The paper (`ass:H`(ii),
`ass:J`(ii)) has Assumptions A–B only for `η ∈ H`. Here (i) is stated for a function `g` (the paper's `f` on
`U × H'`), `C²` with the `η`-derivative bounds on `U × H'`, which agrees with the model's `fθ`, `dθ` on `U × H`
(`agree_f`, `agree_d`); the model itself may differ from `g` outside `U × H` (`P3FoldModelABH.toAB` reads `f` at
`(ϑ, ηH η)`). The region of (N) is `NRegionH U H` (`η ∈ H`).

* `P3AssNJHg`, `P3AssNJH.toG` (`g = fθ`);
* `nRegionH_of_mem_G`;
* `l2RepN_HN1on_JHg`: (N) first order on `𝒰ₙ × H₀` (termwise `η`-differentiation of the folded `g` on the open
  `H' ∩ B(e,1)`, then `g = fθ` on `H₀ ⊆ H`);
* `l2RepN_nuis_JHg`: `P3AllMatchesL2.nuis` for `l2RepN`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Assumption (H) (`ass:H`) with Assumptions A–B only on `U × H`**: (i) for `g` on `U × H'` (`H'` open convex,
`U` open convex, `ϑ₀ ∈ U`): `g > 0`, `C²` in `(ϑ,η)`, `gd = ∂_{ϑ_a}g`, `η`-derivatives `dηfJ`, `dηdJ` of `g`, `gd` with
`‖∂_ηg‖ ≤ C_Nw_{γ'}g`, `‖∂_η∂_ag‖ ≤ C_Nw_{γ'}w_ag`; (ii) `U × H ⊆ Θ'` (Assumptions A–B of the model there),
`H ⊆ H'` compact, `η₀ ∈ H`; `g = fθ`, `gd = dθ` on `U × H`. -/
structure P3AssNJHg (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H H' : Set (P3Vec r)) (γ' CN : ℝ)
    (g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ) (gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ)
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
  pos : ∀ θ ∈ U, ∀ e ∈ H', ∀ ω, 0 < g (θ, e) ω
  C2 : ∀ ω, ContDiffOn ℝ 2 (fun p : P3Vec q × P3Vec r => g p ω) (U ×ˢ H')
  hasDeriv_a : ∀ θ ∈ U, ∀ e ∈ H', ∀ a ω, HasDerivAt
    (fun τ : ℝ => g ((θ, e) + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ω) (gd (θ, e) a ω) 0
  hasDeriv_fJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ ω, HasFDerivAt (fun e' => g (θ, e') ω) (dηfJ (θ, e) ω) e
  hasDeriv_dJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ a ω, HasFDerivAt (fun e' => gd (θ, e') a ω) (dηdJ (θ, e) a ω) e
  bd_fJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ ω, ‖dηfJ (θ, e) ω‖ ≤
    CN * (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * g (θ, e) ω
  bd_dJ : ∀ θ ∈ U, ∀ e ∈ H', ∀ a ω, ‖dηdJ (θ, e) a ω‖ ≤
    CN * ((1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') *
      (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-M.γ a)) * g (θ, e) ω
  AB : ∀ θ ∈ U, ∀ e ∈ H, (θ, e) ∈ M.Θ'
  agree_f : ∀ θ ∈ U, ∀ e ∈ H, g (θ, e) = M.fθ (θ, e)
  agree_d : ∀ θ ∈ U, ∀ e ∈ H, gd (θ, e) = M.dθ (θ, e)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The model's own form (`g = fθ`) is a special case. -/
theorem P3AssNJH.toG (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) : P3AssNJHg M U H H' γ' CN M.fθ M.dθ dηfJ dηdJ :=
  { hJ with agree_f := fun _ _ _ _ => rfl, agree_d := fun _ _ _ _ => rfl }

/-- On `U × H`, Assumption (H)(ii) puts the point in the region of (N) (with `η ∈ H`). -/
lemma nRegionH_of_mem_G (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) {n : ℕ} {u : Fin q → ℝ}
    (hu : WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u) ∈ U) {e : P3Vec r} (he : e ∈ H) : M.NRegionH U H n u e :=
  ⟨⟨hu, he, hJ.AB _ hu e he⟩, hJ.AB _ hJ.ϑ0_mem e he⟩

/-- **(N), first order, on `𝒰ₙ × H₀`, (H)(i) for `g`** (proof of `l2RepN_HN1on_JH` with `g` in place of `fθ` on
`H' ∩ B(e,1)`; `g = fθ` on `H₀ ⊆ H`). -/
theorem l2RepN_HN1on_JHg (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)}
    {H₀ : Set (P3Vec r)} (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H n u η) :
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
  have hR : ∀ e ∈ H₀, M.NRegion U H n u e := fun e he => (hn u hu e he).1
  have hR0 : ∀ e ∈ H₀, (M.ϑ0, e) ∈ M.Θ' := fun e he => (hn u hu e he).2
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hZ : 0 < Z := (fold_ratio_bounds hcS hbase.1 hbase.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).1
  have hρ : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
  -- termwise differentiation in `η` at `e ∈ H`
  have key : ∀ e ∈ H₀, ∃ L : P3Vec r →L[ℝ] ℝ,
      HasFDerivAt (fun v => foldSum (M.h n) (g (θ, v)) ω) L e ∧
        ∀ w, L w = foldSum (M.h n) (fun ξ => dηfJ (θ, e) ξ w) ω := by
    intro e he
    obtain ⟨hθ, heH, hmem⟩ := hR e he
    have heH' := hJ.H_sub heH
    set S := H' ∩ Metric.ball e 1
    have hSo : IsOpen S := hJ.isOpen.inter Metric.isOpen_ball
    have hSc : Convex ℝ S := hJ.convex.inter (convex_ball e 1)
    have heS : e ∈ S := ⟨heH', Metric.mem_ball_self one_pos⟩
    have hpe := M.sup_bounds hmem
    rw [← hJ.agree_f θ hθ e heH] at hpe
    have hgrow : ∀ t ∈ S, ∀ ξ, g (θ, t) ξ ≤ g (θ, e) ξ * exp CN := fun t ht ξ => by
      have h1 := le_mul_exp_of_norm_fderiv_le_mul (g := fun t => g (θ, t) ξ) (g' := fun t => dηfJ (θ, t) ξ)
        (K := CN) hSc (fun t ht => hJ.pos θ hθ t ht.1 ξ) (fun t ht => hJ.hasDeriv_fJ θ hθ t ht.1 ξ)
        (fun t ht => (hJ.bd_fJ θ hθ t ht.1 ξ).trans (by
          have := hJ.pos θ hθ t ht.1 ξ
          have := heu ξ
          nlinarith [mul_le_mul_of_nonneg_left (heu ξ) hCN])) heS ht
      refine h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hJ.pos θ hθ e heH' ξ).le)
      have hd : ‖t - e‖ < 1 := by rw [← dist_eq_norm]; exact ht.2
      nlinarith [norm_nonneg (t - e)]
    have hB0 : 0 ≤ M.C * (1 + CN * exp CN) := mul_nonneg hC0 (by positivity)
    exact hasFDerivAt_foldSum_param_of_preconnected (G := fun t => g (θ, t)) (G' := fun t => dηfJ (θ, t))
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
        calc CN * (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') * g (θ, t) ξ
            ≤ CN * 1 * (g (θ, e) ξ * exp CN) :=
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
      rw [l2RepN_r, ptS_eta (hR0 v hv) (hR v hv).2.2, div_eq_mul_inv, ← hJ.agree_f θ (hR v hv).1 v (hR v hv).2.1]
    · show R.r n u e x = _
      rw [l2RepN_r, ptS_eta (hR0 e he) (hR e he).2.2, div_eq_mul_inv, ← hJ.agree_f θ (hR e he).1 e (hR e he).2.1]
  · obtain ⟨hθ, heH, hmem⟩ := hR e he
    have heH' := hJ.H_sub heH
    have hpe := M.sup_bounds hmem
    rw [← hJ.agree_f θ hθ e heH] at hpe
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
              g (θ, e) ξ * ‖w‖ := mul_le_mul_of_nonneg_right this (norm_nonneg w)
          _ ≤ CN * wEnv γ' ξ * g (θ, e) ξ * ‖w‖ := by gcongr
          _ = CN * ‖w‖ * wEnv γ' ξ * g (θ, e) ξ := by ring) ω
    refine hv.trans (le_of_eq ?_)
    unfold KN; ring

/-- **`P3AllMatchesL2.nuis` for `l2RepN`, (H)(i) for `g`, region `NRegionH U H`**. -/
theorem l2RepN_nuis_JHg (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (Cs : ℝ) (A : P3Atoms q r M.N)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d Sig))
    ∀ (calU : ℕ → Set (P3Vec q)) (H₀ : Set (P3Vec r)), P.HypF5 → P.HypN calU H₀ →
      ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
        (M.l2RepN Cs).HF5 C₀ d' ∧ (M.l2RepN Cs).HW w ∧ (M.l2RepN Cs).RegEnv w ∧
          (M.l2RepN Cs).BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H₀ ∧
          (M.l2RepN Cs).HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H₀ := by
  intro P calU H₀ h5 hN
  obtain ⟨C₀, hC₀⟩ := h5
  obtain ⟨n₀, hn₀⟩ := hC₀.exists
  refine ⟨wN γ', C₀, d, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩, l2RepN_hW hJ.γ'_gt Cs,
    l2RepN_regEnv Cs γ', l2RepN_bddOn Cs _ H₀, l2RepN_HN1on_JHg hJ Cs ?_⟩
  exact hN.mono fun n hn u hu η hη => (hn _ hu η hη).1

end P3FoldModelAB

end MLEJets.Bridge
