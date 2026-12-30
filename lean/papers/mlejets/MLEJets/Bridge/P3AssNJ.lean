import MLEJets.Bridge.P3L2RepNSide
import MLEJets.Bridge.P3L2NuisLink
import GaussianLean.Elementary.LogLipBound

/-!
# Assumption (H) on `U × H'` (joint form) and (N), (E) on `𝒰ₙ × H` for `l2RepN`

`P3AssN` transcribes Assumption (H)(i) only on the slice `{ϑ₀} × H'`. The paper (`supp/part3.tex`, `ass:H`) states it
on `U × H'`:

> There is `γ' > d/2` such that, on `U × H'` (`U = Θ'` when the smoothness is known) and for all `ω`:
> (i) `log f_{ϑ,η}(ω)` is `C²` in `(ϑ,η)`, with `|∂_η log f_{ϑ,η}| ≤ C w_{γ'}` and `|∂_η∂_{ϑ_a} log f_{ϑ,η}| ≤ C w_{γ'} w_a`
> for every jet coordinate `a`;
> (ii) for every `η ∈ H`, the model `ϑ ↦ f_{ϑ,η}` satisfies Assumptions A–B (smoothness known) [...] with constants
> that do not depend on `η`.

with `H'` open convex containing a compact `H ∋ η₀`, and `Θ'` (of Assumptions A–B, `supp/part3.tex` l. 30) an open
convex neighbourhood of `Θ`.

* `P3AssNJ`: `P3AssN` plus the joint part of (i) on `U × H'` and (ii) for `η ∈ H`;
* `l2RepN_HN1on_J`: **`HN1on w' 𝒰 H`** for `l2RepN` whenever `ϑ₀ + Δₙu ∈ U` on `𝒰ₙ` (eventually);
* `l2RepN_HE_J`: **`HE 𝒰 H`** for `l2RepN` (Assumption B with the `C²` clause, (ii)).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Assumption (H) (`ass:H`), joint form, smoothness known** (`supp/part3.tex`, `ass:H`): on top of `P3AssN` (the
slice `{ϑ₀} × H'`), with `U` (the paper's `Θ'` for the jet, open convex, `ϑ₀ ∈ U`) and a compact `H ⊆ H'`, `η₀ ∈ H`:

(i) on `U × H'`: "`log f_{ϑ,η}(ω)` is `C²` in `(ϑ,η)`" — `f > 0` there (`pos`) and `(ϑ,η) ↦ f_{ϑ,η}(ω)` is `C²`
(`C2`); `dθ` is `∂_{ϑ_a}f` there (`hasDeriv_a`, a naming of the partial derivative, as `P3FoldModelAB.hdiff` on `Θ'`);
`dηfJ`, `dηdJ` are the `η`-derivatives of `f` and of `∂_{ϑ_a}f` (`hasDeriv_fJ`, `hasDeriv_dJ`), with
"`|∂_η log f| ≤ Cw_{γ'}`, `|∂_η∂_{ϑ_a} log f| ≤ Cw_{γ'}w_a`" in the multiplied-out form of `P3AssN`
(`‖∂_ηf‖ ≤ C_N w_{γ'} f`, `‖∂_η∂_af‖ ≤ C_N w_{γ'}w_a f`; equivalent under (B1), Euclidean weights);

(ii) "for every `η ∈ H`, the model `ϑ ↦ f_{ϑ,η}` satisfies Assumptions A–B [on the paper's `Θ'` = `U`] with constants
that do not depend on `η`": `U × H ⊆ M.Θ'`, the set on which the model carries A–B (`M.hAB`) with fixed constants
(`AB`). -/
structure P3AssNJ (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H H' : Set (P3Vec r)) (γ' CN : ℝ)
    (dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) (dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) : Prop
    extends P3AssN M H' γ' CN dηf dηd where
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

/-- The pointwise region of (N): `ϑ₀ + Δₙu ∈ U`, `η ∈ H'` and `(ϑ₀ + Δₙu, η) ∈ Θ'` (Assumptions A–B hold there). -/
def NRegion (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H' : Set (P3Vec r)) (n : ℕ) (u : Fin q → ℝ)
    (η : P3Vec r) : Prop :=
  WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u) ∈ U ∧ η ∈ H' ∧ (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), η) ∈ M.Θ'

/-- On `U × H`, Assumption (H)(ii) puts the point in the region of (N). -/
lemma nRegion_of_mem (hJ : P3AssNJ M U H H' γ' CN dηf dηd dηfJ dηdJ) {n : ℕ} {u : Fin q → ℝ}
    (hu : WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u) ∈ U) {e : P3Vec r} (he : e ∈ H) : M.NRegion U H' n u e :=
  ⟨hu, hJ.H_sub he, hJ.AB _ hu e he⟩

/-- `ptS n u η = (ϑ₀ + Δₙu, η)` in the region of (N). -/
lemma ptS_J (hJ : P3AssNJ M U H H' γ' CN dηf dηd dηfJ dηdJ) {n : ℕ} {u : Fin q → ℝ} {e : P3Vec r}
    (h : M.NRegion U H' n u e) :
    M.ptS n (WithLp.toLp 2 u) e = (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), e) :=
  ptS_eta (hJ.slice e h.2.1) h.2.2

/-- **(E) on `𝒰ₙ × H`** for `l2RepN C_s` (`C_s ≥ max(C_b,1)`) when `ϑ₀ + Δₙu ∈ U` on `𝒰ₙ`: Assumption B with the
`C²` clause holds at `(ϑ₀ + Δₙu, η) ∈ U × H ⊆ Θ'` (Assumption (H)(ii)). -/
theorem l2RepN_HE_J (hB : M.AssBC2) (hJ : P3AssNJ M U H H' γ' CN dηf dηd dηfJ dηdJ) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegion U H' n u η) :
    (M.l2RepN Cs).HE 𝒰 H₀ :=
  h𝒰.mono fun _ hn u hu η hη => l2RepN_ept hB hCs (hJ.slice η (hn u hu η hη).2.1) (hn u hu η hη).2.2

/-- **(N), first order, on `𝒰ₙ × H`** for `l2RepN C_s` (any `C_s`), when `ϑ₀ + Δₙu ∈ U` on `𝒰ₙ`: at `θ = ϑ₀ + Δₙu`,
`r_{u,e} = f_{θ,e,h}/f_{0,h} - 1` for `e ∈ H`; on `S = H' ∩ B(e,1)` the bound `‖∂_ηf‖ ≤ C_N f` gives
`f_{θ,t} ≤ e^{C_N} f_{θ,e}` (`le_mul_exp_of_norm_fderiv_le_mul`), so the folding is differentiated termwise in `η`
(`hasFDerivAt_foldSum_param_of_preconnected`) and `fold_value_div_le` gives `‖∂_ηr‖ ≤ C_NC₁/c'·m_{γ'} = C_NC₁/c'·w'(ρ)`. -/
theorem l2RepN_HN1on_J (hJ : P3AssNJ M U H H' γ' CN dηf dηd dηfJ dηdJ) (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)}
    {H₀ : Set (P3Vec r)} (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegion U H' n u η) :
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
  have hR : ∀ e ∈ H₀, M.NRegion U H' n u e := hn u hu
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
      rw [l2RepN_r, M.ptS_J hJ (hR v hv), div_eq_mul_inv]
    · show R.r n u e x = _
      rw [l2RepN_r, M.ptS_J hJ (hR e he), div_eq_mul_inv]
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

/-- **The nuisance atoms read as the region of (N)**: `nuis1`, `nuis2` at `(n,u,η)` say that `(ϑ₀ + Δₙu, η)` lies in
`U × H'` and in `Θ'`, where Assumption (H)(i) and Assumptions A–B give (N) (`l2RepN_HN1on_J`); the other atoms are
those of `A`. -/
noncomputable def nuisAtoms (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H' : Set (P3Vec r))
    (A : P3Atoms q r M.N) : P3Atoms q r M.N :=
  { A with
    nuis1 := fun n u η => M.NRegion U H' n u.ofLp η
    nuis2 := fun n u η => M.NRegion U H' n u.ofLp η }

/-- **`P3AllMatchesL2.nuis` for `l2RepN`** (FinRep fix, (1d)): on the concrete model whose local atoms are read on
`R = l2RepN C_s` (`withL2Local`, dimension `d` of (F5)) and whose nuisance atoms are the region of (N) (`nuisAtoms`),
the skeleton's (F5) and (N) on `calU × H` give (F5), `HW`, `RegEnv`, `BddOn` and `HN1on` for `R` on `calU × H`,
with `w'(t) = (1+|t|)^{-γ'}` (Assumption (H), joint form). -/
theorem l2RepN_nuis_J (hJ : P3AssNJ M U H H' γ' CN dηf dηd dηfJ dηdJ) (Cs : ℝ) (A : P3Atoms q r M.N)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.nuisAtoms U H' (A.withL2Local (M.l2RepN Cs) d Sig))
    ∀ (calU : ℕ → Set (P3Vec q)) (H₀ : Set (P3Vec r)), P.HypF5 → P.HypN calU H₀ →
      ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ),
        (M.l2RepN Cs).HF5 C₀ d' ∧ (M.l2RepN Cs).HW w ∧ (M.l2RepN Cs).RegEnv w ∧
          (M.l2RepN Cs).BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H₀ ∧
          (M.l2RepN Cs).HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H₀ := by
  intro P calU H₀ h5 hN
  obtain ⟨C₀, hC₀⟩ := h5
  obtain ⟨n₀, hn₀⟩ := hC₀.exists
  refine ⟨wN γ', C₀, d, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩, l2RepN_hW hJ.γ'_gt Cs,
    l2RepN_regEnv Cs γ', l2RepN_bddOn Cs _ H₀, l2RepN_HN1on_J hJ Cs ?_⟩
  exact hN.mono fun n hn u hu η hη => (hn _ hu η hη).1

end P3FoldModelAB

end MLEJets.Bridge
