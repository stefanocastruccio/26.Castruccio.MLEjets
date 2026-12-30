import MLEJets.Bridge.NlBetaRemlFar_53r
import MLEJets.Bridge.NlBetaFarHPaper_54b

/-!
# the far-region data of the contrasts over `Θ × S × H`, general family

Paper: `supp/tool_far.tex` (`thm:far-U`(c), the profile term `|D_n| ≤ (r₀/2)log(b/a)`, l.301), `cor:far`(c) with
`H₁ = H` compact.

* `R55b.RemlFarDataH_55b`: `RemlFarData_53r` with the nuisance set `{η₀}` replaced by any `H`;
* **`NlBetaAssH2_53o.contrFarH_55b`**: these data for the contrasts of the general-family covariance `covG_53r` on the
  paper's raw `Θ × S` and the compact `H`: the 54b block data (`blocksEvH_54b`, `hFR2_seqH_54b`) fed to
  `R53f.contr_far_of_P2blocks_53f`; the eigenvalue bracket `σ₀²e^{-κ₀} ≤ Σ ≤ KₙC_b + σ₀²e^{κ₀}` uniformly in `η ∈ H`
  (`twoSided` holds on `Θ' × H'`, `fH_le_54b`); the growth of the level as in 53r.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55b

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.MeanE
open scoped Matrix

/-- **The far-region data of the contrasts** on `(Uₙ ∖ Uₙ^near) × H` in the form of `MeanData.far_U_c_d3`
(`RemlFarData_53r` is the case `H = {η₀}`). -/
def RemlFarDataH_55b {m : ℕ → ℕ} {q r r₀ : ℕ} (Dm : MeanData m q (P2Vec r) r₀) (Uc Unear : ℕ → Set (Fin q → ℝ))
    (H : Set (P2Vec r)) : Prop :=
  ∃ (Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)) (κf an bn : ℕ → ℝ),
    (∀ n, (Uc n \ Unear n) ×ˢ H ⊆ Af n) ∧
    Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κf n / 2)) atTop (𝓝 0) ∧
    (∀ n, 0 < an n) ∧ (∀ n, an n ≤ bn n) ∧
    (∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) ∧
    (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) ∧
    Tendsto (fun n => κf n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop

end MLEJets.Bridge.R55b

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d}
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

set_option maxHeartbeats 8000000 in
/-- **The far-region data of the contrasts over the compact `H`, general family** ( any positive norming `Δ`,
any atoms, any regressors and contrasts), see the module docstring. -/
theorem NlBetaAssH2_53o.contrFarH_55b (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) (hd : 1 ≤ d)
    (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (q + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk) :
    RemlFarDataH_55b Dm (fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n})
      (fun n => {u | WithLp.toLp 2 u ∈
        P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L Δ σ0sq Θ S) n}) H := by
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  subst hDm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hdβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  -- the positive part of `S` lies in `[σ₀²e^{-κ₀}, σ₀²e^{κ₀}]`
  set S' : Set ℝ := S ∩ Ioi 0 with hS'def
  have hS' : S' ∈ 𝓝 σ0sq := inter_mem hS (Ioi_mem_nhds hσ)
  have hSb : ∀ s ∈ S', σ0sq * Real.exp (-κ0) ≤ s ∧ s ≤ σ0sq * Real.exp κ0 := by
    intro s hs
    have hs0 : 0 < s := hs.2
    have hl := abs_le.1 (hSκ s hs.1)
    have hr : 0 < s / σ0sq := div_pos hs0 hσ
    have e1 : s = σ0sq * Real.exp (Real.log (s / σ0sq)) := by
      rw [Real.exp_log hr]; field_simp
    constructor
    · rw [e1]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hl.1])) hσ.le
    · rw [e1]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hl.2) hσ.le
  have hslo : 0 < σ0sq * Real.exp (-κ0) := by positivity
  -- the LPR degree `m` of `lem:nlsparse`(a) and `κ₁` (as in `corFar_c_53h`)
  have hgap : 0 < 1 / (d : ℝ) - 1 / (2 * P.β0) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hd0 hdβ
  obtain ⟨m, hm'⟩ := exists_nat_gt (max ((d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0))) βhi)
  have hm : (d : ℝ) / (2 * P.β0) < (m + 1) * (1 / d - 1 / (2 * P.β0)) := by
    have h1 : (d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0)) < m + 1 := by
      linarith [le_max_left ((d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0))) βhi]
    rwa [div_lt_iff₀ hgap] at h1
  have hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d := by
    linarith [le_max_right ((d : ℝ) / (2 * P.β0) / (1 / d - 1 / (2 * P.β0))) βhi]
  set κ₁ : ℝ := 1 / P.β0
  have hκ₁ : 1 < 2 * P.β0 * κ₁ := by simp only [κ₁]; field_simp; norm_num
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  obtain ⟨c0, hc0⟩ := hD₂
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  have hrr : 0 < ε / 4 := by positivity
  have hDc : Metric.closedBall c0 (2 * (ε / 4)) ⊆ D₂ := fun y hy =>
    interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hy))
  obtain ⟨χ, hχ, hne, h1, hsupp, hχK⟩ := exists_taper_ball_cube c0 hrr
  have hLχ : (0 : ℝ) < 2 * (ε / 4) := by positivity
  set Lχ : ℝ := 2 * (ε / 4)
  have hsp : ∀ᶠ n in atTop, 0 < 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ∧
      2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ≤ 4 * Real.pi / Lχ * L n := by
    filter_upwards [hLt.eventually (eventually_ge_atTop 1)] with n hn
    have hc0' : (0 : ℝ) < ((⌈L n⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈L n⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hc1 : ((⌈L n⌉₊ : ℕ) : ℝ) ≤ 2 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L n by linarith)
      linarith
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hLχ]
    nlinarith [Real.pi_pos]
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hK1
    have : max (K n : ℝ) 1 = K n := max_eq_left (by exact_mod_cast hK1)
    rw [this] at hn; exact hn
  -- the far set
  set M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn with hMdef
  set far := P2far M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) H with hfardef
  have hfar : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ P.AfGH_54b L Δ σ0sq Θ S' H n := by
    rintro n p ⟨hU, hβ, hη⟩
    obtain ⟨hU1, hU2⟩ := hU
    refine ⟨hη, ?_, ⟨?_, ?_⟩, hβ⟩
    · rw [rawG_init_53h, P.cpt_toLp_52m]; exact hU1
    · rw [rawG_last_53h]
      convert hU2 using 3
      simp only [nc]
      ring
    · rw [rawG_last_53h]; exact Set.mem_Ioi.2 (by positivity)
  have hPS : ∀ n, ∀ p ∈ (fun θ : (Fin (q + 1) → ℝ) × P2Vec r => P.rawH_54b L Δ σ0sq n θ) ''
      P.AfGH_54b L Δ σ0sq Θ S' H n,
      Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) ∧
        jH_54b p (Fin.last q) ≤ σ0sq * Real.exp κ0 := by
    rintro n _ ⟨θ, hθ, rfl⟩
    rw [jH_rawH_54b, eH_rawH_54b]
    exact ⟨h.base.sub hθ.2.1, hN.sub hθ.1, (hθ.2.2.1.2 : (0 : ℝ) < _).le, (hSb _ hθ.2.2.1).2⟩
  have hFR2 := h.base.hFR2_seqH_54b hd L K xd Δ hΔ σ0sq hσ hL hK hCh hfill' (by positivity) hPS hκ₁ hχ hne _ hLχ h1
    hsupp c0 hrr hχK hDc m hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd)
  have hblocks := h.blocksEvH_54b hd L K xd Δ hΔ σ0sq hσ hL hK hslo hSb far hfar
    (h.base.far_nonemptyH_54b L hLt Δ hΔ σ0sq hS') hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  set Dm := meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk with hDmdef
  obtain ⟨κf, Af, cκ, pκ, hcκ, hAf, hκlow, hDf⟩ := R53f.contr_far_of_P2blocks_53f hblocks Dm
    (fun _ _ _ => rfl) rfl hLt hd hdβ (affK_hN hβ0 L K hL hK)
  -- the eigenvalue bracket
  have hβlo : (d : ℝ) < 2 * βlo := h.base.βlo_gt
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (1 + ‖ω‖) ^ (-(2 * βlo)) with hg
  have hgi : Integrable g := integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  set Cb : ℝ := C * ∫ ω, g ω with hCb
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hCb0 : 0 ≤ Cb := mul_nonneg hC0 (integral_nonneg fun ω => by positivity)
  set shi : ℝ := σ0sq * Real.exp κ0 with hshi
  set slo : ℝ := σ0sq * Real.exp (-κ0) with hslodef
  have hslshi : slo ≤ shi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hσ.le
  have hsig0 : slo ≤ σ0sq ∧ σ0sq ≤ shi := by
    constructor
    · calc slo = σ0sq * Real.exp (-κ0) := rfl
        _ ≤ σ0sq * 1 := mul_le_mul_of_nonneg_left (by rw [Real.exp_le_one_iff]; linarith) hσ.le
        _ = σ0sq := mul_one _
    · calc σ0sq = σ0sq * 1 := (mul_one _).symm
        _ ≤ shi := mul_le_mul_of_nonneg_left (Real.one_le_exp hκ0) hσ.le
  have hbr : ∀ n (u : Fin (q + 1) → ℝ) (η : P2Vec r), η ∈ H → P.cpt L Δ n (WithLp.toLp 2 u) ∈ Θ →
      slo ≤ σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) →
      σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) ≤ shi →
      ∀ x : Fin (K n) → ℝ, slo * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n u η *ᵥ x ∧
        x ⬝ᵥ Dm.C.Sig n u η *ᵥ x ≤ ((K n : ℝ) * Cb + shi) * (x ⬝ᵥ x) := by
    intro n u η hη hu hlo hhi x
    have hSig : Dm.C.Sig n u η = specCov volume (xd n) (P.fH_54b (P.rawH_54b L Δ σ0sq n (u, η))) +
        (jH_54b (P.rawH_54b L Δ σ0sq n (u, η)) (Fin.last q)) • 1 :=
      P.noisyCov_Sig_eqH_54b L K xd Δ hΔ σ0sq hσ n (u, η)
    rw [hSig, jH_rawH_54b, rawG_last_53h]
    set s := σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq)
    set f := P.fH_54b (P.rawH_54b L Δ σ0sq n (u, η)) with hf
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (P.fH_pos_54b _ ω).le
    have hdom : ∀ ω, f ω ≤ C * g ω := fun ω =>
      h.base.fH_le_54b _ (by rw [jCLM_apply_54b, jH_rawH_54b, rawG_init_53h]; exact h.base.sub hu)
        (by rw [eCLM_apply_54b, eH_rawH_54b]; exact hN.sub hη) ω
    have hfi : Integrable f := by
      refine (hgi.const_mul C).mono' ?_ (ae_of_all _ fun ω => ?_)
      · exact (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hf0 ω)]; exact hdom ω
    have hq : x ⬝ᵥ ((specCov volume (xd n) f + s • 1) *ᵥ x) =
        x ⬝ᵥ (specCov volume (xd n) f *ᵥ x) + s * (x ⬝ᵥ x) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hq]
    have hpsd := specCov_posSemidef (μ := volume) (xd n) hf0 hfi
    have hS0 : 0 ≤ x ⬝ᵥ (specCov volume (xd n) f *ᵥ x) := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 x
      simpa [star_trivial] using this
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hlo hxx], ?_⟩
    have hI : ∫ ω, f ω ≤ Cb := by
      rw [hCb, ← integral_const_mul]
      exact integral_mono hfi (hgi.const_mul C) hdom
    have hsp := R53f.quad_specCov_le_53f (μ := volume) (xd n) hf0 hfi x
    have hK0 : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg _
    have h1 : (K n : ℝ) * (∫ ω, f ω) * (x ⬝ᵥ x) ≤ (K n : ℝ) * Cb * (x ⬝ᵥ x) := by
      gcongr
    have h2 : s * (x ⬝ᵥ x) ≤ shi * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hhi hxx
    nlinarith
  refine ⟨fun n => ((fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n}) n \
      (fun n => {u | WithLp.toLp 2 u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n}) n)
      ×ˢ H,
    κf, fun _ => slo, fun n => (K n : ℝ) * Cb + shi, fun n => subset_rfl, ?_, fun _ => hslo, fun n => ?_, ?_, ?_, ?_⟩
  · -- the far bound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDf (fun _ => bot_le) fun n => ?_
    refine R53f.farDensProb_mono_53f _ n ?_ _
    rintro ⟨u, η⟩ ⟨⟨hu, hun⟩, hη⟩
    have hfar' : (WithLp.toLp 2 u, η) ∈ far n := by
      refine ⟨hu, ?_, hη⟩
      by_contra hlt
      exact hun ⟨hu, not_le.1 hlt⟩
    exact hAf n _ hfar'
  · have : (0 : ℝ) ≤ (K n : ℝ) * Cb := mul_nonneg (Nat.cast_nonneg _) hCb0
    show slo ≤ (K n : ℝ) * Cb + shi
    linarith
  · rintro n ⟨u, η⟩ ⟨⟨hu, -⟩, hη⟩ x
    obtain ⟨hu1, hu2⟩ := hu
    have hs : σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) ∈ S' := by
      refine ⟨?_, Set.mem_Ioi.2 (by positivity)⟩
      convert hu2 using 3
      simp only [nc]
      ring
    have hc : P.cpt L Δ n (WithLp.toLp 2 u) ∈ Θ := by rw [P.cpt_toLp_52m]; exact hu1
    exact hbr n u η hη hc (hSb _ hs).1 (hSb _ hs).2 x
  · intro n x
    have hc : P.cpt L Δ n (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ)) ∈ Θ := by
      have e : P.cpt L Δ n (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ)) = P.ϑ0 := P.cpt_zero L Δ n
      rw [e]; exact interior_subset h.base.mem_int
    have e0 : σ0sq * Real.exp (Δ n (Fin.last q) * (0 : Fin (q + 1) → ℝ) (Fin.last q) / σ0sq) = σ0sq := by simp
    exact hbr n 0 P.η0 h.base.η0mem hc (by rw [e0]; exact hsig0.1) (by rw [e0]; exact hsig0.2) x
  · -- the growth of the level
    have hg' : ∀ᶠ n in atTop, (r₀ / 2 : ℝ) * Real.log (((K n : ℝ) * Cb + shi) / slo) ≤
        (r₀ / 2 : ℝ) * Real.log ((Cb + shi) / slo) + (r₀ / 2 * (2 * P.β0)) * L n := by
      filter_upwards [affK_hN hβ0 L K hL hK, hK.eventually_ge_atTop 1] with n hN hK1
      have hK1' : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
      have hshi0 : 0 ≤ shi := hslo.le.trans hslshi
      have hpos : 0 < ((K n : ℝ) * Cb + shi) / slo := by
        have : 0 < (K n : ℝ) * Cb + shi := by
          have := mul_nonneg (Nat.cast_nonneg (K n)) hCb0; linarith
        positivity
      have hle : ((K n : ℝ) * Cb + shi) / slo ≤ (K n : ℝ) * ((Cb + shi) / slo) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hslo]; nlinarith
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_mul (by positivity) (by
        have : 0 < Cb + shi := by linarith
        positivity)] at hlog
      have hlK : Real.log (K n : ℝ) = 2 * P.β0 * L n := by rw [hN, Real.log_exp]
      rw [hlK] at hlog
      have hr : (0 : ℝ) ≤ r₀ / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlog hr]
    exact R53f.growth_53f hLt hcκ hd0 hκlow hg'

end NlBetaFamily

end MLEJets.NlBeta
