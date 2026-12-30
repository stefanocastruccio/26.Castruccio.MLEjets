import MLEJets.W.NlBetaAffNearK
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffModelK
import MLEJets.Bridge.K2r.W_NlBetaAffPartC

/-! Generated (version 51m): the theorems of `W/NlBetaAffNearK.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **(E) on the near region `P2near(4, calU) × {η₀}`** for `affModelK s` (`s ≥ T₀ + 6`, `s + 1 ≥ T₂`). -/
theorem affModelK_hypE_near_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {calU : ℕ → Set (P2Vec (2 + 1))} {T0 T2 : ℝ} (hT0 : T0 + 6 ≤ s) (hT2 : T2 ≤ s + 1)
    (hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq| ≤ T2) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    M.HypE (P2near M 1 L (2 * 2) calU) {η0} := by
  intro M
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set εb := (2 * β0 - (d : ℝ)) / 16
  have hΔ := P.natΔ_pos L K xd σ0sq
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hεb : 0 < εb := by simp only [εb]; linarith
  have hh : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A0 hK hfill
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔ1 : Tendsto (fun n => Δ n 1) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (hΔ n _).le) ?_ (hlog 1)
    filter_upwards [hlogT] with n hn
    have := hΔ n 1
    have e : (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 := rfl
    rw [e]
    nlinarith
  have hsq : Tendsto (fun n => Real.sqrt (Δ n 1)) atTop (𝓝 0) := by simpa using hΔ1.sqrt
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have h8 : Tendsto (fun n => 8 / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hLt.inv_tendsto_atTop.const_mul 8
  have hmax : Tendsto (fun n => max (Real.sqrt (Δ n 1)) (8 / L n)) atTop (𝓝 0) := by
    simpa using hsq.max h8
  have hε0 : ∀ n, 0 ≤ affKap Δ L εb n := fun n => affKap_nonneg Δ L hεb.le n
  filter_upwards [hcalU0, hmax.eventually (gt_mem_nhds hh), (h8.eventually (gt_mem_nhds hεb)),
    hLt.eventually_gt_atTop 0] with n hn hmx h8n hLn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  obtain ⟨hu0, hu2⟩ := hn u hu.1
  have hu1 : |Δ n 1 * u 1| < 2 * 2 / L n := hu.2
  have h48 : 2 * 2 / L n ≤ 8 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
  have hκ : 2 * 2 / L n ≤ affKap Δ L εb n := le_min (h48.trans (le_max_right _ _)) (h48.trans h8n.le)
  have hκh : affKap Δ L εb n < Wq.h := (min_le_left _ _).trans_lt hmx
  have hb1 : |2 * L n * Δ n 1 * u 1| ≤ 8 := by
    have e : |2 * L n * Δ n 1 * u 1| = 2 * L n * |Δ n 1 * u 1| := by
      rw [mul_assoc (2 * L n), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * L n)]
    rw [e]
    have := (lt_div_iff₀ hLn).1 hu1
    nlinarith
  have huK : (u.ofLp : Fin (2 + 1) → ℝ) ∈ affUK L Δ σ0sq s (affKap Δ L εb) n := by
    refine ⟨?_, hu1.le.trans hκ, ?_⟩
    · show |Δ n 0 * u 0| + |2 * L n * Δ n 1 * u 1| ≤ s + 2
      linarith
    · show |Δ n 2 / σ0sq * u 2| ≤ s + 1
      have e : Δ n 2 / σ0sq * u 2 = Δ n 2 * u 2 / σ0sq := by ring
      rw [e]; linarith
  intro z
  obtain ⟨h1, h2, h3, h4⟩ := affRep_V2K a ha hdm hmβ Wq τ0 η0 s hs L K xd Δ hΔ σ0sq hσ
    (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z)) (affKap Δ L εb) hε0 n hκh
    u.ofLp huK z
  refine ⟨h1, h2, h3, fun b c => (h4 b c).trans ?_⟩
  have hX := mul_nonneg (hΔ n b).le (affEnv_nonneg a η0 L σ0sq hσ _ hε0 n b z)
  have hY := mul_nonneg (hΔ n c).le (affEnv_nonneg a η0 L σ0sq hσ _ hε0 n c z)
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  show Real.exp s * ((Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z) *
      (Δ n c * affEnv a η0 L σ0sq (affKap Δ L εb) n c z)) ≤
    (Real.exp s * (Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z)) *
      (Real.exp s * (Δ n c * affEnv a η0 L σ0sq (affKap Δ L εb) n c z))
  have hXY := mul_nonneg hX hY
  have h0 : 0 ≤ Real.exp s * ((Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z) *
      (Δ n c * affEnv a η0 L σ0sq (affKap Δ L εb) n c z)) := mul_nonneg (Real.exp_pos _).le hXY
  calc Real.exp s * ((Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z) *
        (Δ n c * affEnv a η0 L σ0sq (affKap Δ L εb) n c z))
      = Real.exp s * ((Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z) *
        (Δ n c * affEnv a η0 L σ0sq (affKap Δ L εb) n c z)) * 1 := (mul_one _).symm
    _ ≤ Real.exp s * ((Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z) *
        (Δ n c * affEnv a η0 L σ0sq (affKap Δ L εb) n c z)) * Real.exp s := mul_le_mul_of_nonneg_left hes h0
    _ = _ := by ring

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The near-region hypothesis at `C₀ = 2` for `affModelK s`** (`P2HypNlBetaNear2` on `H = {η₀}`, `iβ = 1`,
`Lh = L`): (F1) (`affModelK_hypF1_near`), (E) (`affModelK_hypE_near`), (N) (`affFamily_nuis`), (F2)–(F5), (B)
(`affFamilyK_hypNlBetaLocal_nat`) and (P) (`hypP_near`) are proved; (K) on `P2near(2, U)` is the input `hKid`. -/
theorem affFamilyK_hypNlBetaNear2_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {U calU : ℕ → Set (P2Vec (2 + 1))}
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n)
    {T0 T2 : ℝ} (hT0 : T0 + 6 ≤ s) (hT2 : T2 ≤ s + 1)
    (hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq| ≤ T2)
    (hKid : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).HypK
        (P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U)) :
    P2HypNlBetaNear2 Ds (fun n => (K n : ℝ)) 1 L U calU {η0} := by
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  refine Ds.hypNlBetaNear2_singleton (fun n => (K n : ℝ)) 1
    (affFamilyK_hypNlBetaLocal_nat_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn
      w Cn hw hCn Ds hCm hmenv) hLpos hΔL hconv hcalU hU hcub fun hb hdes => ⟨?_, ?_, ?_, hKid hb hdes⟩
  · exact affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn hcalU0
  · exact affModelK_hypE_near_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hT0 hT2
      hcalU0
  · refine Eventually.of_forall fun n u hu η hη => ?_
    rw [Set.mem_singleton_iff.1 hη]
    exact affFamily_nuis a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ hdlt.le A0 w Cn hw hCn n u

end MLEJets.NlBetaW
end
