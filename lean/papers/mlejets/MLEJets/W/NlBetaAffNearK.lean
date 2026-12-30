import MLEJets.NlBetaAffNearK
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffModelK
import MLEJets.W.NlBetaAffNearF1
import MLEJets.Bridge.P2NlBetaC2

/-!
# `thm:part2`(c) for the affine-link model with the enlarged envelope: (E) and (F1) on the near region, `C₀ = 2`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`, near region in (c) (l. 594–604) with `C₀ = 2`:
`𝒰ₙ = P2near(4, calU)` (`|β−β₀| < 2C₀/L = 4/L`), `calU` bounded in `τ` and in the noise coordinate (`Θ'` bounded in
raw coordinates, `S'` compact): `|Δ₀u₀| ≤ T₀`, `|Δₑuₑ/σ₀²| ≤ T₂`.

* **`affModelK_hypE_near`**: (E) on `P2near(4, calU) × {η₀}` for `affModelK s`, `s ≥ T₀ + 6`, `s + 1 ≥ T₂`
  (`affRep_V2K`: `e^{gₙ} ≤ e^{T₀+8+κₙ|λ|}` with `|Δ₁u₁| < 4/L ≤ κₙ` eventually);
* **`affModelK_hypF1_near`**: (F1) on `P2near(4, calU) × {η₀}` (`affF1_at` with `c₄ = 8`, `δ = 4/L`, `A = e^{c_A L}`,
  `c_A = 4β₀/(β₀ − d/2)`, so `K·A^{d−s*} = e^{−2β₀L} → 0`);
* **`affFamilyK_nlbeta_c`**: `thm:part2`(c) on `H = H₁ = {η₀}` for `affModelK s` from the regions at `C₀ = 2`
  (`P2Design.nlbeta_c2_singleton`). Remaining named inputs: `thm:lk-main` (`P2LkMain`), `cor:far`(c) at `C₀ = 2`
  (`P2HypCorFarNoise2`), (K) on `P2near(2, U)`, and (P) for `calU`, `U`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The scalar orders of the natural norming used on the near region: `Lₙ → ∞` and `Δₙ₁Lₙ → 0`. -/
lemma affNat_L_tendsto (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) (hβ0 : 0 < β0) : Tendsto L atTop atTop := by
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  refine (Real.tendsto_log_atTop.comp hNT).congr fun n => ?_
  simp only [Function.comp, hL n, Lsc]

/-- **(E) on the near region `P2near(4, calU) × {η₀}`** for `affModelK s` (`s ≥ T₀ + 6`, `s + 1 ≥ T₂`). -/
theorem affModelK_hypE_near (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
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
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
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

/-- `K·A^{d−s*} = e^{−2β₀L}` for `A = e^{c_A L}`, `c_A = 4β₀/(β₀ − d/2)`, `s* = β₀ + d/2`, `L = log K/(2β₀)`. -/
lemma aff_K_mul_A_rpow {d : ℕ} {β0 : ℝ} (hβd : (d : ℝ) < 2 * β0) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * Real.exp (4 * β0 / (β0 - d / 2) * Lsc β0 k) ^ ((d : ℝ) - (β0 + d / 2)) =
      Real.exp (-(2 * β0) * Lsc β0 k) := by
  have hβ : 0 < β0 - d / 2 := by linarith
  have hβ0 : 0 < β0 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hK : (k : ℝ) = Real.exp (2 * β0 * Lsc β0 k) := by
    rw [Lsc_eq, mul_div_cancel₀ _ (by positivity : (2 * β0) ≠ 0), Real.exp_log hkp]
  rw [← Real.exp_mul]
  conv_lhs => rw [hK]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **(F1) on the near region `P2near(4, calU) × {η₀}`** for `affModelK s` (the spectral atoms are those of
`affAtomsNat`; `affF1_at` with `c₄ = 8`, `δ = 4/L`, `A = e^{c_A L}`, `ε = 1/2`). -/
theorem affModelK_hypF1_near (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {calU : ℕ → Set (P2Vec (2 + 1))} {T0 T2 : ℝ}
    (hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq| ≤ T2) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    M.HypF1 (P2near M 1 L (2 * 2) calU) {η0} := by
  intro M
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hβd : 0 < β0 - d / 2 := by linarith
  have hh : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  have hb4 : 0 < (2 * β0 - d) / 4 := by linarith
  set cA := 4 * β0 / (β0 - d / 2)
  have hcA : 0 < cA := by positivity
  set a0 := a η0
  have ha0 : 0 < a0 := ha η0
  set G := T0 + 8 + 4 * (|Real.log a0| + |Real.log (a0 + 1)|) + 8 * cA
  set G' := max G T2
  set Cst := 2 / σ0sq * (Real.exp τ0 * (2 + Real.exp (T0 + 8)) *
    ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / ((β0 + d / 2) - d)))
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have h4 : Tendsto (fun n => 4 / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hLt.inv_tendsto_atTop.const_mul 4
  have hexp : Tendsto (fun n => Cst * Real.exp (-(2 * β0) * L n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => -(2 * β0) * L n) atTop atBot :=
      hLt.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul Cst
  refine ⟨Real.exp (-G') * (1 - 1 / 2), max (Real.exp G' + 1 / 2)
    (max (Real.exp G' - 1) (1 - Real.exp (-G')) + 1 / 2), by positivity, ?_⟩
  filter_upwards [hcalU0, hLt.eventually_ge_atTop 1, h4.eventually (gt_mem_nhds hh),
    h4.eventually (gt_mem_nhds hb4), hexp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hK.eventually_gt_atTop 0] with n hn hL1 hδh hδβ hεn hKn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  obtain ⟨hu0, hu2⟩ := hn u hu.1
  have hLn : 0 < L n := by linarith
  have hu1 : |Δ n 1 * u 1| < 2 * 2 / L n := hu.2
  have e4 : (2 * 2 : ℝ) / L n = 4 / L n := by norm_num
  rw [e4] at hu1
  have hb1 : |2 * L n * (Δ n 1 * u 1)| ≤ 8 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * L n)]
    have := (lt_div_iff₀ hLn).1 hu1
    nlinarith
  set A := Real.exp (cA * L n)
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hA0 : 0 < A := by positivity
  -- `|log(a₀ + A²)| ≤ |log(a₀+1)| + 2c_A L`
  have hlogA : |Real.log (a0 + A ^ 2)| ≤ |Real.log (a0 + 1)| + 2 * cA * L n := by
    have h1 : 1 ≤ a0 + A ^ 2 := by nlinarith
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
    have h2 : a0 + A ^ 2 ≤ (a0 + 1) * A ^ 2 := by
      have := mul_le_mul_of_nonneg_left hA2 ha0.le
      linarith
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    calc Real.log (a0 + A ^ 2) ≤ Real.log ((a0 + 1) * A ^ 2) := Real.log_le_log (by linarith) h2
      _ = Real.log (a0 + 1) + 2 * (cA * L n) := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_exp]; norm_num
      _ ≤ |Real.log (a0 + 1)| + 2 * cA * L n := by linarith [le_abs_self (Real.log (a0 + 1))]
  have hG : T0 + 8 + 4 / L n * (|Real.log a0| + |Real.log (a0 + A ^ 2)|) ≤ G := by
    have hq : 4 / L n ≤ 4 := by rw [div_le_iff₀ hLn]; linarith
    have hS0 : 0 ≤ |Real.log a0| + |Real.log (a0 + 1)| := by positivity
    have hq0 : 0 ≤ 4 / L n := by positivity
    calc T0 + 8 + 4 / L n * (|Real.log a0| + |Real.log (a0 + A ^ 2)|)
        ≤ T0 + 8 + 4 / L n * (|Real.log a0| + (|Real.log (a0 + 1)| + 2 * cA * L n)) := by gcongr
      _ = T0 + 8 + 4 / L n * (|Real.log a0| + |Real.log (a0 + 1)|) + 8 * cA := by field_simp; ring
      _ ≤ T0 + 8 + 4 * (|Real.log a0| + |Real.log (a0 + 1)|) + 8 * cA := by gcongr
  have hε : 2 * ((K n : ℝ) / σ0sq) * (Real.exp τ0 * (2 + Real.exp (T0 + 8)) *
      (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (A ^ ((d : ℝ) - (β0 + d / 2)) / ((β0 + d / 2) - d)))) ≤ 1 / 2 := by
    have hKA := aff_K_mul_A_rpow hdlt (K n) hKn
    rw [← hL n] at hKA
    have e : 2 * ((K n : ℝ) / σ0sq) * (Real.exp τ0 * (2 + Real.exp (T0 + 8)) *
      (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (A ^ ((d : ℝ) - (β0 + d / 2)) / ((β0 + d / 2) - d)))) =
        Cst * ((K n : ℝ) * A ^ ((d : ℝ) - (β0 + d / 2))) := by
      simp only [Cst]; ring
    rw [e, hKA]
    exact hεn.le
  have hF := affF1_at a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ A0 w Cn n hKn u (A := A) (T0 := T0) (T2 := T2)
    (c4 := 8) (δ := 4 / L n) (G := G) (ε := 1 / 2) hA hu0 hb1 hu1.le hδh.le hδβ.le hu2 hG hε
  obtain ⟨hlo, hhi, hsig⟩ := hF
  exact ⟨hlo, hhi.trans (le_max_left _ _), hsig.trans (le_max_right _ _)⟩

/-- **The near-region hypothesis at `C₀ = 2` for `affModelK s`** (`P2HypNlBetaNear2` on `H = {η₀}`, `iβ = 1`,
`Lh = L`): (F1) (`affModelK_hypF1_near`), (E) (`affModelK_hypE_near`), (N) (`affFamily_nuis`), (F2)–(F5), (B)
(`affFamilyK_hypNlBetaLocal_nat`) and (P) (`hypP_near`) are proved; (K) on `P2near(2, U)` is the input `hKid`. -/
theorem affFamilyK_hypNlBetaNear2 (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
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
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  refine Ds.hypNlBetaNear2_singleton (fun n => (K n : ℝ)) 1
    (affFamilyK_hypNlBetaLocal_nat a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn
      w Cn hw hCn Ds hCm hmenv) hLpos hΔL hconv hcalU hU hcub fun hb hdes => ⟨?_, ?_, ?_, hKid hb hdes⟩
  · exact affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn hcalU0
  · exact affModelK_hypE_near a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hT0 hT2
      hcalU0
  · refine Eventually.of_forall fun n u hu η hη => ?_
    rw [Set.mem_singleton_iff.1 hη]
    exact affFamily_nuis a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ hdlt.le A0 w Cn hw hCn n u

/-- **`thm:part2`(c) with the smoothness unknown, affine-link family with noise and the enlarged envelope,
`H = H₁ = {η₀}`** (`prop:nlbeta`(c), `C₀ = 2` as in `supp/part2.tex` l. 627): every maximizer of the likelihood over
`Uₙ × {η₀}` is efficient. Named hypotheses: `thm:lk-main` (`tool`), `cor:far`(c) at `C₀ = 2` (`hfar`). Remaining
analytic inputs: (K) on `P2near(2, U)` (`hKid`), (P) for `calU`, `U`, and `calU` bounded in `τ` and the noise
(`hcalU0`, with `s ≥ T₀ + 6`, `s + 1 ≥ T₂`). -/
theorem affFamilyK_nlbeta_c (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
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
        (P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U))
    (tool : P2LkMain (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) (fun n => (K n : ℝ)))
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  Ds.nlbeta_c2_singleton (fun n => (K n : ℝ)) tool 1 L U calU hfar
    (affFamilyK_hypNlBetaNear2 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
      hw hCn Ds hCm hmenv hconv hcalU hU hcub hT0 hT2 hcalU0 hKid) hb hdes

end MLEJets.NlBetaW
