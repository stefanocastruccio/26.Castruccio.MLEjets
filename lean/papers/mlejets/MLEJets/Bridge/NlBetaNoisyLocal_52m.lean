import MLEJets.Bridge.NlBetaNoisySymb_52m

/-!
# `prop:nlbeta`(b), general family: `LocalM` of the concrete noisy representation from (V3)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (l.604–611): "(V3): the eigenvalues of `Γₙ` lie in `[c,C]` by (a);
`Δ²_{n,aa}∫m_a²dμ^ε_T ≤ C` by the upper bounds in (a); `Δ⁴_{n,ββ}∫m_β⁴dμ^ε_T ≤ … → 0` and
`Δ_{n,ββ}sup_{|ω|≤n^A}m_β ≤ CN_n^{-d/2}log n → 0`; the other envelopes are bounded with `Δ_{n,aa} → 0`;
`Δ²_{n,εε}n ≤ C`."

For a general `NlBetaFamily` with ass:F(i)–(ii) on `Θ_c × H` (`QuNearF`, `QuNearF2`), the representation
`noisyRepB_52m` of `NlBetaNoisySymb_52m` satisfies:

* **`noisyRepB_balls_52m`** ((P), balls): `{|u| ≤ T} ⊆ 𝒰ₙ` eventually, if `Θ_c` contains a ball around `ϑ₀`,
  `Δₙ → 0`, `Δₙ_βLₙ → 0`, `T|Δₙ_β| ≤ bₙ` eventually and `κ > 0`;
* **`noisyRepB_hloc_52m`** (the local sup of (F4)): `sup_{ρ ≤ A}Δₙₐmₙₐ → 0` for every `A`, if `Δₙ → 0`,
  `Δₙ_βLₙ → 0` and `bₙ → 0`;
* **`noisyRepB_localM_52m`**: `LocalM` from these and the (V3) envelope integrals (`L²` bound and `L⁴ → 0`), via
  `L2Rep.localM_of_logBounds` with `C_b = CsN R C_F B_H`.

With `Dr0` (`noisyDrB_zero_52m`) this discharges, for the general family, the inputs `LocalM` and `Dr0` of
`noisy_stab_eta(_rates)` (51p/51w), up to the (V3) integrals, which are the orders of `prop:nlbeta`(a).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ Cs : ℝ)

include hΔ hσ in
/-- **(P), balls in the noisy near region.** -/
theorem noisyRepB_balls_52m {Θc : Set (Fin q → ℝ)} {ρ : ℝ} (hρ : 0 < ρ) (hΘρ : ball P.ϑ0 ρ ⊆ Θc)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hbΔ : ∀ T : ℝ, ∀ᶠ n in atTop, T * |Δ n (Fin.castSucc P.iβ)| ≤ b n) (hκ : 0 < κ) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyCalU_52m L Δ σ0sq Θc b κ n := by
  have hj : ∀ a, Tendsto (fun n => jetΔ Δ n a) atTop (𝓝 0) := fun a => hΔ0 (Fin.castSucc a)
  have hc : Tendsto (fun n => nc Δ σ0sq n * max T 0) atTop (𝓝 0) := by
    have := ((hΔ0 (Fin.last q)).div_const σ0sq).mul_const (max T 0)
    simpa [nc] using this
  filter_upwards [P.balls_calU L (jetΔ Δ) hρ hΘρ hj hβL b hbΔ T, hc.eventually (ge_mem_nhds hκ)]
    with n hn hcn u hu
  have hu' : ‖u‖ ≤ T := by simpa using hu
  refine ⟨hn (by simpa using (norm_jetRest_le u).trans hu'), ?_⟩
  have h1 : |u (Fin.last q)| ≤ max T 0 :=
    (((norm_le_pi_norm u (Fin.last q)).trans hu').trans (le_max_left _ _)).trans' (le_of_eq (Real.norm_eq_abs _).symm)
  have hc0 : 0 ≤ nc Δ σ0sq n := div_nonneg (hΔ n _).le hσ.le
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul_of_nonneg_left h1 hc0).trans hcn

/-- **The local sup of (F4)**: `sup_{ρ ≤ A}Δₙₐmₙₐ → 0` for every `A`. -/
theorem noisyRepB_hloc_52m (hw0 : ∀ j ω, 0 ≤ w j ω) (hw1 : ∀ j ω, w j ω ≤ 1) (hb0 : ∀ n, 0 ≤ b n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hbt : Tendsto b atTop (𝓝 0)) :
    ∀ a (A ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x,
      (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ρ n x ≤ A →
        Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x ≤ ε := by
  intro a A ε hε
  set A' := max A 0
  -- the band bound of `Δ·menvC` on `|ω| ≤ A'`
  have hΔβ : Tendsto (fun n => |jetΔ Δ n P.iβ| * (1 + Real.log (1 + A') + |L n|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |Δ n (Fin.castSucc P.iβ)| * (1 + Real.log (1 + A'))) atTop (𝓝 0) := by
      simpa using ((hΔ0 (Fin.castSucc P.iβ)).abs).mul_const (1 + Real.log (1 + A'))
    have h2 : Tendsto (fun n => |Δ n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by simpa using hβL.abs
    have h3 : Tendsto (fun n => |Δ n (Fin.castSucc P.iβ)| * (1 + Real.log (1 + A')) +
        |Δ n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by simpa using h1.add h2
    refine h3.congr fun n => ?_
    simp only [jetΔ, abs_mul]; ring
  have hb1 : ∀ᶠ n in atTop, 2 * b n ≤ 1 := by
    have := hbt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    exact this.mono fun n hn => by linarith
  by_cases ha : a = Fin.last q
  · subst ha
    have ht : Tendsto (fun n => Δ n (Fin.last q) * (Real.exp κ / σ0sq)) atTop (𝓝 0) := by
      simpa using (hΔ0 (Fin.last q)).mul_const (Real.exp κ / σ0sq)
    filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn x hx
    cases x with
    | inl p => simp only [noisyEnvB_52m, Sum.elim_inl, dite_true, mul_zero]; exact hε.le
    | inr j => simpa [noisyEnvB_52m] using hn
  · have hm := P.Δ_mband_tendsto L (jetΔ Δ) (fun _ => A') (fun i => hΔ0 (Fin.castSucc i)) hΔβ (a.castPred ha)
    have hm' : Tendsto (fun n => |jetΔ Δ n (a.castPred ha)| * P.mband L (fun _ => A') n (a.castPred ha) *
        (1 + A')) atTop (𝓝 0) := by simpa using hm.mul_const (1 + A')
    filter_upwards [hm'.eventually (ge_mem_nhds hε), hb1] with n hn hbn x hx
    cases x with
    | inr j => simp only [noisyEnvB_52m, Sum.elim_inr, ha, ite_false, mul_zero]; exact hε.le
    | inl p =>
      simp only [noisyEnvB_52m, Sum.elim_inl, ha, dite_false]
      have hxA : ‖p.1‖ ≤ A' := (show ‖p.1‖ ≤ A from hx).trans (le_max_left _ _)
      have hA0 : 0 ≤ A' := le_max_right _ _
      have hmen := (P.menvC_le w hw0 hw1 L n (a.castPred ha) p.1).2 A' hxA
      have hmb : P.menvC w L n (a.castPred ha) p.1 ≤ P.mband L (fun _ => A') n (a.castPred ha) := by
        unfold mband; exact hmen
      have hen : (1 + ‖p.1‖) ^ (2 * b n) ≤ 1 + A' := by
        have h1 : 1 ≤ 1 + ‖p.1‖ := by linarith [norm_nonneg p.1]
        calc (1 + ‖p.1‖) ^ (2 * b n) ≤ (1 + ‖p.1‖) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 hbn
          _ = 1 + ‖p.1‖ := Real.rpow_one _
          _ ≤ 1 + A' := by linarith
      have hΔa : |jetΔ Δ n (a.castPred ha)| = Δ n a := by
        simp only [jetΔ, Fin.castSucc_castPred]; exact abs_of_pos (hΔ n a)
      rw [hΔa] at hn
      have hm0 := P.menvC_nonneg w hw0 L n (a.castPred ha) p.1
      have hΔ0' := (hΔ n a).le
      calc Δ n a * (P.menvC w L n (a.castPred ha) p.1 * (1 + ‖p.1‖) ^ (2 * b n))
          ≤ Δ n a * (P.mband L (fun _ => A') n (a.castPred ha) * (1 + A')) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hmb hen (by positivity) ?_) hΔ0'
            exact hm0.trans hmb
        _ = Δ n a * P.mband L (fun _ => A') n (a.castPred ha) * (1 + A') := by ring
        _ ≤ ε := hn

/-- **`LocalM` of the concrete noisy representation of a general `NlBetaFamily`** (`prop:nlbeta`(b), (V1)–(V3) of
`thm:lk-verify`, truncated case, on balls at `η₀`): from ass:F(i)–(ii) on `Θ_c × H` (`QuNearF`, `QuNearF2`,
`η₀ ∈ H`), `Θ_c ⊇ B(ϑ₀,ρ)`, the norming rates `Δₙ → 0`, `Δₙ_βLₙ → 0`, the band `bₙ → 0` with `T|Δₙ_β| ≤ bₙ`, and the
(V3) envelope integrals: `Δ²∫m²Π ≤ C` and `Δ⁴∫m⁴Π → 0`. -/
theorem noisyRepB_localM_52m {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hwm : ∀ j, Measurable (w j))
    (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 < κ) (hCs : max (CsN R CF BH) 1 ≤ Cs)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘρ : ball P.ϑ0 ρ ⊆ Θc)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hbΔ : ∀ T : ℝ, ∀ᶠ n in atTop, T * |Δ n (Fin.castSucc P.iβ)| ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hint4 : ∀ n a, Integrable (fun x => (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x)
      ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x
        ∂(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∫ x, (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).φ n) x
        ∂(P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).ν n) atTop (𝓝 0)) :
    (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).LocalM := by
  set Rp := P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs
  have hCb0 : 0 ≤ CsN R CF BH := le_trans zero_le_one (le_max_right _ _)
  have hmeasEnv : ∀ n a, Measurable (P.noisyEnvB_52m w L b σ0sq κ n a) := by
    intro n a
    refine measurable_fun_sum ?_ measurable_const
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => if h : a = Fin.last q then (0 : ℝ) else
      P.menvC w L n (a.castPred h) p.1 * (1 + ‖p.1‖) ^ (2 * b n)
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact ((P.measurable_menvC w hwm L n _).comp measurable_fst).mul
        (((measurable_const.add measurable_norm).pow_const _).comp measurable_fst)
  refine Rp.localM_of_logBounds (𝒰 := P.noisyCalU_52m L Δ σ0sq Θc b κ)
    (P.noisyRepB_balls_52m L Δ hΔ σ0sq hσ b κ hρ hΘρ hΔ0 hβL hbΔ hκ) (Cb := CsN R CF BH) hCb0 hCs
    (fun n a z => rfl)
    (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ b κ hN.w0 hb0 n a z))
    (fun n a => ((hmeasEnv n a).const_mul _).aestronglyMeasurable) ?_ ?_ hint4 hL2 hL4
    (P.noisyRepB_hloc_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs hN.w0 hN.w1 hb0 hΔ0 hβL hbt)
  · intro n a u
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_fun_sum ?_ measurable_const
    · show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        P.noisyDrB_52m L Δ σ0sq n u P.η0 (Sum.inl p) (Pi.single a 1)
      simp_rw [P.noisyDrB_inl_52m]
      by_cases h : a = Fin.last q
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]
        exact (P.DrC_meas_at L (jetΔ Δ) n _ _ P.η0).comp measurable_fst
  · exact Eventually.of_forall fun n u hu z =>
      P.noisyRepB_V2full_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs hN hN2 hb0 hκ.le n u hu P.η0 hN.η0mem z

end NlBetaFamily

end MLEJets.NlBeta
