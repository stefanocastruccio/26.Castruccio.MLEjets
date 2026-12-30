import MLEJets.Bridge.NlDesign_55f
import MLEJets.Bridge.NlBetaInfoEpsPaper_55a

/-!
# `prop:nlbeta`(a), `ass:infoeps`, on both design classes, repeated locations allowed

Paper: `supp/part2.tex`, `prop:nlbeta`(a) and its proof (l.577-593), `ass:nlregular` (l.204-213). 55a's Construction 4
chain (`NlBetaMixedLR_55a`, `nlbeta_a_LR_55a`: distinct locations, `2β₀ < 2m+2`) from the abstract design predicate:

* `nlbeta_pb_lower_asymp_55f`, `nlbeta_jet_lower_lprAt_55f`: from weights on a sub-design with distinct locations
  (`LprAt_55f`), degree condition `2β₀ < 2m+2+d`;
* `continuous_info_55f`: the information at `(0, η₀)` is continuous in the locations;
* `nlbeta_jet_lower_closure_55f`: the jet lower bound on limits of such designs (`splice_55f`);
* **`nlbeta_a_55f`**, **`nlbeta_infoEps_55f`**: `prop:nlbeta`(a) and `ass:infoeps` for a general jet on every design of
  `LprDesign_55f`.
Generated in part from `NlBetaMixedLR_55a` and `NlBetaInfoEpsPaper_55a` (`w55f/gen8.py`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), lower bound, asymptotic form, mixed envelopes, abstract weights** (`LprAt_55f`;
`nlbeta_pb_lower_asymp_53d` with the design step of `nlbeta_pb_lower_asymp_LR51`). -/
theorem nlbeta_pb_lower_asymp_55f (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {K₁ : Set E} (hK₁i : (interior K₁).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 + d)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {CW : ℝ} (κd : ℕ → ℝ) (hκ0 : ∀ n, 0 ≤ κd n)
    (hreg : ∀ᶠ n in atTop, MLEJets.Part1Lower.LprAt_55f m K₁ (h n) CW (κd n) (xd n))
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, κd n * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop)
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω) :
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) (c n v) (mm n v) (o n v)) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
              (mm n v) (o n v)) ≤
        2 * (v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v)) := by
  classical
  -- the taper
  obtain ⟨c0, hc0⟩ := hK₁i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c0 (r := ε / 4) (by positivity)
  have hχK : tsupport χ ⊆ K₁ := hχs.trans ((ball_subset_ball (by linarith)).trans (hball.trans interior_subset))
  obtain ⟨a0, Lc, hLc, hcube⟩ :=
    GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 Lc := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c0, by rw [hχc]; exact one_ne_zero⟩
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-(2 * P.β0)) := by positivity
    nlinarith [P.c0_pos]
  -- Construction 2 with the mixed Rayleigh clause, power coordinates `S`
  obtain ⟨k, e, he, Wh', ε'p, εU, ϵL, CN, hε'p, hεU0, hεU, hϵL0, hϵL, hϵLh, hCN, hC2⟩ :=
    MLEJets.Part1Lower.constrW_mixed_55f (P.p1Cov K xd) hd P.c0_pos hC0 P.dim_lt P.lo P.hi P.f0_even P.integrable_logW_f0
      hχ hne h1 a0 hLc hsupp hχK m hmd hβm (ι := ↥S) (fun b => γ b.1) (fun b => (hγ b.1 b.2).1)
      (fun b => (hγ b.1 b.2).2) h hh hh0 κd hκ0 hreg ρ Kp hKp hKp0
  obtain ⟨Cl, hCl, hosc⟩ := P.sumDℓ_logOsc_53d
  -- `eq:pb-lower` at fixed `R`, `η`
  set CN' : ℝ := Real.sqrt (CN * CK)
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := P.nlbeta_pb_lower_fixed L K xd Δ hΔ σ0sq hσ A hii hχ hne a0 hLc
    hsupp h1 (aτ := 2 * P.β0 + (d : ℝ) / 2) le_rfl Cs CN'
  -- `ε'_n = (|ε'^p_n|C_p + ϵ^L_nC_l(1 + log 2 + log(1/h_n)))/c_m`
  set ε' : ℕ → ℝ := fun n => (|ε'p n| * Cp + Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n))) / cm
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := (((hε'p.abs).mul_const Cp).add (((hϵL.const_mul (1 + Real.log 2)).add hϵLh).const_mul Cl)).div_const cm
    simp only [abs_zero, zero_mul, mul_zero, add_zero, zero_div] at this
    exact this
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [hC2, hεU.eventually (ge_mem_nhds one_pos), hKpN,
    hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)),
    hh0.eventually (ge_mem_nhds one_pos), hKp, hKp0] with n ⟨M', u, ut, hu1, hgram, hclose, hray, hnoise⟩ hεUn
    hKpNn hρn hh1 hKpn hKp0n v hv
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set SvL := P.svL_53d S vj
  have hSvL : 0 ≤ SvL := P.svL_nonneg_53d S vj
  have hhn := hh n
  have hl0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ hhn]; linarith)
  set dk : E → ℝ := fun ω => ε'p n * ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖ω‖) ^ (-γ i.1) +
    ϵL n * (Cl * (1 + Real.log (1 + ‖ω‖)) * SvL)
  -- the whitening
  have hWu := Wh'.unit n
  have hWW : Wh'.W n * (Wh'.W n)ᵀ = specCov volume (xd n ∘ e n) P.f0 := Wh'.eq_f0 n
  -- the noise level
  have hεN : Real.sqrt (CN * κd n * (1 + Kp n) ^ (2 * P.β0)) ≤ CN' := by
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKpNn hCN
  refine hfix n v hv (k n) (e n) (he n) (Wh'.W n) (Wh'.W n)⁻¹ (Matrix.nonsing_inv_mul _ hWu)
    (Matrix.mul_nonsing_inv _ hWu) hWW M' (ρ n) (Kp n) R hR hρn u ut _ (εU n) hu1 hgram hclose hnoise
    (Real.sqrt_nonneg _) hεN (hεU0 n) hεUn (c n v) (ε' n) (g' n v) (mm n v) (o n v) dk (hgm n v) (hmm n v)
    (hom n v) (henv n v _) ?_ (hcg n v) ?_ η hη0 hη1
  · -- `d_k ≤ ε'_n m(k)` on the lattice
    rintro _ ⟨i, hi, rfl⟩
    set kk := lcPt d (2 * Real.pi / Lc) i
    have hik : ‖kk‖ ≤ Kp n := ((mem_annIdx (by positivity) i).1 hi).2
    have hm := hmlow n v _ hik
    have hKh : Kp n ≤ (h n)⁻¹ := by
      refine hKpn.trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge hhn hh1 (show (-1 : ℝ) ≤ -(1 - closeExp d m) by
        have : 0 ≤ closeExp d m := by unfold closeExp; positivity
        linarith)
      rwa [Real.rpow_neg_one] at this
    have hlog : Real.log (1 + ‖kk‖) ≤ Real.log 2 + Real.log (1 / h n) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : 1 ≤ (h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
      rw [one_div]; linarith
    have hϵ := hϵL0 n
    have hPE : ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖kk‖) ^ (-γ i.1) = Cp * powEnv_53d S γ vj kk := by
      rw [powEnv_53d, Finset.mul_sum]
      rw [Finset.sum_coe_sort S (fun b => Cp * |vj b| * (1 + ‖kk‖) ^ (-γ b))]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hPE0 := powEnv_nonneg_53d S γ vj kk
    have e1 : ε'p n * ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖kk‖) ^ (-γ i.1) ≤ |ε'p n| * Cp * powEnv_53d S γ vj kk := by
      rw [hPE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hCp) hPE0
    have e2 : ϵL n * (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) ≤
        Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) * SvL := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith : 1 + Real.log (1 + ‖kk‖) ≤ 1 + Real.log 2 + Real.log (1 / h n)) hCl) hSvL) hϵ
      calc _ ≤ ϵL n * (Cl * (1 + Real.log 2 + Real.log (1 / h n)) * SvL) := this
        _ = _ := by ring
    have hX : 0 ≤ |ε'p n| * Cp := by positivity
    have hY : 0 ≤ Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) := by positivity
    have hεm : ε' n * cm = |ε'p n| * Cp + Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) := by
      simp only [ε']; field_simp
    have hε'0 : 0 ≤ ε' n := by simp only [ε']; positivity
    calc dk kk = ε'p n * ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖kk‖) ^ (-γ i.1) +
          ϵL n * (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) := rfl
      _ ≤ |ε'p n| * Cp * powEnv_53d S γ vj kk +
          Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) * SvL := add_le_add e1 e2
      _ ≤ (ε' n * cm) * (SvL + powEnv_53d S γ vj kk) := by
          rw [hεm]; nlinarith [mul_nonneg hX hSvL, mul_nonneg hY hPE0]
      _ = ε' n * (cm * (SvL + powEnv_53d S γ vj kk)) := by ring
      _ ≤ ε' n * mm n v kk := mul_le_mul_of_nonneg_left hm hε'0
  · -- the Rayleigh clause
    intro i
    set kk := lat Lc i.1
    have hlk : 0 ≤ Real.log (1 + ‖kk‖) := Real.log_nonneg (by linarith [norm_nonneg kk])
    have hBpos : 0 ≤ Cl * (1 + Real.log (1 + ‖kk‖)) * SvL :=
      mul_nonneg (mul_nonneg hCl (by linarith)) hSvL
    set g₁ : E → ℝ := fun ω => ∑ b ∈ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)
    set g₂ : E → ℝ := fun ω => (vj P.iτ + 2 * vj P.iβ * L n) +
      ∑ b ∈ Finset.univ.erase P.iτ \ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)
    have hg : ∀ ω, g₁ ω + g₂ ω = P.symb L n vj ω := fun ω => by
      have := P.symb_sub_pow_53d L S hSτ n vj ω
      simp only [g₁, g₂]; linarith
    have hg₁m : Measurable g₁ :=
      Finset.measurable_sum _ fun b _ => measurable_const.mul (P.measurable_Dℓ _ _ _)
    have hg₂m : Measurable g₂ :=
      measurable_const.add (Finset.measurable_sum _ fun b _ => measurable_const.mul (P.measurable_Dℓ _ _ _))
    have hg₁e : ∀ ω, g₁ (-ω) = g₁ ω := fun ω => by simp only [g₁, P.Dℓ0_even]
    have hg₂e : ∀ ω, g₂ (-ω) = g₂ ω := fun ω => by simp only [g₂, P.Dℓ0_even]
    have hg₁b : ∀ ω, |g₁ ω| ≤ ∑ b : ↥S, Cp * |vj b.1| * (1 + ‖ω‖) ^ (-γ b.1) := fun ω => by
      rw [Finset.sum_coe_sort S (fun b => Cp * |vj b| * (1 + ‖ω‖) ^ (-γ b))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [abs_mul]
      calc |vj b| * |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ |vj b| * (Cp * (1 + ‖ω‖) ^ (-γ b)) :=
            mul_le_mul_of_nonneg_left (hpow b hb ω) (abs_nonneg _)
        _ = _ := by ring
    have hg₂o : ∀ ω, |g₂ ω - g₂ kk| ≤ 2 * (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) * Real.sqrt (logW kk ω) :=
      fun ω => by
        have := hosc (Finset.univ.erase P.iτ \ S) vj kk ω
        have e : g₂ ω - g₂ kk = ∑ b ∈ Finset.univ.erase P.iτ \ S,
            vj b * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 kk (Pi.single b 1)) := by
          simp only [g₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
        rw [e]; exact this
    have H := hray i g₁ g₂ (fun b => Cp * |vj b.1|) (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) hg₁m hg₂m hg₁e hg₂e
      (fun b => mul_nonneg hCp (abs_nonneg _)) hg₁b hBpos hg₂o
    simp only [hg] at H
    exact H
end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), lower bound on the jet block, per-coordinate weights, abstract weights**
(`nlbeta_jet_lower_53d` with `LprAt_55f`). -/
theorem nlbeta_jet_lower_lprAt_55f (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {K₁ : Set E} (hK₁i : (interior K₁).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 + d)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {CW : ℝ} (κd : ℕ → ℝ) (hκ0 : ∀ n, 0 ≤ κd n)
    (hreg : ∀ᶠ n in atTop, MLEJets.Part1Lower.LprAt_55f m K₁ (h n) CW (κd n) (xd n))
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, κd n * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    (hPrat : ∀ b ∈ S, ∀ r0 : ℝ, 0 ≤ r0 →
      Tendsto (fun n => powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hnd : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * jetB_53d d S γ (c n v) (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        ∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * jetB_53d d S γ (c n v) (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v) := by
  classical
  obtain ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', hfix⟩ :=
    P.nlbeta_pb_lower_asymp_55f L K xd Δ hΔ σ0sq hσ hd A hii hK₁i m hmd hβm h hh hh0 κd hκ0 hreg Kp hKp
      (hKpT.eventually_ge_atTop 0) hKpN ρ hρT S hSτ γ hγ hCp hpow Cs c g' mm o hgm hmm hom henv hcg hcm hmlow
  set QS : ℝ := (Fintype.card ↥S : ℝ)
  have hQS : 0 ≤ QS := Nat.cast_nonneg _
  set CA2 : ℝ := max (CA ^ 2) 1
  have hCA2 : 0 < CA2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set CS : ℝ := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  set CP : ℝ := 2 * QS * CA ^ 2 * (1 + 2 ^ d)
  have hCP : 0 ≤ CP := by positivity
  set CS' : ℝ := 2 * CA2 * CS + CP
  have hCS' : 0 ≤ CS' := by positivity
  obtain ⟨R, hR0, Habs⟩ := pb_lower_absorb (κ := κ) (Cb := Cb) (CS := CS') (c₀ := c₀) hκ hCb
    hCS' hc₀ (tauR_taper_tendsto hχ (2 * P.β0 + (d : ℝ) / 2))
  refine ⟨κ * c₀ / 16, by positivity, ?_⟩
  set r0 : ℝ := √d * (2 * Real.pi / Lc)
  have hr0 : 0 ≤ r0 := by positivity
  -- the error ratios
  set brL : ℕ → ℝ := fun n => 2 * (∫ ω in closedBall (0 : E) (2 * Kp n),
      lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) + (1 + Real.log 3 + Real.log (Kp n)) ^ 2 *
        (2 * (Part1Lower.Vd d * ((2 * r0 + 1) * (2 + Kp n + r0) ^ max ((d : ℝ) - 1 - 0) 0)))
  set ratP : ℕ → ℝ := fun n => ∑ b ∈ S, powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)
  set oL : ℕ → ℝ := fun n => 2 * Cc * CA2 * (brL n / Kp n ^ d) + 2 * Cc * QS * CA ^ 2 * ratP n
  set Iw : ℕ → ℝ := fun n => ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹
  set oD : ℕ → ℝ := fun n => 2 * CA2 * (Iw n / Kp n ^ d) + CP * (1 + ρ n / 2)⁻¹
  have hratP : Tendsto ratP atTop (𝓝 0) := by
    have := tendsto_finsetSum S fun b hb => hPrat b hb r0 hr0
    simpa only [Finset.sum_const_zero] using this
  have hoL : Tendsto oL atTop (𝓝 0) := by
    have h1 := ((elat_log_ratio (d := d) hd r0 hr0).comp hKpT).const_mul (2 * Cc * CA2)
    have h2 := hratP.const_mul (2 * Cc * QS * CA ^ 2)
    rw [mul_zero] at h1 h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hρinv : Tendsto (fun n => (1 + ρ n / 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (hρT.atTop_div_const two_pos))
  have hoD : Tendsto oD atTop (𝓝 0) := by
    have h1 := ((intLam_wsq_ratio (d := d) hd).comp hKpT).const_mul (2 * CA2)
    have h2 := hρinv.const_mul CP
    rw [mul_zero] at h1 h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hoD' : Tendsto (fun n => 2 * Cb * R ^ 2 * oD n) atTop (𝓝 0) := by
    simpa using hoD.const_mul (2 * Cb * R ^ 2)
  have hε2 : Tendsto (fun n => 2 * Cb * ε' n ^ 2 * CS') atTop (𝓝 0) := by
    simpa using ((hε'.pow 2).const_mul (2 * Cb)).mul_const CS'
  have c16 : (0 : ℝ) < c₀ / 16 := by positivity
  filter_upwards [hfix R hR0 (1 / 2) (by norm_num) (by norm_num), hnd, hoL.eventually (ge_mem_nhds c16),
    hoD'.eventually (ge_mem_nhds c16), hε2.eventually (ge_mem_nhds c16), hKpT.eventually_ge_atTop 1,
    hρT.eventually_gt_atTop r0, hρK, hKpT.eventually_ge_atTop r0, hρT.eventually_ge_atTop 0]
    with n hfn hndn hoLn hoDn hεn hK1 hρr hρKn hrK hρ0 v hv
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set Sv := P.svL_53d S vj
  have hSv : 0 ≤ Sv := P.svL_nonneg_53d S vj
  have hK0 : 0 < Kp n := by linarith
  have hKd : 0 < Kp n ^ d := by positivity
  set PB : ℝ := ∑ b ∈ S, vj b ^ 2 * powW_53d d (γ b) (Kp n)
  have hpW : ∀ b ∈ S, 0 < powW_53d d (γ b) (Kp n) := fun b hb => powW_pos_53d (hγ b hb).1 hK0 hd
  have hPB : 0 ≤ PB := Finset.sum_nonneg fun b hb => mul_nonneg (sq_nonneg _) (hpW b hb).le
  set BL : ℝ := ((c n v) ^ 2 + Sv ^ 2) * Kp n ^ d
  have hBL : 0 ≤ BL := by positivity
  set B : ℝ := jetB_53d d S γ (c n v) Sv vj (Kp n)
  have hBe : B = BL + PB := rfl
  have hB : 0 ≤ B := by rw [hBe]; positivity
  have hA2 : (CA * Sv) ^ 2 ≤ CA2 * ((c n v) ^ 2 + Sv ^ 2) := by
    rw [mul_pow]
    calc CA ^ 2 * Sv ^ 2 ≤ CA2 * Sv ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c n v)]) hCA2.le
  have hcA : (c n v) ^ 2 + (CA * Sv) ^ 2 ≤ CA2 * ((c n v) ^ 2 + Sv ^ 2) := by
    have : (c n v) ^ 2 ≤ CA2 * (c n v) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
    have h2 : CA ^ 2 * Sv ^ 2 ≤ CA2 * Sv ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    rw [mul_pow]; linarith
  -- the power part in the `ι = ↥S` form of the mixed bookkeeping
  set γS : ↥S → ℝ := fun b => γ b.1
  set AbS : ↥S → ℝ := fun b => CA * |vj b.1|
  have hAbS : ∀ b, 0 ≤ AbS b := fun b => mul_nonneg hCA (abs_nonneg _)
  have hpe : ∀ ω : E, CA * powEnv_53d S γ vj ω = ∑ b : ↥S, AbS b * (1 + ‖ω‖) ^ (-γS b) := fun ω => by
    rw [powEnv_53d, Finset.mul_sum, Finset.sum_coe_sort S (fun b => CA * |vj b| * (1 + ‖ω‖) ^ (-γ b))]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hAbsum : ∀ F : Fin q → ℝ, ∑ b : ↥S, AbS b ^ 2 * F b.1 = CA ^ 2 * ∑ b ∈ S, vj b ^ 2 * F b := fun F => by
    rw [Finset.sum_coe_sort S (fun b => (CA * |vj b|) ^ 2 * F b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_pow, sq_abs]; ring
  have henvn := henv n v Set.univ
  -- `E_lat`
  have hEl := elat_mixed_le_53d (d := d) hd (Cc := Cc) (A := CA * Sv) (c := c n v) hCc hr0 hρr hρKn hrK hK1
    (mul_nonneg hCA hSv) γS AbS hAbS (hmm n v) (hom n v) henvn.m_nonneg henvn.o_nonneg
    (fun ω hω => by rw [← hpe]; exact hmA n v ω hω) (fun ω hω => by rw [← hpe]; exact hoA n v ω hω)
  have hlat : ∑ b : ↥S, AbS b ^ 2 * powLat_53d d (γS b) r0 (ρ n) (Kp n) ≤ CA ^ 2 * (ratP n * PB) := by
    rw [hAbsum (fun b => powLat_53d d (γ b) r0 (ρ n) (Kp n))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hrat0 : ∀ b' ∈ S, 0 ≤ powLat_53d d (γ b') r0 (ρ n) (Kp n) / powW_53d d (γ b') (Kp n) := fun b' hb' => by
      refine div_nonneg ?_ (hpW b' hb').le
      unfold powLat_53d
      have := powW_nonneg_53d (d := d) (γ b') (2 * Kp n)
      have : 0 ≤ ∫ ω in latN d (ρ n) (Kp n) r0, (1 + ‖ω‖) ^ (-(2 * γ b')) :=
        setIntegral_nonneg (Part1Lower.latN_isCompact _ _ _).isClosed.measurableSet fun ω _ => by positivity
      have : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
      positivity
    have hle : powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n) ≤ ratP n :=
      Finset.single_le_sum hrat0 hb
    have e : powLat_53d d (γ b) r0 (ρ n) (Kp n) =
        (powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) * powW_53d d (γ b) (Kp n) := by
      field_simp [(hpW b hb).ne']
    rw [e]
    calc vj b ^ 2 * ((powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) * powW_53d d (γ b) (Kp n))
        = (powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) * (vj b ^ 2 * powW_53d d (γ b) (Kp n)) := by
          ring
      _ ≤ ratP n * (vj b ^ 2 * powW_53d d (γ b) (Kp n)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg _) (hpW b hb).le)
  have hbrL : 0 ≤ brL n := by
    have := Part1Lower.Vd_nonneg d
    have : 0 ≤ ∫ ω in closedBall (0 : E) (2 * Kp n), lamE (Kp n)⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ :=
      setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
    simp only [brL]; positivity
  have hratP0 : 0 ≤ ratP n := by
    refine Finset.sum_nonneg fun b hb => div_nonneg ?_ (hpW b hb).le
    unfold powLat_53d
    have := powW_nonneg_53d (d := d) (γ b) (2 * Kp n)
    have : 0 ≤ ∫ ω in latN d (ρ n) (Kp n) r0, (1 + ‖ω‖) ^ (-(2 * γ b)) :=
      setIntegral_nonneg (Part1Lower.latN_isCompact _ _ _).isClosed.measurableSet fun ω _ => by positivity
    have : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
    positivity
  have hEl' : ElatC d Cc r0 (ρ n) (Kp n) (c n v) (mm n v) (o n v) ≤ oL n * B := by
    have hEl2 : ElatC d Cc r0 (ρ n) (Kp n) (c n v) (mm n v) (o n v) ≤ 2 * (Cc * ((c n v) ^ 2 + (CA * Sv) ^ 2) * brL n) +
        2 * Cc * QS * ∑ b : ↥S, AbS b ^ 2 * powLat_53d d (γS b) r0 (ρ n) (Kp n) := hEl
    have e1 : 2 * (Cc * ((c n v) ^ 2 + (CA * Sv) ^ 2) * brL n) ≤ 2 * Cc * CA2 * (brL n / Kp n ^ d) * BL := by
      have : 2 * Cc * CA2 * (brL n / Kp n ^ d) * BL = 2 * Cc * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) * brL n := by
        simp only [BL]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCc) hbrL
      nlinarith
    have e2 : 2 * Cc * QS * ∑ b : ↥S, AbS b ^ 2 * powLat_53d d (γS b) r0 (ρ n) (Kp n) ≤
        2 * Cc * QS * CA ^ 2 * ratP n * PB := by
      have := mul_le_mul_of_nonneg_left hlat (by positivity : (0 : ℝ) ≤ 2 * Cc * QS)
      calc _ ≤ 2 * Cc * QS * (CA ^ 2 * (ratP n * PB)) := this
        _ = _ := by ring
    have hc1 : 0 ≤ 2 * Cc * CA2 * (brL n / Kp n ^ d) := by positivity
    have hc2 : 0 ≤ 2 * Cc * QS * CA ^ 2 * ratP n := by positivity
    have e3 : 2 * Cc * CA2 * (brL n / Kp n ^ d) * BL ≤ 2 * Cc * CA2 * (brL n / Kp n ^ d) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc1
    have e4 : 2 * Cc * QS * CA ^ 2 * ratP n * PB ≤ 2 * Cc * QS * CA ^ 2 * ratP n * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc2
    have e5 : oL n * B = 2 * Cc * CA2 * (brL n / Kp n ^ d) * B + 2 * Cc * QS * CA ^ 2 * ratP n * B := by
      simp only [oL]; ring
    rw [e5]
    linarith [hEl2, e1, e2, e3, e4]
  -- `E_diag`
  set τR := tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R
  have hEd := ediag_mixed_le_53d (d := d) hd (Cb := Cb) (R := R) (τ := τR) (ε' := ε' n) (A := CA * Sv) hCb hρ0 hK1
    (mul_nonneg hCA hSv) γS AbS hAbS (hmm n v) (hom n v) henvn.m_nonneg henvn.o_nonneg
    (fun ω hω => by rw [← hpe]; exact hmA n v ω hω.2) (fun ω hω => by rw [← hpe]; exact hoA n v ω hω.2)
  have hIw : 0 ≤ Iw n := setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity
  have hpow2 : ∑ b : ↥S, AbS b ^ 2 * powW_53d d (γS b) (2 * Kp n) ≤ CA ^ 2 * ((1 + 2 ^ d) * PB) := by
    rw [hAbsum (fun b => powW_53d d (γ b) (2 * Kp n))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have := powW_two_le_53d (d := d) (hγ b hb).1 hK0.le
    nlinarith [sq_nonneg (vj b)]
  have hEd' : EdiagC d Cb R τR (ε' n) (ρ n) (Kp n) (mm n v) (o n v) ≤
      Cb * (R ^ 2 * oD n * B) + Cb * ((τR ^ 2 + ε' n ^ 2) * CS' * B) := by
    set T := τR ^ 2 + ε' n ^ 2
    have hEd2 : EdiagC d Cb R τR (ε' n) (ρ n) (Kp n) (mm n v) (o n v) ≤
        2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n) + Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) +
        2 * Cb * QS * (R ^ 2 * (1 + ρ n / 2)⁻¹ + T) * ∑ b : ↥S, AbS b ^ 2 * powW_53d d (γS b) (2 * Kp n) := hEd
    have hT : 0 ≤ T := by positivity
    have hρi : 0 ≤ (1 + ρ n / 2)⁻¹ := by positivity
    have hX := mul_le_mul_of_nonneg_left hpow2 (by positivity : (0 : ℝ) ≤ 2 * Cb * QS * (R ^ 2 * (1 + ρ n / 2)⁻¹ + T))
    have e0 : 2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n) + Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) =
        2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n)) + 2 * (Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) := by ring
    have e1 : 2 * (Cb * (CA * Sv) ^ 2 * (R ^ 2 * Iw n)) ≤ Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * BL := by
      have : Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * BL = 2 * (Cb * R ^ 2 * Iw n) * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) := by
        simp only [BL]; field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ 2 * (Cb * R ^ 2 * Iw n))
      nlinarith
    have e2 : 2 * (Cb * (CA * Sv) ^ 2 * (T * (CS * Kp n ^ d))) ≤ Cb * T * (2 * CA2 * CS) * BL := by
      have : Cb * T * (2 * CA2 * CS) * BL = 2 * (Cb * T * CS * Kp n ^ d) * (CA2 * ((c n v) ^ 2 + Sv ^ 2)) := by
        simp only [BL]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ 2 * (Cb * T * CS * Kp n ^ d))
      nlinarith
    have e3 : 2 * Cb * QS * (R ^ 2 * (1 + ρ n / 2)⁻¹ + T) * (CA ^ 2 * ((1 + 2 ^ d) * PB)) =
        Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * PB + Cb * T * CP * PB := by
      simp only [CP]; ring
    have hc1 : 0 ≤ Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) := by positivity
    have hc2 : 0 ≤ Cb * T * (2 * CA2 * CS) := by positivity
    have hc3 : 0 ≤ Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) := by positivity
    have hc4 : 0 ≤ Cb * T * CP := by positivity
    have f1 : Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * BL ≤ Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc1
    have f2 : Cb * T * (2 * CA2 * CS) * BL ≤ Cb * T * (2 * CA2 * CS) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc2
    have f3 : Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * PB ≤ Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc3
    have f4 : Cb * T * CP * PB ≤ Cb * T * CP * B := by
      rw [hBe]; exact mul_le_mul_of_nonneg_left (by linarith) hc4
    have g : Cb * (R ^ 2 * oD n * B) + Cb * (T * CS' * B) =
        Cb * R ^ 2 * (2 * CA2 * (Iw n / Kp n ^ d)) * B + Cb * R ^ 2 * (CP * (1 + ρ n / 2)⁻¹) * B +
          (Cb * T * (2 * CA2 * CS) * B + Cb * T * CP * B) := by
      simp only [oD, CS']; ring
    rw [g]
    linarith [hEd2, e0, e1, e2, e3, hX, f1, f2, f3, f4]
  -- absorption
  have hX := hndn v hv
  have hmain := Habs hB hX hEl' hEd' hoLn hoDn hεn
  have hfin := (hmain.trans (hfn v hv))
  have e : κ * c₀ / 16 * B = (κ * c₀ / 8 * B) / 2 := by ring
  rw [e]
  linarith

/-- `|∂_uF| ≤ b` a.e.: the derivative densities of the noisy data are integrable. -/
theorem integrable_dF_55f (C : P2CovData (q + 1) r d) (n : ℕ) (η : P2Vec r) (a : Fin (q + 1)) :
    Integrable (C.dF n η a) := by
  obtain ⟨ε, hε, b, hb, hlip⟩ := C.dom n η a
  refine hb.mono' (C.dF_meas n η a) ?_
  filter_upwards [hlip, C.hasDerivF n η a] with ω h1 h2
  have h3 := h2.tendsto_slope_zero
  refine le_of_tendsto h3.norm ?_
  have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ball (0 : ℝ) ε ∧ t ≠ 0 :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)).and self_mem_nhdsWithin
  filter_upwards [h4] with t ht
  have h5 := h1 t ht.1
  have ht0 : 0 < |t| := abs_pos.2 ht.2
  rw [zero_add, zero_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ ht0]
  linarith

/-- The information at `(0, η₀)` as a function of the locations. -/
def infoF_55f (n : ℕ) (y : Fin (K n) → E) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  let C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  let G : Matrix (Fin (K n)) (Fin (K n)) ℝ := specCov volume y (C.F n 0 P.η0) + C.nv n 0 • 1
  let T : Fin (q + 1) → Matrix (Fin (K n)) (Fin (K n)) ℝ := fun a =>
    Δ n a • ((Δ n a)⁻¹ • (specCov volume y (C.dF n P.η0 a) + (if a = C.e then Δ n C.e else 0) • 1))
  Matrix.of fun a b => (G⁻¹ * T a * G⁻¹ * T b).trace / 2 / (Δ n a * Δ n b)

theorem info_eq_55f (A : P2Atoms (q + 1) r K) (n : ℕ) (x' : ∀ n, Fin (K n) → E) :
    ((P.noisyCov L K x' Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K x' Δ hΔ σ0sq hσ).toModel A).η0 =
      P.infoF_55f L K xd Δ hΔ σ0sq hσ n (x' n) := by
  ext a b
  show (P.noisyCov L K x' Δ hΔ σ0sq hσ).toGauss.infoU n 0 P.η0 a b / (Δ n a * Δ n b) = _
  rw [P2GaussCovData.infoU_zero]
  rfl

theorem continuous_info_55f (n : ℕ) : Continuous (P.infoF_55f L K xd Δ hΔ σ0sq hσ n) := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  have hG : Continuous fun y : Fin (K n) → E =>
      (specCov volume y (C.F n 0 P.η0) + C.nv n 0 • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) :=
    (continuous_specCov (C.F_int n 0 P.η0)).add continuous_const
  have hu : ∀ y : Fin (K n) → E,
      IsUnit (specCov volume y (C.F n 0 P.η0) + C.nv n 0 • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)).det := fun y =>
    (Matrix.isUnit_iff_isUnit_det _).1 (posDef_add_noise (specCov_posSemidef (μ := volume) y (C.F_nonneg n 0 P.η0)
      (C.F_int n 0 P.η0)) (C.nv_pos n 0)).isUnit
  refine continuous_matrix fun a b => ?_
  have hT : ∀ a, Continuous fun y : Fin (K n) → E => Δ n a • ((Δ n a)⁻¹ • (specCov volume y (C.dF n P.η0 a) +
      (if a = C.e then Δ n C.e else 0) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))) := fun a => by
    have h1 : Continuous fun y : Fin (K n) → E => specCov volume y (C.dF n P.η0 a) +
        (if a = C.e then Δ n C.e else 0) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) :=
      (continuous_specCov (integrable_dF_55f C n P.η0 a)).add continuous_const
    exact (h1.const_smul (Δ n a)⁻¹).const_smul (Δ n a)
  exact ((continuous_trInv_55f hG hu (hT a) (hT b)).div_const 2).div_const _

set_option maxHeartbeats 4000000 in
/-- **The jet lower bound on limits of designs carrying weights** (repeated locations allowed). -/
theorem nlbeta_jet_lower_closure_55f (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {K₁ : Set E} (hK₁i : (interior K₁).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 + d)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {CW : ℝ} (κd : ℕ → ℝ) (hκ0 : ∀ n, 0 ≤ κd n)
    (hreg : ∀ᶠ n in atTop, xd n ∈ closure {x' | MLEJets.Part1Lower.LprAt_55f m K₁ (h n) CW (κd n) x'})
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, κd n * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    (hPrat : ∀ b ∈ S, ∀ r0 : ℝ, 0 ≤ r0 →
      Tendsto (fun n => powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hnd : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c₀ * jetB_53d d S γ (c n v) (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        ∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * jetB_53d d S γ (c n v) (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v) := by
  have hB : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, 0 ≤ jetB_53d d S γ (c n v)
      (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n) := by
    filter_upwards [hKpT.eventually_ge_atTop 0] with n hn v
    unfold jetB_53d
    have : 0 ≤ ∑ b ∈ S, v (Fin.castSucc b) ^ 2 * powW_53d d (γ b) (Kp n) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (powW_nonneg_53d _ _)
    positivity
  let B : ∀ n, (Fin (q + 1) → ℝ) → ℝ := fun n v => max 0 (jetB_53d d S γ (c n v)
      (P.svL_53d S (fun b => v (Fin.castSucc b))) (fun b => v (Fin.castSucc b)) (Kp n))
  let Q : ∀ n, (Fin (K n) → E) → (Fin (q + 1) → ℝ) → ℝ := fun n y v =>
    v ⬝ᵥ (P.infoF_55f L K xd Δ hΔ σ0sq hσ n y *ᵥ v)
  have hQc : ∀ n v, Continuous fun y => Q n y v := fun n v =>
    continuous_const.dotProduct ((P.continuous_info_55f L K xd Δ hΔ σ0sq hσ n).matrix_mulVec continuous_const)
  let Fail : ℕ → ∀ n, Set (Fin (K n) → E) := fun J n =>
    {y | ∃ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 ∧ Q n y v < 1 / ((J : ℝ) + 1) * B n v}
  obtain ⟨J, hJ⟩ := splice_55f (fun n => {x' | MLEJets.Part1Lower.LprAt_55f m K₁ (h n) CW (κd n) x'}) Fail
    (by
      rintro i j hij n y ⟨v, hv, hy⟩
      refine ⟨v, hv, hy.trans_le (mul_le_mul_of_nonneg_right ?_ (le_max_left _ _))⟩
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    (fun J n => by
      have e : Fail J n = ⋃ v ∈ {v : Fin (q + 1) → ℝ | v (Fin.last q) = 0},
          {y | Q n y v < 1 / ((J : ℝ) + 1) * B n v} := by
        ext y; simp only [Fail, mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [e]
      exact isOpen_biUnion fun v _ => isOpen_lt (hQc n v) continuous_const) xd hreg (by
    intro y hy
    obtain ⟨c', hc', Hy⟩ := P.nlbeta_jet_lower_lprAt_55f L K y Δ hΔ σ0sq hσ hd A hii hK₁i m hmd hβm h hh hh0 κd hκ0 hy
      Kp hKp hKpT hKpN ρ hρT hρK S hSτ γ hγ hCp hpow Cs c g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA hPrat hc₀ hnd
    obtain ⟨J, hJ⟩ := exists_nat_ge (1 / c')
    refine ⟨J, ?_⟩
    filter_upwards [Hy, hB] with n hn hBn
    rintro ⟨v, hv, hlt⟩
    have h1 := hn v hv
    rw [P.info_eq_55f L K xd Δ hΔ σ0sq hσ A n y] at h1
    have h2 : 1 / ((J : ℝ) + 1) ≤ c' := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hc'] at hJ
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (hBn v)
    have h4 : B n v = _ := max_eq_right (hBn v)
    rw [h4] at hlt
    exact absurd (hlt.trans_le (h3.trans h1)) (lt_irrefl _))
  refine ⟨1 / ((J : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hJ] with n hn v hv
  rw [P.info_eq_55f L K xd Δ hΔ σ0sq hσ A n xd]
  by_contra hcon
  refine hn ⟨v, hv, (not_le.1 hcon).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(a) on the noisy model with per-coordinate weights, abstract weights**
(`nlbeta_infoConcl_paper_53d` with `LprAt_55f`). -/
theorem nlbeta_infoConcl_paper_55f (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {K₁ : Set E} (hK₁i : (interior K₁).Nonempty)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 + d)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {CW : ℝ} (κd : ℕ → ℝ) (hκ0 : ∀ n, 0 ≤ κd n)
    (hreg : ∀ᶠ n in atTop, xd n ∈ closure {x' | MLEJets.Part1Lower.LprAt_55f m K₁ (h n) CW (κd n) x'})
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, κd n * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (hSβ : P.iβ ∉ S) (γ : Fin q → ℝ)
    (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (hρP : ∀ b ∈ S, Tendsto (fun n => powW_53d d (γ b) (ρ n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    (hPrat : ∀ b ∈ S, ∀ r0 : ℝ, 0 ≤ r0 →
      Tendsto (fun n => powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    (hND : AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφlow : ∀ᶠ Kf in atTop, ∀ b, cφ * wtK_53d d S γ Kf b ≤
      ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2)
    {ce Cj : ℝ} (hce : 0 < ce)
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin q,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d S γ (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin q, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d S γ (noiseFreq P.β0 (K n)) b) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin q,
      c * wtK_53d d S γ (noiseFreq P.β0 (K n)) b ≤
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b) := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set M := C.toModel A
  set c : ℕ → (Fin (q + 1) → ℝ) → ℝ := fun n v => P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ
  obtain ⟨c₀, hc₀, hnd⟩ := P.hnd_of_nondeg_53d L hd S hSτ hSβ γ (fun b hb => (hγ b hb).1) hCp hpow hND hcφ
    hφlow Kp ρ hKpT (hρT.eventually_ge_atTop 1) hρK hρr hρP
  obtain ⟨c', hc', hjet⟩ := P.nlbeta_jet_lower_closure_55f L K xd Δ hΔ σ0sq hσ hd A hii hK₁i m hmd hβm h hh hh0 κd hκ0 hreg Kp hKp
    hKpT hKpN ρ hρT hρK S hSτ γ hγ hCp hpow Cs c g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA hPrat hc₀ hnd
  have hN : ∀ n, 0 ≤ noiseFreq P.β0 (K n) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨c'', hc'', hlow⟩ := hlow_of_jet_53d (d := d) (fun n => M.Info n 0 M.η0) P.iτ P.iβ S hSτ hSβ P.τβ γ
    (fun b hb => (hγ b hb).1) (fun n => noiseFreq P.β0 (K n)) Kp (fun n => (M.N n : ℝ))
    (fun n => 2 * (L n - Real.log (Kp n))) c hc' hcK hce hN (fun n => Nat.cast_nonneg _)
    (fun n v => by simp only [c, yK, ite_true]; ring) hLK hKpN' hjet hee hcross
  set w : ℕ → Fin (q + 1) → ℝ := fun n a =>
    Fin.lastCases (M.N n : ℝ) (fun b => wtK_53d d S γ (noiseFreq P.β0 (K n)) b) a
  have hw0 : ∀ n a, 0 ≤ w n a := fun n a => by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [w, Fin.lastCases_last]; exact Nat.cast_nonneg _
    · simp only [w, Fin.lastCases_castSucc, wtK_53d]; split_ifs
      · exact powW_nonneg_53d _ _
      · exact pow_nonneg (hN n) d
  refine ⟨?_, c'', hc'', ?_⟩
  · refine P.nlbeta_infoConcl L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK w (C := max Cj (1 / (2 * σ0sq ^ 2))) hc''
      (fun n => by simp only [w, Fin.lastCases_castSucc, wtK_53d, ite_eq_right hSτ])
      (fun n => by simp only [w, Fin.lastCases_castSucc, wtK_53d, ite_eq_right hSβ]) hw0 hlow ?_
    filter_upwards [hupJ] with n hu a haτ haβ
    refine Fin.lastCases ?_ (fun b hτ hβ => ?_) a haτ haβ
    · intro _ _
      have h := (C.nlnoise_finite A n).1.2.1
      simp only [w, Fin.lastCases_last]
      have hle : M.Info n 0 M.η0 (Fin.last q) (Fin.last q) ≤ (M.N n : ℝ) / (2 * σ0sq ^ 2) := by
        have : C.σ0sq = σ0sq := rfl
        have he : C.e = Fin.last q := rfl
        rw [this, he] at h
        linarith
      refine hle.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    · have hb1 : b ≠ P.iτ := fun h => hτ (by rw [h])
      have hb2 : b ≠ P.iβ := fun h => hβ (by rw [h])
      have hw' : 0 ≤ w n (Fin.castSucc b) := hw0 n _
      simp only [w, Fin.lastCases_castSucc] at hw' ⊢
      exact (hu b hb1 hb2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw')
  · filter_upwards [hlow] with n hn b
    have h1 := hn (Pi.single (Fin.castSucc b) 1)
    have hsum : ∑ a, (Pi.single (Fin.castSucc b) (1 : ℝ) : Fin (q + 1) → ℝ) a ^ 2 *
        Fin.lastCases ((M.N n : ℕ) : ℝ) (fun b => wtK_53d d S γ (noiseFreq P.β0 (K n)) b) a =
        wtK_53d d S γ (noiseFreq P.β0 (K n)) b := by
      rw [Finset.sum_eq_single (Fin.castSucc b)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hquad : (Pi.single (Fin.castSucc b) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
        (M.Info n 0 M.η0 *ᵥ Pi.single (Fin.castSucc b) 1) = M.Info n 0 M.η0 (Fin.castSucc b) (Fin.castSucc b) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsum, hquad] at h1
    exact h1

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), general jet, both design classes** (`LprDesign_55f`). -/
theorem nlbeta_a_55f (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (hLR : LprDesign_55f P.β0 βhi K xd)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    P.NlBetaA_55a L K xd Δ hΔ σ0sq hσ γ A := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by linarith
  obtain ⟨m, hmd, hβm, -, ham, K₁, hK₁i, CW, κ₀, hf, hκ₀, hh, hh0, hrate, -, hreg⟩ := hLR
  obtain ⟨hKp1, hKpT, hKpN', hLK, hKpp⟩ := P.Kp_facts_55a L K hd hL hK
  set Kp : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1 ^ (1 / (2 * P.β0))
  have hKp0 : ∀ n, 0 < Kp n := fun n => lt_of_lt_of_le one_pos (hKp1 n)
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have ha1 : 0 < 1 - closeExp d m := by
    have : 0 < d / (2 * P.β0) := by positivity
    linarith
  set δ : ℝ := ((1 - closeExp d m) / d - 1 / (2 * P.β0)) / (1 - closeExp d m)
  have hδ : 0 < δ := by
    refine div_pos ?_ ha1
    have h3 : (d : ℝ) / (2 * P.β0) < 1 - closeExp d m := by linarith
    have h4 : (d : ℝ) < (1 - closeExp d m) * (2 * P.β0) := by rwa [div_lt_iff₀ (by positivity)] at h3
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hdR]
    linarith
  have hKp : ∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m)) := by
    filter_upwards [hrate δ hδ, hKR.eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h2' := Real.rpow_le_rpow_of_nonpos (hh n) hn (neg_nonpos.2 ha1.le)
    rw [← Real.rpow_mul h0.le] at h2'
    have hexp : (-(1 / (d : ℝ)) + δ) * -(1 - closeExp d m) = 1 / (2 * P.β0) := by
      simp only [δ]; field_simp; ring
    rw [hexp] at h2'
    simpa only [Kp, max_eq_left hn1'] using h2'
  have hKpN : ∀ᶠ n in atTop, κ₀ / ((K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * P.β0) ≤ κ₀ * 2 ^ (2 * P.β0) := by
    filter_upwards [hKR.eventually_ge_atTop 1] with n hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h1 := hKpp n
    rw [max_eq_left hn1'] at h1
    calc κ₀ / ((K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * P.β0)
        ≤ κ₀ / ((K n : ℕ) : ℝ) * (2 ^ (2 * P.β0) * ((K n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hκ₀ h0.le)
      _ = κ₀ * 2 ^ (2 * P.β0) := by field_simp
  obtain ⟨hρT, hρK, hρr⟩ := rhoLog_55a (d := d) hd hKpT
  obtain ⟨M, g', mm, o, hM, hgm, hmm, hom, henv, hcg, hmlow, hmA, hoA⟩ :=
    NlBetaAss_52m.envGen_55a P hd h hF L Kp hKp0
  obtain ⟨cφ, hcφ, hφlow⟩ := NlBetaAss_52m.phiK_low_gen_55a P hd h
  obtain ⟨hcross, Cj, hupJ⟩ := NlBetaAss_52m.cross_up_55a P L K xd Δ hΔ σ0sq hσ h hd hL hD hxD A hK
  have hγ : ∀ b ∈ P.powS_55a, 0 ≤ γ b ∧ 2 * γ b ≤ d := fun b _ => NlBetaAss_52m.gam_55a P h b
  exact P.nlbeta_infoConcl_paper_55f L K xd Δ hΔ σ0sq hσ hd hL hD hxD hK₁i A hK
    (NlBetaAss_52m.slowVar_f0_53c P h) m hmd hβm hf hh hh0 _
    (fun n => div_nonneg hκ₀ (Nat.cast_nonneg _)) hreg Kp hKp hKpT hKpN one_pos hKpN' hLK _ hρT hρK
    hρr P.powS_55a P.tau_powS_55a P.beta_powS_55a γ hγ h.C_nonneg_52m (NlBetaAss_52m.pow_score_55a P h)
    (fun b hb => powW_logRho_ratio_53d hd (hγ b hb).1 (hγ b hb).2 hKpT)
    (fun b hb r0 hr0 => powLat_ratio_53d hd (hγ b hb).1 (hγ b hb).2 hKpT hρT hρK r0 hr0)
    ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) g' mm o hgm hmm hom henv hcg hM hM.le hmlow hmA hoA
    (NlBetaAss_52m.assNlBetaNondeg_53c P h) hcφ hφlow (ce := 1 / (4 * σ0sq ^ 2)) (by positivity)
    (P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK) hcross hupJ

/-- **`ass:infoeps` for a general jet** (`prop:nlbeta`(a)), both design classes (`LprDesign_55f`). -/
theorem nlbeta_infoEps_55f (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (hLR : LprDesign_55f P.β0 βhi K xd)
    (hK : Tendsto K atTop atTop) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) :=
  P.infoEps_of_a_55a L K xd (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ h hd hL hD hxD (P2Atoms.triv (q + 1) r K) hK
    (P.nlbeta_a_55f L K xd (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ h hF hd hL hD hxD hLR _ hK)

end NlBetaFamily

end MLEJets.NlBeta
