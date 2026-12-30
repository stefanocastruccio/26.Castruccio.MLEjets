import MLEJets.Bridge.P1PropQumle51nD1
import MLEJets.Bridge.QuRemlPaper51x

/-!
# (K) at `η₀` for `repQ` at paper level

The (K)-part of the chain `cor_verify_d_qumle_quasi_D1n` → `final` → `blocks` → `ball` → `qlow`, with
conclusion `HK` of `repQ` on `𝒰(Θ_n,C₀/Lₙ)` instead of the ML expansion (same proofs, the likelihood/far inputs
dropped):

* `hK_qlow_51x` (from the band bound), `hK_ball_51x` (from `ass:nlbeta`(iv) on the ball `|ω| ≤ t/hₙ`);
* **`hK_repQ_paper_51x`**: (K) at `η₀` from the hypotheses of `nlbetaN_near_paper`, `ass:F`(iii) (`QuNearF3w`),
  the gradient clause of `ass:nlbeta`(i) and `ass:nlbeta`(iv) (`hIV`);
* **`prop_qureml_eta0_paper_51x'`** / **`prop_qureml_qu_paper_51x`**: `prop:qureml` with (K) derived.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1
open scoped ENNReal
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

set_option maxHeartbeats 4000000 in
/-- **(K) at `η₀` for `repQ` from the band bound** (the (ID1)-for-`r^≤` part of `cor_verify_d_qumle_qlow_D1n`, same
proof, concluding with `nlbetaN_K`). -/
theorem hK_qlow_51x [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {CG : ℝ} {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (hhK : ∃ ch Ch' : ℝ, 0 < ch ∧ 0 < Ch' ∧ ∀ᶠ n in atTop,
      ch ≤ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ∧ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ≤ Ch')
    {cB CB : ℝ} (hcB : 0 < cB)
    (hBand : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        cB * ((P.cKT L (P.ΔP L Kd x hx) n u (t / h n) ^ 2 + P.dlt L (P.ΔP L Kd x hx) n u P.iβ ^ 2) *
            (t / h n) ^ d + ∑ b, P.BvT L (P.ΔP L Kd x hx) n u b ^ 2 * bSqP d (P.γT γ b) (t / h n)) ≤
          (∫ ω in (closedAnnulus (ρc n) (t / h n) : Set E), P.rTr L Kd x (P.ΔP L Kd x hx) n u
            (P.cpT L (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d)) ((Kd n : ℝ) ^ A0P P.β0 d) ω ^ 2) + CB) :
    HK (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)) := by
  classical
  have hd0 : 0 < d := hd
  obtain ⟨-, hΔ0, -, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ P.ΔP L Kd x hx n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨-, -, hbb, -, -, hbA, -⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => P.ΔP L Kd x hx n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  -- `hₙ⁻¹ ≤ Aₙ` from `hₙKₙ^{1/d} ≥ c_h` and `A₀ > 1/d`
  have hhA : ∀ᶠ n in atTop, (h n)⁻¹ ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
    obtain ⟨ch, Ch', hch, hCh', hhK'⟩ := hhK
    have hβ0 : 0 < P.β0 := by
      have := P.dim_lt
      have : (0 : ℝ) < d := by exact_mod_cast hd0
      linarith
    have hA0d : (d : ℝ)⁻¹ < A0P P.β0 d := by
      have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
      have h2 : 0 < 2 * P.β0 / (d * (8 * bbarP P.β0 d)) := by
        have : (0 : ℝ) < d := by exact_mod_cast hd0
        positivity
      unfold A0P; linarith
    have hpow : Tendsto (fun n => (Kd n : ℝ) ^ (A0P P.β0 d - (d : ℝ)⁻¹)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.2 hA0d)).comp hK
    filter_upwards [hpow.eventually_ge_atTop (1 / ch), hhK'] with n h1 h2
    have hKn : (0 : ℝ) < Kd n := by have := hK1 n; exact_mod_cast (show 0 < Kd n by omega)
    set s := (Kd n : ℝ) ^ ((d : ℝ)⁻¹)
    have hs0 : 0 < s := by positivity
    have hhn := hh n
    have e1 : (h n)⁻¹ ≤ s * (1 / ch) := by
      rw [inv_le_iff_one_le_mul₀ hhn]
      have := h2.1
      calc (1 : ℝ) = ch * (1 / ch) := by field_simp
        _ ≤ h n * s * (1 / ch) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have e2 : s * (1 / ch) ≤ s * (Kd n : ℝ) ^ (A0P P.β0 d - (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h1 hs0.le
    have e3 : s * (Kd n : ℝ) ^ (A0P P.β0 d - (d : ℝ)⁻¹) = (Kd n : ℝ) ^ A0P P.β0 d := by
      simp only [s]; rw [← Real.rpow_add hKn]; ring_nf
    linarith
  obtain ⟨-, ⟨ci, hci, Hinfo⟩, -⟩ := P.cor_verify_d_paper_unknown hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff
    hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  obtain ⟨Cu, hCu, Hup⟩ := P.info_diag_le_menv hd0 L Kd x hx hDb hxD hcs hsep hL γ (fun b => (hγ b).1) hsenv
  have hmpos : ∀ᶠ n in atTop, ∀ a, 0 < P.menvβ Kd γ n a := by
    rw [eventually_all]; exact fun a => (P.menvβ_tendsto hd0 Kd γ hγ hK a).eventually_gt_atTop 0
  obtain ⟨ch, Ch', hch, hCh', hhK'⟩ := hhK
  have hCF := hN.CF_nonneg
  have hCG := hG.nonneg
  have hBL : 0 ≤ BL := (abs_nonneg _).trans (hL 0)
  set Bb := 2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL))
  set Bm := (1 + CF) * RΘ + BH + 2 * Bb
  have hE := Real.exp_pos Bm
  set M := 4 * (Real.exp Bm * (CF + 2)) + Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)
  have hM : 0 < M := by positivity
  set V1 := max (volume.real (ball (0 : E) 1)) 1
  set IS := max (intSConst (volume : Measure E) 2) 1
  set Vb : Fin q → ℝ := fun a => ∫ ω in (closedAnnulus 0 1 : Set E), R1.wP (γ a) ω ^ 2
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ cU CU : ℝ, 0 < cU ∧ ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n, ∃ cp : ℝ, |cp| ≤ Real.exp Bm + 1 ∧
        QuSymEnv P.f0 (P.γT γ) M M (M / (Real.exp Bm * (CF + 1))) ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) cB CB (ρc n)
          (t / h n) (P.rTr L Kd x (P.ΔP L Kd x hx) n u cp ((Kd n : ℝ) ^ A0P P.β0 d)) (cU * ‖u‖ ^ 2 - CU) := by
    intro t ht0 ht2
    set cτ := (t / Ch') ^ d / (Cu * V1)
    set cβ := (t / Ch') ^ d / (Cu * IS)
    set l := max (Ch' / t) 1
    set cb := 1 / (2 * Cu * l ^ d)
    set Mb := BL + |Real.log (ch / t)| + |Real.log (Ch' / t)|
    have hV1 : 1 ≤ V1 := le_max_right _ _
    have hIS : 1 ≤ IS := le_max_right _ _
    have hl1 : 1 ≤ l := le_max_right _ _
    have hcτ : 0 < cτ := by positivity
    have hcβ : 0 < cβ := by positivity
    have hcb : 0 < cb := by positivity
    have hcQ := cQf_pos (Bm := Bm) (Mb := Mb) hcτ hcβ hcb
    have hKt : Tendsto (fun n => t / h n) atTop atTop := by
      have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop
        ht0
      refine this.congr fun n => ?_
      simp only [Function.comp, div_eq_mul_inv]
    have hbs : ∀ᶠ n in atTop, ∀ a, Vb a ≤ bSqP d (γ a) (t / h n) := by
      rw [eventually_all]; intro a
      exact ((bSqP_tendsto_atTop hd0 (hγ a).1 (hγ a).2).comp hKt).eventually_ge_atTop (Vb a)
    refine ⟨cB * cQf Bm Mb cτ cβ cb, CB, by positivity, ?_⟩
    filter_upwards [hBand t ht0 ht2, hhA, hKt.eventually_ge_atTop 1, hρT.eventually_ge_atTop 2, hhK', Hinfo,
      hmpos, hbs] with n hn hA1 hK1' hρ2 hhn hinf hmp hbsn u hu
    have hu' : u ∈ P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := by
      refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
      unfold cutP; gcongr; linarith
    have hhn0 := hh n
    have hKA : 3 / 2 * (t / h n) ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
      have : 3 / 2 * (t / h n) ≤ (h n)⁻¹ := by
        rw [div_eq_mul_inv]
        have hi : 0 < (h n)⁻¹ := inv_pos.2 hhn0
        have h3 : 3 / 2 * t ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right h3 hi.le
        calc 3 / 2 * (t * (h n)⁻¹) = 3 / 2 * t * (h n)⁻¹ := by ring
          _ ≤ 1 * (h n)⁻¹ := this
          _ = _ := one_mul _
      linarith
    have hA0 : (0 : ℝ) ≤ (Kd n : ℝ) ^ A0P P.β0 d := by positivity
    -- scales
    set K := t / h n with hKdef
    have hK0 : 0 < K := by positivity
    have hKd1 : (1 : ℝ) ≤ Kd n := by exact_mod_cast hK1 n
    set s := (Kd n : ℝ) ^ ((d : ℝ)⁻¹) with hsdef
    have hs0 : 0 < s := by positivity
    have hsd : s ^ d = Kd n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd0.ne'
    have hKs : t / Ch' * s ≤ K := by
      simp only [hKdef]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hCh' hhn0]
      have := hhn.2
      nlinarith
    have hsK : s ≤ l * K := by
      have h1 : s ≤ Ch' / t * K := by
        have := hKs
        rw [div_mul_eq_mul_div, div_le_iff₀ hCh'] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ ht0]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le)
    have hKd : (t / Ch') ^ d * (Kd n : ℝ) ≤ K ^ d := by
      rw [← hsd, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hKs d
    -- the norming
    have hI : ∀ a, 0 < P.Iβ L Kd x hx n a a := fun a => lt_of_lt_of_le (mul_pos hci (hmp a)) (hinf.1 a)
    have hΔsq : ∀ a, P.ΔP L Kd x hx n a ^ 2 = 1 / P.Iβ L Kd x hx n a a := fun a => by
      simp only [ΔP]; rw [div_pow, one_pow, Real.sq_sqrt (hI a).le]
    have hIup := Hup n (hK1 n)
    have hlow : ∀ a, 1 / (Cu * P.menvβ Kd γ n a) ≤ P.ΔP L Kd x hx n a ^ 2 := fun a => by
      rw [hΔsq]
      exact one_div_le_one_div_of_le (hI a) (hIup a)
    have hτ : cτ ≤ K ^ d * P.ΔP L Kd x hx n P.iτ ^ 2 := by
      have hm := P.menvβ_tau hd0 Kd γ n
      have hmle : P.menvβ Kd γ n P.iτ ≤ Kd n * V1 := by
        rw [hm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      have h1 : 1 / (Cu * (Kd n * V1)) ≤ P.ΔP L Kd x hx n P.iτ ^ 2 :=
        (one_div_le_one_div_of_le (mul_pos hCu (hmp _)) (mul_le_mul_of_nonneg_left hmle hCu.le)).trans (hlow _)
      calc cτ = (t / Ch') ^ d * Kd n * (1 / (Cu * (Kd n * V1))) := by
            simp only [cτ]; field_simp
        _ ≤ K ^ d * P.ΔP L Kd x hx n P.iτ ^ 2 := mul_le_mul hKd h1 (by positivity) (by positivity)
    have hβ : cβ ≤ K ^ d * P.ΔP L Kd x hx n P.iβ ^ 2 := by
      have hmle : P.menvβ Kd γ n P.iβ ≤ Kd n * IS := by
        refine (P.menvβ_beta_le hd Kd γ (hK1 n)).trans ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      have h1 : 1 / (Cu * (Kd n * IS)) ≤ P.ΔP L Kd x hx n P.iβ ^ 2 :=
        (one_div_le_one_div_of_le (mul_pos hCu (hmp _)) (mul_le_mul_of_nonneg_left hmle hCu.le)).trans (hlow _)
      calc cβ = (t / Ch') ^ d * Kd n * (1 / (Cu * (Kd n * IS))) := by
            simp only [cβ]; field_simp
        _ ≤ K ^ d * P.ΔP L Kd x hx n P.iβ ^ 2 := mul_le_mul hKd h1 (by positivity) (by positivity)
    have hb : ∀ a, a ≠ P.iτ → a ≠ P.iβ → cb ≤ P.ΔP L Kd x hx n a ^ 2 * bSqP d (γ a) K := by
      intro a h1 h2
      have hmle := P.menvβ_pow_le Kd γ (fun b => (hγ b).1) h1 h2 hl1 hK1' hsK
      have hV0 : 0 ≤ Vb a := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
      have hB := hbsn a
      have hBpos : 0 < bSqP d (γ a) K := by
        have := mul_pos hci (hmp a)
        have hle : P.menvβ Kd γ n a ≤ l ^ d * (Vb a + bSqP d (γ a) K) := hmle
        rcases (bSqP_nonneg' (d := d) (γ a) K).lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          rw [← heq] at hle hB
          have hVb : Vb a = 0 := le_antisymm hB hV0
          rw [hVb] at hle
          simp at hle
          linarith [hmp a]
      have hden : 0 < Cu * P.menvβ Kd γ n a := mul_pos hCu (hmp a)
      have h3 : Cu * P.menvβ Kd γ n a ≤ Cu * (l ^ d * (2 * bSqP d (γ a) K)) := by
        refine mul_le_mul_of_nonneg_left (hmle.trans ?_) hCu.le
        exact mul_le_mul_of_nonneg_left (by simp only [Vb] at hB ⊢; linarith) (by positivity)
      have h4 : 1 / (Cu * (l ^ d * (2 * bSqP d (γ a) K))) ≤ P.ΔP L Kd x hx n a ^ 2 :=
        (one_div_le_one_div_of_le hden h3).trans (hlow a)
      calc cb = 1 / (Cu * (l ^ d * (2 * bSqP d (γ a) K))) * bSqP d (γ a) K := by
            simp only [cb]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hBpos.le
    have hMb : |L n - Real.log K| ≤ Mb := by
      have h1 := hL n
      have hls : Real.log (Kd n) / d = Real.log s := by
        rw [hsdef, Real.log_rpow (by positivity)]; field_simp
      have hsK' : s / K = h n * s / t := by simp only [hKdef]; field_simp
      have hlo : ch / t ≤ s / K := by
        rw [hsK']; exact div_le_div_of_nonneg_right (by linarith [hhn.1, mul_comm (h n) s]) ht0.le
      have hhi : s / K ≤ Ch' / t := by
        rw [hsK']; exact div_le_div_of_nonneg_right (by linarith [hhn.2, mul_comm (h n) s]) ht0.le
      have hl1' : Real.log (ch / t) ≤ Real.log (s / K) := Real.log_le_log (by positivity) hlo
      have hl2' : Real.log (s / K) ≤ Real.log (Ch' / t) := Real.log_le_log (by positivity) hhi
      have hlog : Real.log s - Real.log K = Real.log (s / K) := (Real.log_div hs0.ne' hK0.ne').symm
      have habs : |Real.log (s / K)| ≤ |Real.log (ch / t)| + |Real.log (Ch' / t)| := by
        rw [abs_le]; constructor
        · have := neg_abs_le (Real.log (ch / t)); have := abs_nonneg (Real.log (Ch' / t)); linarith
        · have := le_abs_self (Real.log (Ch' / t)); have := abs_nonneg (Real.log (ch / t)); linarith
      have e : L n - Real.log K = (L n - Real.log (Kd n) / d) + (Real.log s - Real.log K) := by rw [hls]; ring
      rw [e, hlog]
      refine (abs_add_le _ _).trans ?_
      simp only [Mb]; linarith
    have hQ := P.Q_lower L (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' (hbA n) hK1' (by linarith) hcτ hcβ hcb
      hτ hβ hb hMb
    have hid : cB * cQf Bm Mb cτ cβ cb * ‖u‖ ^ 2 - CB ≤
        ∫ ω in (closedAnnulus (ρc n) K : Set E), P.rTr L Kd x (P.ΔP L Kd x hx) n u
          (P.cpT L (P.ΔP L Kd x hx) n u ((Kd n : ℝ) ^ A0P P.β0 d)) ((Kd n : ℝ) ^ A0P P.β0 d) ω ^ 2 := by
      have := mul_le_mul_of_nonneg_left hQ hcB.le
      have hn' := hn u hu
      linarith
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcp⟩ := P.decomp_rTr L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu'
      hA0 (hbA n)
    exact ⟨_, hcp, P.quSymEnv_rTr L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' hA0 (hbA n)
      (P.quRemEnv_of_band hd L Kd x (P.ΔP L Kd x hx) γ hγ hN hG (cutP (2 * C0) L) hu' (hbA n) hK1' hKA hρ2
        (hn u hu) hid)⟩
  have hID1 : P.ID1Trunc L Kd x (P.ΔP L Kd x hx) Wh (fun n => (Kd n : ℝ) ^ A0P P.β0 d)
      (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)) :=
    P.id1Trunc_of_quSymEnv' hd L Kd x hx _ Wh _ _ hii hDci h hh hh0 hfillc ρc hρT hρK (P.γT γ)
      (P.γT_bounds γ hγ) hM.le hM.le (div_pos hM (mul_pos hE (by linarith : (0 : ℝ) < CF + 1))) hcB key
  obtain ⟨-, hF1x, -, -, -, -, -, -, -, -⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ
    hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv
    hHi hH₁ hH₁c hH₁n Wh (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)
  obtain ⟨-, hbnx, hbbx, hsx, hAx, -, hratex, -, -, -⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => P.ΔP L Kd x hx n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  have hUsub : ∀ᶠ n in atTop, P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n ⊆
      P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := Eventually.of_forall fun n u hu => by
    refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
    unfold cutP; gcongr; linarith
  obtain ⟨c', C', hc', hKL⟩ := P.nlbetaN_K hd0 L Kd x (P.ΔP L Kd x hx) hN hcs hx hK1 hsep (cutP (2 * C0) L)
    (pbar := 4 * (2 * bbarP P.β0 d + bbarP P.β0 d)) hbbx.le (by linarith) hsx hbnx _
    (hAx.eventually_ge_atTop 1) hratex Wh _ _ _ _ _ hF1x hUsub hID1
  exact ⟨c', C', hc', hKL⟩


set_option maxHeartbeats 4000000 in
/-- **(K) at `η₀` for `repQ` from `ass:nlbeta`(iv) on the ball** (the (K)-part of `cor_verify_d_qumle_ball_D1n`,
same proof). -/
theorem hK_ball_51x [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {CG : ℝ} {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (hhK : ∃ ch Ch' : ℝ, 0 < ch ∧ 0 < Ch' ∧ ∀ᶠ n in atTop,
      ch ≤ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ∧ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ≤ Ch')
    (hρ1 : ∀ t : ℝ, 0 < t → Tendsto (fun n => ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2 / (t / h n) ^ d)
      atTop (𝓝 0))
    (hρ2 : ∀ t : ℝ, 0 < t → ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      Tendsto (fun n => ρc n ^ d / bSqP d (γ a) (t / h n)) atTop (𝓝 0))
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (t / h n) ≤
          (∫ ω in closedBall (0 : E) (t / h n),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4) :
    HK (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)) := by
  classical
  have hd0 : 0 < d := hd
  obtain ⟨-, hΔ0, -, -, hβA⟩ := P.nlbetaN_norming hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad
    hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL
  have hΔnn : ∀ n a, 0 ≤ P.ΔP L Kd x hx n a := fun n a => by simp only [ΔP]; positivity
  obtain ⟨-, -, hbb, -, -, hbA, -⟩ :=
    P.rates_paper hd0 L Kd hK hK1 hL (fun n => P.ΔP L Kd x hx n P.iβ) (fun n => hΔnn n P.iβ) hβA hC0
  have hhA : ∀ᶠ n in atTop, (h n)⁻¹ ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
    obtain ⟨ch, Ch', hch, hCh', hhK'⟩ := hhK
    have hβ0 : 0 < P.β0 := by
      have := P.dim_lt
      have : (0 : ℝ) < d := by exact_mod_cast hd0
      linarith
    have hA0d : (d : ℝ)⁻¹ < A0P P.β0 d := by
      have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
      have h2 : 0 < 2 * P.β0 / (d * (8 * bbarP P.β0 d)) := by
        have : (0 : ℝ) < d := by exact_mod_cast hd0
        positivity
      unfold A0P; linarith
    exact inv_h_le_A Kd hK hK1 h hh hch (hhK'.mono fun n hn => hn.1) hA0d
  have hCF := hN.CF_nonneg
  set Bb := 2 * C0 * (Real.log 2 + A0P P.β0 d * d * (1 + BL))
  set Bm := (1 + CF) * RΘ + BH + 2 * Bb
  have hE := Real.exp_pos Bm
  set V := volume.real (ball (0 : E) 1)
  set Θ := 6 * Real.exp Bm ^ 2 * (2 + CF) ^ 2 * (1 + q) * V / c4
  have hΘ : 0 ≤ Θ := by have : (0 : ℝ) ≤ V := measureReal_nonneg; positivity
  refine P.hK_qlow_51x hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh
    hii hDci h hh hh0 hfillc ρc hρT hρK hG hhK (cB := c4 / (2 * Real.exp Bm ^ 2)) (CB := C4) (by positivity)
    (fun t ht0 ht2 => ?_)
  have hKt : Tendsto (fun n => t / h n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop
      ht0
    refine this.congr fun n => ?_
    simp only [Function.comp, div_eq_mul_inv]
  have hs1 : ∀ᶠ n in atTop, Θ * ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2 ≤ (t / h n) ^ d := by
    filter_upwards [((hρ1 t ht0).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (Θ + 1)))),
      hKt.eventually_ge_atTop 1] with n hn hK1n
    have hKd : 0 < (t / h n) ^ d := by positivity
    rw [div_le_iff₀ hKd] at hn
    have : Θ * (ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2) ≤ Θ * (1 / (Θ + 1) * (t / h n) ^ d) :=
      mul_le_mul_of_nonneg_left hn hΘ
    have h2 : Θ * (1 / (Θ + 1) * (t / h n) ^ d) ≤ (t / h n) ^ d := by
      rw [← mul_assoc, mul_one_div]
      have : Θ / (Θ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    nlinarith
  have hs2 : ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → Θ * ρc n ^ d ≤ bSqP d (γ a) (t / h n) := by
    rw [eventually_all]; intro a
    by_cases h1 : a = P.iτ
    · exact Eventually.of_forall fun n h => absurd h1 h
    by_cases h2 : a = P.iβ
    · exact Eventually.of_forall fun n _ h => absurd h2 h
    filter_upwards [((hρ2 t ht0 a h1 h2).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (Θ + 1)))),
      ((bSqP_tendsto_atTop hd0 (hγ a).1 (hγ a).2).comp hKt).eventually_gt_atTop 0] with n hn hpos' _ _
    have hpos : 0 < bSqP d (γ a) (t / h n) := hpos'
    rw [div_le_iff₀ hpos] at hn
    have : Θ * ρc n ^ d ≤ Θ * (1 / (Θ + 1) * bSqP d (γ a) (t / h n)) := mul_le_mul_of_nonneg_left hn hΘ
    have h3 : Θ * (1 / (Θ + 1) * bSqP d (γ a) (t / h n)) ≤ bSqP d (γ a) (t / h n) := by
      rw [← mul_assoc, mul_one_div]
      have : Θ / (Θ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hb0 : 0 ≤ bSqP d (γ a) (t / h n) := hpos.le
      nlinarith
    linarith
  filter_upwards [hIV t ht0 ht2, hhA, hKt.eventually_ge_atTop 1, hρT.eventually_ge_atTop 0, hρK t ht0, hs1, hs2]
    with n hn hA1 hK1' hρ0 hρKn hs1n hs2n u hu
  have hu' : u ∈ P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L) n := by
    refine ⟨hmargin _ hu.1 (mem_ball_self hρ), hu.2.trans ?_⟩
    unfold cutP; gcongr; linarith
  have hhn0 := hh n
  have hKA : t / h n ≤ (Kd n : ℝ) ^ A0P P.β0 d := by
    have : t / h n ≤ (h n)⁻¹ := by
      rw [div_eq_mul_inv]
      have hi : 0 < (h n)⁻¹ := inv_pos.2 hhn0
      have h3 : t ≤ 1 := by linarith
      calc t * (h n)⁻¹ ≤ 1 * (h n)⁻¹ := mul_le_mul_of_nonneg_right h3 hi.le
        _ = _ := one_mul _
    linarith
  exact P.band_of_ball hd L Kd x (P.ΔP L Kd x hx) γ hN (cutP (2 * C0) L) hu' (hbA n) hK1' hKA hρ0 hρKn hc4
    hs1n (fun a h1 h2 => hs2n a h1 h2) (hn u hu)


set_option maxHeartbeats 1000000 in
/-- **(K) at `η₀` for `repQ` at paper level** (`prop:kl-ID` with truncation): under the hypotheses of
`nlbetaN_near_paper`, `ass:F`(iii) at every point (`QuNearF3w`), the gradient clause of `ass:nlbeta`(i) on
`Θ_c × H` and `ass:nlbeta`(iv) on the near set (`hIV`), `𝒦ₙ(u,η₀) ≥ c|u|² − C` on `𝒰(Θ_n,C₀/Lₙ)` (both
directions). The (K)-part of `cor_verify_d_qumle_quasi_D1n` (same derivation of `SlowVar f₀`, `hₙ`, `ρₙ`). -/
theorem hK_repQ_paper_51x [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG) {G : ℝ}
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4) :
    HK (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)) := by
  have hd0 : 0 < d := hd
  have hii : SlowVar P.f0 := MLEJets.Bridge.slowVar_of_gradLog (ℓ0 := fun ω => P.ℓ P.ϑ0 P.η0 ω) Lω hCL hLd hLb
  set Cm := max Ch 1
  have hCm : 1 ≤ Cm := le_max_right _ _
  have hCm0 : 0 < Cm := by linarith
  set sK : ℕ → ℝ := fun n => (Kd n : ℝ) ^ ((d : ℝ)⁻¹)
  have hKn : ∀ n, (1 : ℝ) ≤ Kd n := fun n => by exact_mod_cast hK1 n
  have hsK : ∀ n, 0 < sK n := fun n => Real.rpow_pos_of_pos (by linarith [hKn n]) _
  set h : ℕ → ℝ := fun n => Cm * (sK n)⁻¹
  have hh : ∀ n, 0 < h n := fun n => mul_pos hCm0 (inv_pos.2 (hsK n))
  have hsKt : Tendsto sK atTop atTop := (tendsto_rpow_atTop (by positivity)).comp hK
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := hsKt.inv_tendsto_atTop.const_mul Cm
    simpa using this
  have hneg : ∀ n, (Kd n : ℝ) ^ (-(1 / (d : ℝ))) = (sK n)⁻¹ := fun n => by
    simp only [sK]; rw [one_div, Real.rpow_neg (by linarith [hKn n])]
  have hfillc : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ h n := by
    filter_upwards [hfill] with n hn y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    rw [hneg]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.2 (hsK n)).le
  have hhK : ∃ ch Ch' : ℝ, 0 < ch ∧ 0 < Ch' ∧ ∀ᶠ n in atTop,
      ch ≤ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ∧ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ≤ Ch' := by
    refine ⟨Cm, Cm, hCm0, hCm0, Eventually.of_forall fun n => ?_⟩
    have e : h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) = Cm := by
      simp only [h]; rw [mul_assoc, inv_mul_cancel₀ (hsK n).ne', mul_one]
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  have hIV' : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (t / h n) ≤
          (∫ ω in closedBall (0 : E) (t / h n),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4 := by
    intro t ht0 ht2
    have hs0 : 0 < t / Cm := div_pos ht0 hCm0
    have hs2 : t / Cm ≤ 1 / 2 := (div_le_self ht0.le hCm).trans ht2
    filter_upwards [hIV (t / Cm) hs0 hs2] with n hn u hu
    have e : t / h n = t / Cm * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) := by
      simp only [h, sK]; field_simp
    rw [e]; exact hn u hu
  obtain ⟨ρc, hρT, hρK, hρ1, hρ2⟩ := exists_rho hd γ hγ h hh hh0
  have hdl : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → DifferentiableAt ℝ (P.ℓ θ P.η0) ω := fun θ hθ ω _ =>
    (hgradAll θ hθ P.η0 hN.η0mem).1 ω
  exact P.hK_ball_51x hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh
    hii hK₂ h hh hh0 hfillc ρc hρT hρK (P.quNearG_of_F3w hN.conv hN.mem0 γ (fun b => (hγ b).1) hF3 hdl) hhK hρ1
    (fun t ht a _ _ => hρ2 t ht a) hc4 hIV'

open MLEJets.MeanE MLEJets.FarBlocks

set_option maxHeartbeats 1000000 in
/-- **`prop:qureml` on quasi-uniform designs at paper level, general closed `H₁`** (REML and profile maximisers over
`{u : ϑ(n,u) ∈ Θₙ} × H₁`, every `ξ`): `prop_qureml_qu_paper_51x_rem` with (K) at `η₀` derived
(`hK_repQ_paper_51x`, from `ass:F`(iii) and `ass:nlbeta`(iv)). The one named input is the contrast nuisance
remainder `ContrNuisRem` on `H₁` (`thm:lk-main`(c1)–(c2) for the compressed representation, uniformly in `H₁`). -/
theorem prop_qureml_qu_paper_51x [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 1 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG) {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
      (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))) X hX Ac hspan hk)
    (hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)  := by
  have hKL := P.hK_repQ_paper_51x hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin (by linarith : (0 : ℝ) < C0) hHc hHcv hHi hH₁ hH₁c hH₁n Wh
    hF3 hgradAll hc4 hIV
  exact P.prop_qureml_qu_paper_51x_rem hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n hSB hD2c hFarB hMη hgradAll Wh
    hKL X hX Ac hspan hk hDm hrem

set_option maxHeartbeats 1000000 in
/-- **`prop:qureml` on quasi-uniform designs at paper level, nuisance known (`H₁ = {η₀}`)**: REML and profile
maximisers over `{u : ϑ(n,u) ∈ Θₙ} × {η₀}`, every `ξ`, satisfy `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, under the
hypotheses of `nlbetaN_near_paper`, `ass:F`(iii) (`QuNearF3w`) and the `C²` clause at `η₀`, `ass:nlbeta`(iii)–(iv)
(`QuFarB`, `hIV`), the gradient clause of `ass:nlbeta`(i), the nuisance clauses of `ass:scorebounds` (`QuNuisSB`)
and the design/contrast data. **No non-paper input.** -/
theorem prop_qureml_eta0_paper_51x [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 1 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty)
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H ({P.η0} : Set (P2Vec r)) βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG) {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
      (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))) X hX Ac hspan hk) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) ({P.η0} : Set (P2Vec r)) S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)   := by
  have hKL := P.hK_repQ_paper_51x hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin (by linarith : (0 : ℝ) < C0) hHc hHcv hHi (singleton_subset_iff.2 hN.η0mem) isClosed_singleton (singleton_nonempty _) Wh
    hF3 hgradAll hc4 hIV
  exact P.prop_qureml_eta0_paper_51x_K hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hSB hD2c hFarB hMη hgradAll Wh
    hKL X hX Ac hspan hk hDm

end NlBetaFamily

end MLEJets.NlBeta
