import MLEJets.Bridge.P2CFarHPaper_53a
import MLEJets.Bridge.RemlAffKFix0b_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model: the far region of the contrasts (53f)

Paper: `supp/tool_far.tex` (thm:far-U(c), lem:far-contrast), `supp/part2.tex` l.625–629.

* `affK_blocksCev_H_53f`: the block data (`affK_blocksEv_H_53a` with (FR2) from `affK_hFR2H_52w`), as a
  statement (the body of `affK_FarH_53a` before `P2FarBlocksCev.farBound`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **Block data for the far region of the (c) model over a compact `H ∋ η₀`** (the content of `affK_FarH_53a`
before `P2FarBlocksCev.farBound`). -/
theorem affK_blocksCev_H_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDi : (interior D).Nonempty)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) :
    P2FarBlocksCev (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss
      (P2far (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (fun n => {v : P2Vec (2 + 1) |
          rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) H)
      (Fin 4 → ℤ) (Fin d → ℤ) L d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by linarith
  have hdβ : (d : ℝ) < 2 * β0 := by linarith
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hΔpos : ∀ n b, 0 < Δ n b := P.natΔ_pos L K xd σ0sq
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  -- the range of `a` on `H`
  obtain ⟨ηl, hηl, hmin⟩ := hHc.exists_isMinOn ⟨η0, hη0⟩ haH
  obtain ⟨ηu, hηu, hmax⟩ := hHc.exists_isMaxOn ⟨η0, hη0⟩ haH
  set alo : ℝ := a ηl
  set ahi : ℝ := a ηu
  have halo : 0 < alo := ha ηl
  have hHa : ∀ η ∈ H, alo ≤ a η ∧ a η ≤ ahi := fun η hη => ⟨hmin hη, hmax hη⟩
  have hahi : alo ≤ ahi := (hHa η0 hη0).1.trans (hHa η0 hη0).2
  -- the LPR degree `m` and `κ₁`
  have hgap : 0 < 1 / (d : ℝ) - 1 / (2 * β0) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hd0 hdβ
  obtain ⟨m, hm'⟩ := exists_nat_gt (max ((d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0))) (β0 + bhi))
  have hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)) := by
    have h1 : (d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0)) < m + 1 := by
      linarith [le_max_left ((d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0))) (β0 + bhi)]
    rwa [div_lt_iff₀ hgap] at h1
  have hβmB : 2 * (β0 + bhi) < 2 * (m : ℝ) + 2 + d := by
    linarith [le_max_right ((d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0))) (β0 + bhi)]
  have hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d := by linarith
  set κ₁ : ℝ := 1 / β0
  have hκ₁ : 1 < 2 * β0 * κ₁ := by simp only [κ₁]; field_simp; norm_num
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  -- taper and ball
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hrr : 0 < ε / 4 := by positivity
  have hDc : Metric.closedBall c (2 * (ε / 4)) ⊆ D := fun y hy =>
    interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hy))
  obtain ⟨χ, hχ, hne, h1, hsupp, hχK⟩ := exists_taper_ball_cube c hrr
  have hLχ : (0 : ℝ) < 2 * (ε / 4) := by positivity
  set Lχ : ℝ := 2 * (ε / 4)
  have hsp : ∀ᶠ n in atTop, 0 < 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ∧
      2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ≤ 4 * Real.pi / Lχ * L n := by
    filter_upwards [hLt.eventually (eventually_ge_atTop 1)] with n hn
    have hc0 : (0 : ℝ) < ((⌈L n⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈L n⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hc1 : ((⌈L n⌉₊ : ℕ) : ℝ) ≤ 2 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L n by linarith)
      linarith
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hLχ]
    nlinarith [Real.pi_pos]
  -- the far centres in the four-parameter family
  set PS : ℕ → Set (Fin 4 → ℝ) := fun n => phiH_52w a Δ σ0sq n '' affAfH_53a Δ σ0sq L Θr H n with hPSdef
  have hPSv : ∀ n, ∀ p ∈ PS n, -blo ≤ p 1 ∧ p 1 ≤ bhi ∧ alo ≤ p 3 ∧ p 3 ≤ ahi ∧ 0 ≤ p 2 ∧ p 2 ≤ shi := by
    rintro n _ ⟨θ, hθ, rfl⟩
    obtain ⟨e0, e1, e2, e3⟩ := phiH_52w_apply a Δ σ0sq n θ
    have h := hΘr _ hθ.2.1
    have r1 : rawV Δ σ0sq L n θ.1 1 = affRaw Δ σ0sq n θ.1 1 := by simp [rawV]
    have r2 : rawV Δ σ0sq L n θ.1 2 = affRaw Δ σ0sq n θ.1 2 := by simp [rawV]
    rw [r1, r2] at h
    rw [e1, e2, e3]
    exact ⟨h.2.2.1, h.2.2.2.1, (hHa _ hθ.1).1, (hHa _ hθ.1).2, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩
  have hneF : ∀ᶠ n in atTop, (affAfH_53a Δ σ0sq L Θr H n).Nonempty :=
    (rawV_far_nonempty η0 hΔpos hLt hΘ0).mono fun n ⟨θ, h1, h2, h3⟩ => ⟨θ, h1 ▸ hη0, h2, h3⟩
  have hshi : 0 ≤ shi := by
    obtain ⟨n0, hn0⟩ := hneF.exists
    obtain ⟨θ, hθ⟩ := hn0
    have := hΘr _ hθ.2.1
    linarith [this.2.2.2.2.1, this.2.2.2.2.2]
  have hBd : (d : ℝ) < 2 * (β0 - blo) := by (have := Wq.pos; have := Wq.lt; linarith)
  have hUp := affK_hUpH_52w τ0 hd L K xd hL hK hCh hblo halo hBd (PS := PS)
    (fun n p hp => ⟨(hPSv n p hp).1, (hPSv n p hp).2.1, (hPSv n p hp).2.2.1, (hPSv n p hp).2.2.2.1⟩) hκ₁ hχ hne _
    hLχ h1 hsupp c hχK m hβmB hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd)
  have hκ₃ : (0 : ℝ) ≤ (κ₁ + 2) * d + 4 := by positivity
  have hFR2 := affK_hFR2H_52w a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hK hCh hfill hshi (PS := PS)
    (fun n p hp => ⟨(hPSv n p hp).2.2.2.2.1, (hPSv n p hp).2.2.2.2.2⟩) hκ₁ hχ hne _
    hLχ h1 hsupp c hrr hχK hDc m hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd) hUp (fun n => rhoH_53a L ((κ₁ + 2) * d + 4) alo ahi (β0 + bhi) β0 d n)
    (rhoH_53a_mem hLt hκ₃ halo (by linarith) hdβ)
  have hblocks := affK_blocksEv_H_53a a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL A0 hK w Cn Θr hblo hbhi hbW
    hslo hΘr halo hahi hHa hneF hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  exact hblocks


end MLEJets.NlBetaW

namespace MLEJets.Bridge.R53f

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Density MLEJets.FarBlocks
open MLEJets.MeanE
open scoped ENNReal

/-- `farDensProb` is monotone in the parameter set. -/
lemma farDensProb_mono_53f {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) (n : ℕ)
    {A A' : Set ((Fin q → ℝ) × N)} (hAA : A ⊆ A') (t : ℝ) : farDensProb C n A t ≤ farDensProb C n A' t := by
  unfold farDensProb
  refine measure_mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  exact hx.trans (biSup_mono fun θ hθ => hAA hθ)

/-- **The far bound of the contrasts from the block data of `cor:far`(c)** (`P2FarBlocksCev`): for mean data `Dm`
whose covariance is that of the block data, there are levels `κₙ ≥ c e^{dLₙ}Lₙ^{-p}` and sets `Afₙ` containing the
far set with `farDensProb(AᵀΣA) n Afₙ (κₙ/2) → 0` (`farDensProb_contrast_tendsto_of_blocks` on the mean data shifted
by the threshold `n₀`). -/
theorem contr_far_of_P2blocks_53f {q r : ℕ} {Dg : P2GaussCovData q r} {far : ℕ → Set (P2Vec q × P2Vec r)}
    {ι κ' : Type} [DecidableEq κ'] {L : ℕ → ℝ} {d : ℕ} (h : P2FarBlocksCev Dg far ι κ' L d) {r₀ : ℕ}
    (Dm : MeanData Dg.N q (P2Vec r) r₀) (hC : ∀ n u η, Dm.C.Sig n u η = Dg.farCov.Sig n u η)
    (hη : Dm.C.η₀ = Dg.farCov.η₀) (hL : Tendsto L atTop atTop) (hd : 1 ≤ d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    (hN : ∀ᶠ n in atTop, (Dg.N n : ℝ) = Real.exp (2 * β₀ * L n)) :
    ∃ (κ : ℕ → ℝ) (Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)) (cκ pκ : ℝ), 0 < cκ ∧
      (∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n) ∧
      (∀ᶠ n in atTop, cκ * Real.exp (d * L n) * L n ^ (-pκ) ≤ κ n) ∧
      Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0) := by
  obtain ⟨c₀, Af, κ₁, κ₃, η, cm, C', Cδ, Cε, CN, hc₀, hcm, hC', hCδ, hCε, hCN, hη', hκ₁, hκ₃, hA, hev⟩ := h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hN)
  have H0 : ∀ k, _ := fun k => (hn₀ (k + n₀) (Nat.le_add_left _ _)).1
  have HN : ∀ k, (Dg.N (k + n₀) : ℝ) = Real.exp (2 * β₀ * L (k + n₀)) := fun k =>
    (hn₀ (k + n₀) (Nat.le_add_left _ _)).2
  choose B H using H0
  set ρ : ℕ → ℝ := fun k => Real.exp (d * L (k + n₀)) / Dg.N (k + n₀) * L (k + n₀) ^ (-κ₃)
  obtain ⟨hb, hκ, hlog⟩ := GaussianLean.cor_far_budget_c (L := fun k => L (k + n₀))
    (n := fun k => (Dg.N (k + n₀) : ℝ))
    (m := fun k => 2 * ((B k).K.card : ℝ)) (δ := fun k => C' * ρ k * Real.log (Dg.N (k + n₀)))
    (δ' := fun k => Cδ * ρ k * Real.log (Dg.N (k + n₀))) (εb := fun k => (B k).ε + (B k).ε')
    (N := fun k => ((B k).s.card : ℝ)) (ρ := ρ) ((tendsto_add_atTop_iff_nat n₀).2 hL) hd hβ hcm hC' hCδ
    hCε hCN (cA := cA) (CA := CA) cA_pos (by norm_num [CA]) hc₀ hη' hκ₁ hκ₃ HN (fun _ => rfl)
    (fun k => (H k).2.1) (fun _ => rfl) (fun _ => rfl) (fun k => (H k).2.2.2.2.1)
    (fun k => Real.log_nonneg (by exact_mod_cast (B k).hs.card_pos)) (fun k => (H k).2.2.2.2.2)
  have hkap : ∀ k, (B k).kap = cA * c₀ * (2 * ((B k).K.card : ℝ)) / L (k + n₀) ^ 2 := fun k => by
    simp only [FarBlockData.kap, (H k).1]
  have hκ' : Tendsto (fun k => (B k).kap) atTop atTop := by simpa only [hkap] using hκ
  have hlog' : Tendsto (fun k => Real.log ((B k).s.card) / (B k).kap) atTop (𝓝 0) := by
    simpa only [hkap] using hlog
  have hbud : ∀ᶠ k in atTop, (B k).budget := by
    filter_upwards [hb] with k hk'
    unfold FarBlockData.budget
    rw [hkap]
    have hK : 0 ≤ 2 * ((B k).K.card : ℝ) := by positivity
    have h1 : (Dg.N (k + n₀) : ℝ) * (B k).δ ≤ Dg.N (k + n₀) * (C' * ρ k * Real.log (Dg.N (k + n₀))) :=
      mul_le_mul_of_nonneg_left (H k).2.2.1 (by positivity)
    have h2 : cA * (2 * ((B k).K.card : ℝ)) * (B k).δ' ≤ cA * (2 * ((B k).K.card : ℝ)) *
        (Cδ * ρ k * Real.log (Dg.N (k + n₀))) :=
      mul_le_mul_of_nonneg_left (H k).2.2.2.1 (mul_nonneg cA_pos.le hK)
    linarith
  -- the mean data shifted by `n₀`, with the covariance of the block data
  let D'' : MeanData (fun k => Dg.N (k + n₀)) q (P2Vec r) r₀ :=
    { C := Dg.farCov.shift n₀, k := fun k => Dm.k (k + n₀), Mx := fun k => Dm.Mx (k + n₀),
      A := fun k => Dm.A (k + n₀), AM := fun k => Dm.AM (k + n₀), A_inj := fun k => Dm.A_inj (k + n₀),
      M_inj := fun k => Dm.M_inj (k + n₀), card := fun k => Dm.card (k + n₀) }
  have htend := farDensProb_contrast_tendsto_of_blocks D'' (A := fun k => Af (k + n₀)) B hbud hκ' hlog'
  set κ : ℕ → ℝ := fun n => (B (n - n₀)).kap
  have hκs : ∀ k, κ (k + n₀) = (B k).kap := fun k => by
    show (B (k + n₀ - n₀)).kap = (B k).kap
    rw [Nat.add_sub_cancel]
  refine ⟨κ, Af, cA * c₀ * cm, (κ₁ + 2) * d + 2, by have := cA_pos; positivity, hA, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop n₀, hL.eventually_gt_atTop 0] with n hn hLn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + n₀ := ⟨n - n₀, (Nat.sub_add_cancel hn).symm⟩
    rw [hκs, hkap]
    have h1 := (H k).2.1
    have hL2 : (0 : ℝ) < L (k + n₀) ^ 2 := by positivity
    have e : L (k + n₀) ^ (-((κ₁ + 2) * (d : ℝ) + 2)) = L (k + n₀) ^ (-((κ₁ + 2) * (d : ℝ))) / L (k + n₀) ^ 2 := by
      rw [show -((κ₁ + 2) * (d : ℝ) + 2) = -((κ₁ + 2) * (d : ℝ)) - 2 by ring,
        Real.rpow_sub hLn, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, le_div_iff₀ hL2]
    have hc : 0 ≤ cA * c₀ := by have := cA_pos; positivity
    have := mul_le_mul_of_nonneg_left h1 hc
    calc cA * c₀ * cm * Real.exp (d * L (k + n₀)) *
          (L (k + n₀) ^ (-((κ₁ + 2) * (d : ℝ))) / L (k + n₀) ^ 2) * L (k + n₀) ^ 2
        = cA * c₀ * (cm * Real.exp (d * L (k + n₀)) * L (k + n₀) ^ (-((κ₁ + 2) * (d : ℝ)))) := by
          field_simp
      _ ≤ cA * c₀ * (2 * ((B k).K.card : ℝ)) := this
  · refine (tendsto_add_atTop_iff_nat (f := fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) n₀).1 ?_
    have hf : (fun k => farDensProb Dm.contrastCov (k + n₀) (Af (k + n₀)) (κ (k + n₀) / 2)) =
        fun k => farDensProb D''.contrastCov k (Af (k + n₀)) ((B k).kap / 2) := funext fun k => by
      rw [hκs]
      simp only [farDensProb, MeanData.contrastCov, D'', CovData.shift, hC, hη]
    rw [hf]
    exact htend

end MLEJets.Bridge.R53f

namespace MLEJets.Bridge.R53f

open MeasureTheory Matrix

/-- **A crude upper bound for a spectral covariance**: `yᵀ specCov(w) y ≤ k (∫w) |y|²` for `w ≥ 0` integrable. -/
lemma quad_specCov_le_53f {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    {μ : Measure V} {k : ℕ} (x : Fin k → V) {w : V → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hwi : Integrable w μ)
    (y : Fin k → ℝ) : y ⬝ᵥ (GaussianLean.specCov μ x w *ᵥ y) ≤ k * (∫ ω, w ω ∂μ) * (y ⬝ᵥ y) := by
  set I := ∫ ω, w ω ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg hw0
  have hS : ∀ j l, |GaussianLean.specCov μ x w j l| ≤ I := fun j l => by
    simp only [GaussianLean.specCov, Matrix.of_apply]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall
      fun ω => abs_nonneg _) hwi (Filter.Eventually.of_forall fun ω => ?_))
    show |Real.cos _ * w ω| ≤ w ω
    rw [abs_mul, abs_of_nonneg (hw0 ω)]
    exact mul_le_of_le_one_left (hw0 ω) (Real.abs_cos_le_one _)
  have e : y ⬝ᵥ (GaussianLean.specCov μ x w *ᵥ y) =
      ∑ j, ∑ l, y j * GaussianLean.specCov μ x w j l * y l := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [e]
  calc ∑ j, ∑ l, y j * GaussianLean.specCov μ x w j l * y l ≤ ∑ j, ∑ l, |y j| * I * |y l| := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        calc y j * GaussianLean.specCov μ x w j l * y l ≤ |y j * GaussianLean.specCov μ x w j l * y l| :=
              le_abs_self _
          _ = |y j| * |GaussianLean.specCov μ x w j l| * |y l| := by rw [abs_mul, abs_mul]
          _ ≤ |y j| * I * |y l| := by gcongr; exact hS j l
    _ = I * (∑ j, |y j|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ I * (k * ∑ j, |y j| ^ 2) := by
        gcongr
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |y j|)
    _ = k * I * (y ⬝ᵥ y) := by
        rw [show (∑ j, |y j| ^ 2) = y ⬝ᵥ y by simp [dotProduct, sq]]; ring

end MLEJets.Bridge.R53f

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The Matérn factor is dominated uniformly on a range of `(a, β)`: for `a ≥ a₋ > 0` and
`0 < β₋ ≤ β ≤ β₊`, `(a+|ω|²)^{-β} ≤ (m/2)^{-β₊}(1+|ω|)^{-2β₋}`, `m = min(a₋,1)`. -/
lemma matern_dom_53f {alo ab bl bh B : ℝ} (halo : 0 < alo) (hab : alo ≤ ab) (hbl : 0 < bl) (hB1 : bl ≤ B)
    (hB2 : B ≤ bh) (t : ℝ) (ht : 0 ≤ t) :
    (ab + t ^ 2) ^ (-B) ≤ (min alo 1 / 2) ^ (-bh) * (1 + t) ^ (-(2 * bl)) := by
  set m := min alo 1 with hm
  have hm0 : 0 < m := lt_min halo one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hX : m / 2 * (1 + t) ^ 2 ≤ ab + t ^ 2 := by
    have h1 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
    have h2 : m * (1 + t ^ 2) ≤ ab + t ^ 2 := by
      have : m ≤ ab := (min_le_left _ _).trans hab
      nlinarith [sq_nonneg t]
    nlinarith
  have hy : 0 < m / 2 * (1 + t) ^ 2 := by positivity
  have hB0 : 0 < B := lt_of_lt_of_le hbl hB1
  calc (ab + t ^ 2) ^ (-B) ≤ (m / 2 * (1 + t) ^ 2) ^ (-B) :=
        Real.rpow_le_rpow_of_nonpos hy hX (by linarith)
    _ = (m / 2) ^ (-B) * (1 + t) ^ (-(2 * B)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
    _ ≤ (m / 2) ^ (-bh) * (1 + t) ^ (-(2 * bl)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
/-- **Eigenvalue bracket of `Σₙ` on the paper's raw parameter set** (affine-link model): for `rawV(u) ∈ Θr` and
`a(η) ∈ [a₋,a₊]`, `slo|x|² ≤ xᵀΣₙ(u,η)x ≤ (Kₙ C_b + shi)|x|²`: the noise part is `σ_ε²(u) ∈ [slo, shi]`, the spectral
part is positive semidefinite and at most `Kₙ ∫f_{u,η}`, with `f_{u,η}` dominated uniformly. -/
theorem affK_sig_bracket_53f (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hbW : blo ≤ Wq.h)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {H : Set (P2Vec r)} {alo : ℝ} (halo : 0 < alo) (hHa : ∀ η ∈ H, alo ≤ a η)
    (hBd : (d : ℝ) < 2 * (β0 - blo)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ n (u : Fin (2 + 1) → ℝ),
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n u ∈ Θr → ∀ η ∈ H,
      ∀ x : Fin ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).K n) → ℝ,
      slo * (x ⬝ᵥ x) ≤ x ⬝ᵥ (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n (WithLp.toLp 2 u) η *ᵥ x ∧
      x ⬝ᵥ (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n (WithLp.toLp 2 u) η *ᵥ x ≤
        (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).K n : ℝ) * Cb + shi) * (x ⬝ᵥ x) := by
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hbl : 0 < β0 - blo := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (1 + ‖ω‖) ^ (-(2 * (β0 - blo))) with hg
  have hgi : Integrable g := integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  set Cf : ℝ := Real.exp (τ0 + thi) * (min alo 1 / 2) ^ (-(β0 + bhi)) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf * ∫ ω, g ω, mul_nonneg hCf0 (integral_nonneg fun ω => by positivity), fun n u hu η hη x => ?_⟩
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := hΘr _ hu
  rw [rawV_apply0] at h0l h0u
  rw [rawV_apply1] at h1l h1u
  rw [rawV_apply2] at h2l h2u
  have hSig : C.Sig n (WithLp.toLp 2 u) η =
      specCov volume (C.x n) (C.F n (WithLp.toLp 2 u) η) + C.nv n (WithLp.toLp 2 u) • 1 := rfl
  have hnv : C.nv n (WithLp.toLp 2 u) = affRaw Δ σ0sq n u 2 := by
    simp [affRaw, C, affCNat, NlBetaFamily.noisyCov, Δ, P]
  have hq : x ⬝ᵥ ((specCov volume (C.x n) (C.F n (WithLp.toLp 2 u) η) + C.nv n (WithLp.toLp 2 u) • 1) *ᵥ x) =
      x ⬝ᵥ (specCov volume (C.x n) (C.F n (WithLp.toLp 2 u) η) *ᵥ x) + C.nv n (WithLp.toLp 2 u) * (x ⬝ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hSig, hq, hnv]
  have hpsd := specCov_posSemidef (μ := volume) (C.x n) (C.F_nonneg n (WithLp.toLp 2 u) η) (C.F_int n _ η)
  have hS0 : 0 ≤ x ⬝ᵥ (specCov volume (C.x n) (C.F n (WithLp.toLp 2 u) η) *ᵥ x) := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 x
    simpa [star_trivial] using this
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e2 : affRaw Δ σ0sq n u 2 = σ0sq * Real.exp (Δ n 2 * u 2 / σ0sq) := by simp [affRaw]
  rw [e2]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right h2l hxx], ?_⟩
  -- the spectral part
  have hdom : ∀ ω, C.F n (WithLp.toLp 2 u) η ω ≤ Cf * g ω := fun ω => by
    have hu' : -Wq.h ≤ Δ n 1 * u 1 := by have : affRaw Δ σ0sq n u 1 = Δ n 1 * u 1 := rfl; linarith
    rw [affF_eq_exp_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u η hu' ω]
    have hX : 0 < a η + ‖ω‖ ^ 2 := by have := ha η; positivity
    have e : Real.exp (affT_52j τ0 L Δ n (u, η) - affB_52j (β0 := β0) Δ n (u, η) * Real.log (a η + ‖ω‖ ^ 2)) =
        Real.exp (affT_52j τ0 L Δ n (u, η)) * (a η + ‖ω‖ ^ 2) ^ (-affB_52j (β0 := β0) Δ n (u, η)) := by
      rw [Real.rpow_def_of_pos hX, ← Real.exp_add]; congr 1; ring
    rw [e]
    have hT : affT_52j τ0 L Δ n (u, η) ≤ τ0 + thi := by
      have : affRaw Δ σ0sq n u 0 + 2 * L n * affRaw Δ σ0sq n u 1 = Δ n 0 * u 0 + 2 * L n * (Δ n 1 * u 1) := rfl
      simp only [affT_52j]; linarith
    have hB1 : β0 - blo ≤ affB_52j (β0 := β0) Δ n (u, η) := by
      have : affRaw Δ σ0sq n u 1 = Δ n 1 * u 1 := rfl
      simp only [affB_52j]; linarith
    have hB2 : affB_52j (β0 := β0) Δ n (u, η) ≤ β0 + bhi := by
      have : affRaw Δ σ0sq n u 1 = Δ n 1 * u 1 := rfl
      simp only [affB_52j]; linarith
    have hm := matern_dom_53f halo (hHa η hη) hbl hB1 hB2 ‖ω‖ (norm_nonneg ω)
    calc Real.exp (affT_52j τ0 L Δ n (u, η)) * (a η + ‖ω‖ ^ 2) ^ (-affB_52j (β0 := β0) Δ n (u, η))
        ≤ Real.exp (τ0 + thi) * ((min alo 1 / 2) ^ (-(β0 + bhi)) * (1 + ‖ω‖) ^ (-(2 * (β0 - blo)))) :=
          mul_le_mul (Real.exp_le_exp.2 hT) hm (by positivity) (by positivity)
      _ = Cf * g ω := by simp only [hCf, hg]; ring
  have hI : ∫ ω, C.F n (WithLp.toLp 2 u) η ω ≤ Cf * ∫ ω, g ω := by
    rw [← integral_const_mul]
    exact integral_mono (C.F_int n _ η) (hgi.const_mul Cf) hdom
  have hsp := R53f.quad_specCov_le_53f (μ := volume) (C.x n) (C.F_nonneg n (WithLp.toLp 2 u) η) (C.F_int n _ η) x
  have hK0 : (0 : ℝ) ≤ (C.K n : ℝ) := Nat.cast_nonneg _
  have h1 : (C.K n : ℝ) * (∫ ω, C.F n (WithLp.toLp 2 u) η ω) * (x ⬝ᵥ x) ≤
      (C.K n : ℝ) * (Cf * ∫ ω, g ω) * (x ⬝ᵥ x) := by
    gcongr
  have h2 : σ0sq * Real.exp (Δ n 2 * u 2 / σ0sq) * (x ⬝ᵥ x) ≤ shi * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right h2u hxx
  nlinarith

end MLEJets.NlBetaW

namespace MLEJets.Bridge.R53f

open Filter Topology

/-- `c e^{dx}x^{-p}/2 − A − Bx → ∞` along any `L → ∞`, hence `κₙ/2 − gₙ → ∞` when `κₙ ≥ c e^{dLₙ}Lₙ^{-p}` and
`gₙ ≤ A + BLₙ`. -/
lemma growth_53f {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {cκ dd pκ A B : ℝ} (hc : 0 < cκ) (hd : 0 < dd)
    {κ g : ℕ → ℝ} (hκ : ∀ᶠ n in atTop, cκ * Real.exp (dd * L n) * L n ^ (-pκ) ≤ κ n)
    (hg : ∀ᶠ n in atTop, g n ≤ A + B * L n) : Tendsto (fun n => κ n / 2 - g n) atTop atTop := by
  set M : ℝ := 2 * (|B| + 1) / cκ with hM
  have hE := (tendsto_exp_mul_div_rpow_atTop (pκ + 1) dd hd).eventually_ge_atTop M
  have hh : Tendsto (fun x : ℝ => x - A) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hx : ∀ᶠ x : ℝ in atTop, x - A ≤ cκ / 2 * (Real.exp (dd * x) * x ^ (-pκ)) - A - B * x := by
    filter_upwards [hE, eventually_gt_atTop 0] with x hx hx0
    have hxp : 0 < x ^ (pκ + 1) := Real.rpow_pos_of_pos hx0 _
    have e : Real.exp (dd * x) * x ^ (-pκ) = x * (Real.exp (dd * x) / x ^ (pκ + 1)) := by
      rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_neg hx0.le]
      field_simp
    rw [e]
    have h1 : x * M ≤ x * (Real.exp (dd * x) / x ^ (pκ + 1)) := mul_le_mul_of_nonneg_left hx hx0.le
    have h2 : cκ / 2 * (x * M) = (|B| + 1) * x := by rw [hM]; field_simp
    have h3 : cκ / 2 * (x * M) ≤ cκ / 2 * (x * (Real.exp (dd * x) / x ^ (pκ + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : B * x ≤ |B| * x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0.le
    linarith
  have hT : Tendsto (fun x : ℝ => cκ / 2 * (Real.exp (dd * x) * x ^ (-pκ)) - A - B * x) atTop atTop :=
    tendsto_atTop_mono' _ hx hh
  refine tendsto_atTop_mono' _ ?_ (hT.comp hL)
  filter_upwards [hκ, hg] with n h1 h2
  simp only [Function.comp]
  have : cκ / 2 * (Real.exp (dd * L n) * L n ^ (-pκ)) ≤ κ n / 2 := by linarith
  linarith

end MLEJets.Bridge.R53f
