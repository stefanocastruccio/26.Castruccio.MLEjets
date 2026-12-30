import MLEJets.Bridge.P2CFarHBlocks_53a
import MLEJets.Bridge.P2CFarHFR2_52w
import MLEJets.Bridge.P2CRawPartC_51m
import MLEJets.Bridge.P2CNuisKEqui_52j

/-!
# (FarH) and `thm:part2`(c) with joint ML over a compact convex `H`

Paper: `sections/part2.tex` l.38–40 (`thm:part2`(c)); `supp/part2.tex` l.532–629 (`ass:nlbeta`, `prop:nlbeta`(c),
far region `cor:far`(c) on `Θ × H × S`, l.625–629); `supp/tool_far.tex` (proof of `cor:far`(c)).

**(FarH)** (`affK_FarH_53a`): for the affine-link Matérn example `affModelK` (any `d ≥ 1`), the far bound of
`cor:far`(c) holds on `{|β − β₀| ≥ 2/Lₙ} × H` for the paper's raw parameter set `Θr` and ANY compact `H ∋ η₀` on
which `a` is continuous (`a > 0`). Proof: `a₋ = min_H a`, `a₊ = max_H a`; block data `affK_blocksEv_H_53a`
(cover in `(raw θ, a(η))`, `q = 4`), (FR2) at the centres from `affK_hFR2H_52w` + `affK_hUpH_52w`
(`lem:nlsparse`(a) uniformly over the class, rows from a taper and LPR weights), `P2FarBlocksCev.farBound`.

**`thm_part2_c_jointH_paper_53a`**: `affFamilyK_nlbeta_c_jointH_Far_52j` with (FarH) discharged: no named input.
`thm_part2_c_jointH_eta_paper_53a`: the same under every `P_{ϑ₀,η}` (stage-statistic maximisers).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The cell width `rhoH_53a` is eventually in `[0, 1]`. -/
lemma rhoH_53a_mem {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {κ₃ alo ahi Bν : ℝ} (hκ₃ : 0 ≤ κ₃)
    (halo : 0 < alo) (hBν : 0 ≤ Bν) (hdβ : (d : ℝ) < 2 * β0) :
    ∀ᶠ n in atTop, 0 ≤ rhoH_53a L κ₃ alo ahi Bν β0 d n ∧ rhoH_53a L κ₃ alo ahi Bν β0 d n ≤ 1 := by
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with n hn
  have hM : 3 ≤ MH_52w L n alo ahi Bν := by
    have h1 := abs_nonneg (L n)
    have h2 := abs_nonneg (Real.log alo)
    have h3 := Real.log_nonneg (le_max_right ahi 1)
    have h4 : 0 ≤ Bν / alo := div_nonneg hBν halo.le
    simp only [MH_52w]; linarith
  have hC4 : 1 ≤ C4H_52w L n alo ahi Bν := by
    simp only [C4H_52w]; push_cast; linarith
  have ht0 : 0 ≤ tH_52w L κ₃ (2 * β0 - d) n := by
    simp only [tH_52w]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  have ht1 : tH_52w L κ₃ (2 * β0 - d) n ≤ 1 := by
    simp only [tH_52w]
    have e1 : L n ^ (-κ₃) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
    have e2 : Real.exp (-(2 * β0 - d) * L n) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have e0 : 0 ≤ L n ^ (-κ₃) := Real.rpow_nonneg (by linarith) _
    calc L n ^ (-κ₃) * Real.exp (-(2 * β0 - d) * L n) ≤ 1 * 1 :=
          mul_le_mul e1 e2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  refine ⟨div_nonneg ht0 (by linarith), ?_⟩
  simp only [rhoH_53a]
  exact (div_le_self ht0 hC4).trans ht1

set_option maxHeartbeats 4000000 in
/-- **(FarH): `cor:far`(c) on `{|β−β₀| ≥ 2/Lₙ} × H` for the affine-link Matérn example on the paper's raw set**
(`Θr` inside the raw box, `0 ≤ b₋ ≤ Wq.h`, `0 ≤ b₊`, `s₋ > 0`, a neighbourhood of the truth), for ANY compact
`H ∋ η₀` with `a` continuous on `H`; any `d ≥ 1`, prop:nlorders designs (bounded `D` with nonempty interior,
fill distance `O(K^{-1/d})` on a set `D` with nonempty interior; no other design condition). -/
theorem affK_FarH_53a (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    P2FarBound (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (P2far (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (fun n => {v : P2Vec (2 + 1) |
          rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) H) := by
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
  exact hblocks.farBound (affAtomsK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) hLt hd hdβ
    (affK_hN hβ0 L K hL hK)

end MLEJets.NlBetaW
