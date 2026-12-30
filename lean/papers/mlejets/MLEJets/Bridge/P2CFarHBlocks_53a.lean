import MLEJets.Bridge.P2CFarHBlock_52w
import MLEJets.Bridge.P2CRawBlocks_51m

/-!
# `P2FarBlocksCev` for `affModelK` on the far part of `Θr × H`

Paper: `supp/tool_far.tex`, proof of `cor:far`(c), on `𝒫 = Θ × H × S` (`supp/part2.tex` l.625–629). As
`affK_blocksEv_raw` (51m, nuisance at `η₀`), with the nuisance ranging over any set `HN` on which
`a(η) ∈ [a₋, a₊]`, `0 < a₋`: the block data at each `n` is `affK_blockData_H_52w` (cover with extra cells in `a(η)`,
`q = 4`; (FR3) band separation uniform in `a(η)`, the `O(K⁻²)` range correction `E_b` absorbed in half of `c₀`).

* `affAfH_53a` (the far set), `rhoH_53a` (the cell width, `C₄·ρ = tₙ`);
* **`affK_blocksEv_H_53a`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The far set on `Θr × HN`**: `θ₂ ∈ HN`, `rawV(θ₁) ∈ Θr`, `2/Lₙ ≤ |Δₙ₁θ₁₁|`. -/
def affAfH_53a (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (L : ℕ → ℝ) (Θr : Set (Fin 3 → ℝ)) (HN : Set (P2Vec r))
    (n : ℕ) : Set ((Fin (2 + 1) → ℝ) × P2Vec r) :=
  {θ | θ.2 ∈ HN ∧ rawV Δ σ0sq L n θ.1 ∈ Θr ∧ 2 / L n ≤ |Δ n 1 * θ.1 1|}

/-- **The cell width** `ρₙ = tₙ / C₄`, `tₙ = Lₙ^{-κ₃}e^{-(2β₀−d)Lₙ}` (so that `C₄ρₙ = tₙ`). -/
def rhoH_53a (L : ℕ → ℝ) (κ₃ alo ahi Bν β0 : ℝ) (d : ℕ) (n : ℕ) : ℝ :=
  tH_52w L κ₃ (2 * β0 - d) n / C4H_52w L n alo ahi Bν

set_option maxHeartbeats 10000000 in
/-- **`P2FarBlocksCev` for `affModelK` on the far part of `{rawV ∈ Θr} × H`** (`affAfH_53a`): as
`affK_blocksEv_raw`, with the nuisance ranging over any `H` on which `a(η) ∈ [a₋, a₊]` (`0 < a₋ ≤ a₊`); the cover
has extra cells in `a(η)` of width `ρₙ` and (FR2) is asked at the centres of the four-parameter family. -/
theorem affK_blocksEv_H_53a (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {HN : Set (P2Vec r)} {alo ahi : ℝ} (halo : 0 < alo) (hahi : alo ≤ ahi)
    (hHa : ∀ η ∈ HN, alo ≤ a η ∧ a η ≤ ahi)
    (hneF : ∀ᶠ n in atTop,
      (affAfH_53a ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L Θr HN n).Nonempty)
    {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (sp : ℕ → ℝ) {Csp : ℝ} (hCsp : 0 < Csp) (hsp : ∀ᶠ n in atTop, 0 < sp n ∧ sp n ≤ Csp * L n)
    (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H u)
    (hFR2 : ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        AffFR2H_52w a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n
          (phiH_52w a ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n ''
            affAfH_53a ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L Θr HN n)
          (tH_52w L ((κ₁ + 2) * d + 4) (2 * β0 - d) n) (rhoH_53a L ((κ₁ + 2) * d + 4) alo ahi (β0 + bhi) β0 d n)
          (sp n) (affKf L κ₁ n) H wr cN ε ε') :
    P2FarBlocksCev (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss
      (P2far (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (fun n => {v : P2Vec (2 + 1) |
          rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) HN)
      (Fin 4 → ℤ) (Fin d → ℤ) L d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβm0 : 0 < βm := by linarith
  have hβ0 : 0 < β0 := by linarith
  obtain ⟨C₀s, cs, c', Cs, hC₀s, hcs, hc', hCs, HB⟩ := affK_blockData_H_52w a ha hdm hmβ Wq τ0 η0 (r := r) hd
  obtain ⟨Cε, η, hCε, hη, hev⟩ := hFR2
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  -- constants
  set R : ℝ := blo with hRdef
  set Ru : ℝ := bhi with hRudef
  set Bm : ℝ := max R Ru with hBmdef
  have hBm0 : 0 ≤ Bm := hblo.trans (le_max_left _ _)
  set T : ℝ := max |tlo| |thi| with hTdef
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (le_max_left _ _)
  set Rσ : ℝ := shi
  set σlo : ℝ := slo
  set κ₃ : ℝ := (κ₁ + 2) * d + 4
  set sR : ℝ := (d + 2 * (β0 - R)) / 2
  have hR0 : 0 ≤ R := hblo
  have hRβ0 : R < β0 := by (have := Wq.pos; have := Wq.lt; linarith)
  have h2R : (d : ℝ) < 2 * (β0 - R) := by (have := Wq.pos; have := Wq.lt; linarith)
  have hsR : (d : ℝ) < sR := by simp only [sR]; linarith
  set g : ℝ := 2 * (β0 - R) - sR
  have hg : 0 < g := by simp only [g, sR]; linarith
  have hσlo : 0 < σlo := hslo
  set C₂ : ℝ := 4 / (sR - d)
  have hC₂ : 0 ≤ C₂ := div_nonneg (by norm_num) (by linarith)
  have hexp : 2 + 2 ≤ C₂ * (sR - d) := by
    simp only [C₂]; rw [div_mul_cancel₀ _ (by linarith : sR - d ≠ 0)]; norm_num
  set Cd : ℝ := 8 * (C₂ + 1) + 8 / σlo
  set la : ℝ := |Real.log alo| + Real.log (max ahi 1) + (β0 + Ru) / alo + 3
  set l : ℝ := Real.log (3 / 2)
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  have hl1 : l ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); simp only [l]; linarith
  have hcv : 0 < bandCv d := bandCv_pos hd
  set c₀ : ℝ := c' * bandCv d * l ^ 2 / 4
  set cm : ℝ := cs / Csp ^ d
  have hahi0 : 0 ≤ ahi := by linarith
  set Mc : ℝ := 2 * (T + 2 * Bm + R + Ru + |Rσ| + ahi) + 1
  have hMc : 0 < Mc := by positivity
  set CN : ℝ := 4 * (3 + 2)
  have hCN : 0 ≤ CN := by norm_num
  set Ca : ℝ := (2 / min alo 1) ^ (β0 + Ru)
  have hCa : 0 ≤ Ca := Real.rpow_nonneg (div_nonneg zero_le_two (le_min halo.le zero_le_one)) _
  set vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol : 0 ≤ vol := measureReal_nonneg
  set Kc : ℝ := max (Real.exp (τ0 + thi) * Ca * Real.exp 1 * d * vol / (sR - d) / 2) 1
  have hKc : 0 < Kc := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M1 : ℝ := max (max (C₀s * Csp) (4 * √d * Csp)) 1
  have hM1 : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M2 : ℝ := 2 * Cs * (1 + 8 * Bm) * Csp / (bandCv d * l ^ 2) + 1
  have hM2 : 0 < M2 := by have : 0 ≤ 2 * Cs * (1 + 8 * Bm) * Csp / (bandCv d * l ^ 2) := by positivity
                          linarith
  -- the eventual facts in `x = Lₙ`
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have hla0 : 0 ≤ la := by
    have := Real.log_nonneg (le_max_right ahi 1)
    have : 0 ≤ (β0 + Ru) / alo := div_nonneg (by linarith) halo.le
    have := abs_nonneg (Real.log alo)
    simp only [la]; linarith
  set Eb0 : ℝ := β0 * (ahi + a η0) * 4 with hEb0def
  have hEb00 : 0 ≤ Eb0 := by have := ha η0; simp only [hEb0def]; positivity
  set M3 : ℝ := 6 * Eb0 / (c' * bandCv d * l ^ 2) + Eb0 + 1 with hM3def
  have hM3 : 0 < M3 := by
    have : 0 ≤ 6 * Eb0 / (c' * bandCv d * l ^ 2) := by positivity
    linarith
  have X7 := hLt.eventually (ev_rpow_exp_le (1 + κ₁) 1 (1 / M3) one_pos (by positivity))
  have X0 := hLt.eventually (eventually_ge_atTop (max 1 (ahi + 1)))
  have X1 := hLt.eventually (ev_rpow_exp_le (-κ₃) (2 * β0 - d) (min 1 (min g (σlo / 2))) (by linarith)
    (lt_min one_pos (lt_min hg (by positivity))))
  have X2 := hLt.eventually (ev_rpow_exp_le (κ₃ + 1) (2 * β0 + d) (1 / (3 * (la + 5))) (by linarith)
    (by positivity))
  have X3 := hLt.eventually (ev_rpow_exp_le 0 (2 * β0) (1 / Kc) (by linarith) (by positivity))
  have X4 := hLt.eventually (ev_rpow_exp_le (1 + κ₁) 1 (1 / M1) one_pos (by positivity))
  have X5 := hLt.eventually (ev_rpow_exp_le (3 + κ₁) 1 (1 / M2) one_pos (by positivity))
  have X6 := hLt.eventually (ev_rpow_exp_le 1 (2 * β0) (1 / Mc) (by linarith) (by positivity))
  refine ⟨c₀, affAfH_53a Δ σ0sq L Θr HN, κ₁, κ₃, η, cm, Cd, 3, Cε, CN, by positivity, by positivity, by positivity,
    by norm_num, hCε, hCN, hη, hκ₁, by simp only [κ₃]; linarith, fun n p hp => ⟨hp.2.2, hp.1, hp.2.1⟩, ?_⟩
  filter_upwards [hev, hsp, affK_hN hβ0 L K hL hK, hK.eventually_ge_atTop 3, X0, X1, X2, X3, X4, X5, X6, X7, hneF]
    with n hFn hspn hKn hK3 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hne
  obtain ⟨wr, cN, ε, ε', hcN, h0, h0', hε, hrate, hF⟩ := hFn
  set x := L n with hxdef
  have hx1' : 1 ≤ x := (le_max_left _ _).trans hx0
  have hxa : ahi + 1 ≤ x := (le_max_right _ _).trans hx0
  have hxpos : 0 < x := by linarith
  have hn3 : (3 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK3
  have hKpos : (0 : ℝ) < K n := by linarith
  set ρr : ℝ := Real.exp (d * x) / (K n : ℝ) * x ^ (-κ₃) with hρrdef
  have hρr : ρr = x ^ (-κ₃) * Real.exp (-(2 * β0 - d) * x) := by
    rw [hρrdef, hKn]; exact exp_div_exp_rpow d (2 * β0) κ₃ x
  have hρr0 : 0 < ρr := by rw [hρr]; exact mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.exp_pos _)
  rw [← hρr] at hx1
  have hρr1 : ρr ≤ 1 := hx1.trans (min_le_left _ _)
  have hρrg : ρr ≤ g := hx1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρrσ : ρr ≤ σlo / 2 := hx1.trans ((min_le_right _ _).trans (min_le_right _ _))
  set C4 : ℝ := C4H_52w L n alo ahi (β0 + Ru) with hC4def
  have hC4e : C4 = 2 * (2 * |L n| + la) := by
    simp only [hC4def, C4H_52w, MH_52w, la]; push_cast; ring
  have hC4 : 9 / 2 ≤ C4 := by
    rw [hC4e]; have := abs_nonneg (L n); have : 3 ≤ la := by
      have := Real.log_nonneg (le_max_right ahi 1)
      have : 0 ≤ (β0 + Ru) / alo := div_nonneg (by linarith) halo.le
      have := abs_nonneg (Real.log alo)
      simp only [la]; linarith
    linarith
  have hC4le : C4 ≤ 3 * (la + 5) * x := by
    rw [hC4e, ← hxdef, abs_of_nonneg hxpos.le]
    nlinarith
  have hC40 : 0 < C4 := by linarith
  set ρ : ℝ := rhoH_53a L κ₃ alo ahi (β0 + Ru) β0 d n
  have hρe : ρ = ρr / C4 := by rw [hρr]; rfl
  have hρpos : 0 < ρ := by rw [hρe]; positivity
  have hC4ρ : C4 * ρ = ρr := by rw [hρe]; field_simp
  have hρle : ρ ≤ ρr := by rw [hρe]; exact div_le_self hρr0.le (by linarith)
  have hρ1 : C4 * ρ ≤ 1 := hC4ρ ▸ hρr1
  have hρs : C4 * ρ ≤ 2 * (β0 - R) - sR := hC4ρ ▸ hρrg
  have hρσ : ρ ≤ σlo / 2 := hρle.trans hρrσ
  have hρn : (K n : ℝ) ^ (-(2 : ℝ)) ≤ ρ := by
    rw [hKn, ← Real.exp_mul, hρe, le_div_iff₀ hC40]
    have e1 : x ^ (κ₃ + 1) * x ^ (-κ₃) = x := by
      rw [← Real.rpow_add hxpos]; ring_nf; exact Real.rpow_one x
    have e2 : Real.exp (-(2 * β0 + d) * x) * Real.exp (-(2 * β0 - d) * x) = Real.exp (2 * β0 * x * -2) := by
      rw [← Real.exp_add]; ring_nf
    have hla : 0 < 3 * (la + 5) := by positivity
    have h2' : 3 * (la + 5) * (x ^ (κ₃ + 1) * Real.exp (-(2 * β0 + d) * x)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx2 hla.le
      rwa [mul_one_div_cancel hla.ne'] at this
    calc Real.exp (2 * β0 * x * -2) * C4 ≤ Real.exp (2 * β0 * x * -2) * (3 * (la + 5) * x) :=
          mul_le_mul_of_nonneg_left hC4le (Real.exp_pos _).le
      _ = 3 * (la + 5) * (x ^ (κ₃ + 1) * x ^ (-κ₃)) *
            (Real.exp (-(2 * β0 + d) * x) * Real.exp (-(2 * β0 - d) * x)) := by rw [e1, e2]; ring
      _ = 3 * (la + 5) * (x ^ (κ₃ + 1) * Real.exp (-(2 * β0 + d) * x)) *
            (x ^ (-κ₃) * Real.exp (-(2 * β0 - d) * x)) := by ring
      _ ≤ 1 * (x ^ (-κ₃) * Real.exp (-(2 * β0 - d) * x)) :=
          mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = ρr := by rw [one_mul, hρr]
  set C'n : ℝ := 8 * C4 * (C₂ + 1) + 8 / σlo
  have hC' : 8 * C4 * (C₂ + 1) ≤ C'n := le_add_of_nonneg_right (by positivity)
  have hC'σ : 8 ≤ C'n * σlo := by
    have : C'n * σlo = 8 * C4 * (C₂ + 1) * σlo + 8 := by simp only [C'n]; field_simp
    rw [this]; have : 0 ≤ 8 * C4 * (C₂ + 1) * σlo := by positivity
    linarith
  have hC'σ0 : 0 < C'n * σlo := by linarith
  have hnK : 4 * (Real.exp (τ0 + thi) * Ca * Real.exp 1 * d * vol / (sR - d)) / (C'n * σlo) ≤
      (K n : ℝ) := by
    rw [div_le_iff₀ hC'σ0]
    rw [Real.rpow_zero, one_mul] at hx3
    have hKc' : Kc ≤ Real.exp (2 * β0 * x) := by
      have h1 : Kc * Real.exp (-(2 * β0) * x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hx3 hKc.le
        rwa [mul_one_div_cancel hKc.ne'] at this
      have e : Kc = Kc * Real.exp (-(2 * β0) * x) * Real.exp (2 * β0 * x) := by
        rw [mul_assoc Kc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
      rw [e]
      calc Kc * Real.exp (-(2 * β0) * x) * Real.exp (2 * β0 * x) ≤ 1 * Real.exp (2 * β0 * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := one_mul _
    have hT : Real.exp (τ0 + thi) * Ca * Real.exp 1 * d * vol / (sR - d) / 2 ≤ Kc := le_max_left _ _
    have hsd : 0 < sR - d := by linarith
    have hT0' : 0 ≤ Real.exp (τ0 + thi) * Ca * Real.exp 1 * d * vol / (sR - d) := by positivity
    rw [hKn]
    have h8 : 8 * Real.exp (2 * β0 * x) ≤ Real.exp (2 * β0 * x) * (C'n * σlo) := by
      have := mul_le_mul_of_nonneg_left hC'σ (Real.exp_pos (2 * β0 * x)).le
      linarith
    nlinarith
  -- (FR3) choices
  set Kf : ℝ := affKf L κ₁ n
  have hKfe : Kf = Real.exp x * x ^ (-κ₁) := rfl
  have hK4 : M1 * x ≤ Kf := by
    have := le_exp_rpow_of hxpos hM1 (j := 1) hx4
    rwa [Real.rpow_one] at this
  have hK5 : M2 * x ^ 3 ≤ Kf := by
    have := le_exp_rpow_of hxpos hM2 (j := 3) hx5
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hM1a : C₀s * Csp ≤ M1 := (le_max_left _ _).trans (le_max_left _ _)
  have hM1b : 4 * √d * Csp ≤ M1 := (le_max_right _ _).trans (le_max_left _ _)
  have hM1c : 1 ≤ M1 := le_max_right _ _
  have hKx : x ≤ Kf := by nlinarith
  have hKf1 : 1 ≤ Kf := hx1'.trans hKx
  have hsp0 := hspn.1
  have hspx := hspn.2
  have hspK : sp n ≤ Kf / C₀s := by
    rw [le_div_iff₀ hC₀s]
    have : sp n * C₀s ≤ Csp * x * C₀s := mul_le_mul_of_nonneg_right hspx hC₀s.le
    nlinarith
  have hspd : √d * sp n ≤ Kf / 4 := by
    have h1 : √d * sp n ≤ √d * (Csp * x) := mul_le_mul_of_nonneg_left hspx (Real.sqrt_nonneg _)
    have h2 : 4 * √d * Csp * x ≤ M1 * x := mul_le_mul_of_nonneg_right hM1b hxpos.le
    linarith
  have haK : ahi ≤ 4 * Kf ^ 2 / 9 := by
    have h1 : (ahi + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hxa 2
    have h2 : x ^ 2 ≤ Kf ^ 2 := pow_le_pow_left₀ (by linarith) hKx 2
    nlinarith [sq_nonneg (ahi - 1)]
  have hK7 : M3 * x ≤ Kf := by
    have := le_exp_rpow_of hxpos hM3 (j := 1) hx7
    rwa [Real.rpow_one] at this
  set Eb : ℝ := Eb0 / Kf ^ 2 with hEbdef
  have hKf0' : 0 < Kf := by linarith
  have hKfM : M3 * x ^ 2 ≤ Kf ^ 2 := by nlinarith
  have hcb : 0 < c' * bandCv d * l ^ 2 := by positivity
  have hEb1 : Eb ≤ 1 := by
    rw [hEbdef, div_le_one (by positivity)]
    have : Eb0 ≤ M3 := by
      have : 0 ≤ 6 * Eb0 / (c' * bandCv d * l ^ 2) := by positivity
      simp only [hM3def]; linarith
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith
  have hEbx : 3 * Eb / 2 ≤ c' * bandCv d * l ^ 2 / (4 * x ^ 2) := by
    have hM3' : 6 * Eb0 / (c' * bandCv d * l ^ 2) ≤ M3 := by
      have : 0 ≤ Eb0 := hEb00
      simp only [hM3def]; linarith
    have h6 : 6 * Eb0 ≤ M3 * (c' * bandCv d * l ^ 2) := by rwa [div_le_iff₀ hcb] at hM3'
    have key : 6 * Eb0 * x ^ 2 ≤ c' * bandCv d * l ^ 2 * Kf ^ 2 := by
      have hx2 : 0 ≤ x ^ 2 := by positivity
      calc 6 * Eb0 * x ^ 2 ≤ M3 * (c' * bandCv d * l ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_right h6 hx2
        _ = c' * bandCv d * l ^ 2 * (M3 * x ^ 2) := by ring
        _ ≤ c' * bandCv d * l ^ 2 * Kf ^ 2 := mul_le_mul_of_nonneg_left hKfM hcb.le
    rw [hEbdef, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [show 3 * (Eb0 / Kf ^ 2) * (4 * x ^ 2) = 2 * (6 * Eb0 * x ^ 2) / Kf ^ 2 by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hKfn : Kf ≤ (K n : ℝ) := by
    rw [hKfe, hKn]
    have h1 : x ^ (-κ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1' (neg_nonpos.2 hκ₁)
    have h2 : Real.exp x ≤ Real.exp (2 * β0 * x) := Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp x * x ^ (-κ₁) ≤ Real.exp x * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact h2
  have hbβ : ∀ θ ∈ affAfH_53a Δ σ0sq L Θr HN n, 2 / x ≤ |affRaw Δ σ0sq n θ.1 1| := fun θ hθ => by
    have h : 2 / L n ≤ |Δ n 1 * θ.1 1| := hθ.2.2
    have e : affRaw Δ σ0sq n θ.1 1 = Δ n 1 * θ.1 1 := by simp only [affRaw]; rfl
    rw [e]; exact h
  have hc₀ : c₀ / x ^ 2 + 3 * Eb / 2 ≤ c' * (bandCv d * min ((2 / x * l / 2) ^ 2) 1 -
      Cs * (sp n / Kf + 8 * max R Ru / Kf * sp n)) := by
    have hlx : 2 / x * l / 2 = l / x := by field_simp
    have hmin : min ((2 / x * l / 2) ^ 2) 1 = l ^ 2 / x ^ 2 := by
      rw [hlx, div_pow]
      refine min_eq_left ?_
      rw [div_le_one (by positivity)]
      nlinarith
    rw [hmin]
    have hKf0 : 0 < Kf := by linarith
    have hrem : Cs * (sp n / Kf + 8 * Bm / Kf * sp n) ≤ bandCv d * l ^ 2 / (2 * x ^ 2) := by
      have e : Cs * (sp n / Kf + 8 * Bm / Kf * sp n) = Cs * (1 + 8 * Bm) * sp n / Kf := by field_simp
      rw [e, div_le_div_iff₀ hKf0 (by positivity)]
      have hA : 0 ≤ Cs * (1 + 8 * Bm) := by positivity
      have h1 : Cs * (1 + 8 * Bm) * sp n ≤ Cs * (1 + 8 * Bm) * (Csp * x) := mul_le_mul_of_nonneg_left hspx hA
      have hM2' : 2 * Cs * (1 + 8 * Bm) * Csp ≤ M2 * (bandCv d * l ^ 2) := by
        have hb : 0 < bandCv d * l ^ 2 := by positivity
        simp only [M2]; rw [add_mul, div_mul_cancel₀ _ hb.ne']; linarith
      have h3 : bandCv d * l ^ 2 * (M2 * x ^ 3) ≤ bandCv d * l ^ 2 * Kf :=
        mul_le_mul_of_nonneg_left hK5 (by positivity)
      have hx2 : 0 ≤ x ^ 3 := by positivity
      have h4 : 2 * Cs * (1 + 8 * Bm) * Csp * x ^ 3 ≤ M2 * (bandCv d * l ^ 2) * x ^ 3 :=
        mul_le_mul_of_nonneg_right hM2' hx2
      calc Cs * (1 + 8 * Bm) * sp n * (2 * x ^ 2) ≤ Cs * (1 + 8 * Bm) * (Csp * x) * (2 * x ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * Cs * (1 + 8 * Bm) * Csp * x ^ 3 := by ring
        _ ≤ M2 * (bandCv d * l ^ 2) * x ^ 3 := h4
        _ = bandCv d * l ^ 2 * (M2 * x ^ 3) := by ring
        _ ≤ _ := h3
    have e2 : c₀ / x ^ 2 + c' * bandCv d * l ^ 2 / (4 * x ^ 2) =
        c' * (bandCv d * (l ^ 2 / x ^ 2) - bandCv d * l ^ 2 / (2 * x ^ 2)) := by
      simp only [c₀]; field_simp; ring
    have e3 : c' * (bandCv d * (l ^ 2 / x ^ 2) - bandCv d * l ^ 2 / (2 * x ^ 2)) ≤
        c' * (bandCv d * (l ^ 2 / x ^ 2) - Cs * (sp n / Kf + 8 * max R Ru / Kf * sp n)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc'.le
    linarith
  -- the far set: raw bounds
  have hv : ∀ θ ∈ affAfH_53a Δ σ0sq L Θr HN n,
      tlo ≤ affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1 ∧
      affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1 ≤ thi ∧
      -blo ≤ affRaw Δ σ0sq n θ.1 1 ∧ affRaw Δ σ0sq n θ.1 1 ≤ bhi ∧
      slo ≤ affRaw Δ σ0sq n θ.1 2 ∧ affRaw Δ σ0sq n θ.1 2 ≤ shi := fun θ hθ => by
    have := hΘr _ hθ.2.1
    simpa [rawV] using this
  set R0 : ℝ := T + 2 * x * Bm with hR0def
  have hR00 : 0 ≤ R0 := by positivity
  have hΘ : ∀ θ ∈ affAfH_53a Δ σ0sq L Θr HN n, |affRaw Δ σ0sq n θ.1 0| ≤ R0 ∧
      (-R ≤ affRaw Δ σ0sq n θ.1 1 ∧ affRaw Δ σ0sq n θ.1 1 ≤ Ru) ∧
      |affRaw Δ σ0sq n θ.1 2| ≤ Rσ ∧ alo ≤ a θ.2 ∧ a θ.2 ≤ ahi := fun θ hθ => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv θ hθ
    refine ⟨?_, ⟨h3, h4⟩, ?_, (hHa _ hθ.1).1, (hHa _ hθ.1).2⟩
    · have hp1 : |affRaw Δ σ0sq n θ.1 1| ≤ Bm :=
        abs_le.2 ⟨by linarith [le_max_left R Ru], h4.trans (le_max_right _ _)⟩
      have hv0 : |affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1| ≤ T :=
        abs_le.2 ⟨by linarith [neg_abs_le tlo, le_max_left |tlo| |thi|],
          h2.trans ((le_abs_self thi).trans (le_max_right _ _))⟩
      have e : affRaw Δ σ0sq n θ.1 0 = (affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1) -
          2 * x * affRaw Δ σ0sq n θ.1 1 := by rw [hxdef]; ring
      rw [e]
      calc |(affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1) - 2 * x * affRaw Δ σ0sq n θ.1 1|
          ≤ |affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1| + |2 * x * affRaw Δ σ0sq n θ.1 1| :=
            abs_sub _ _
        _ ≤ T + 2 * x * Bm := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hxpos]
          nlinarith
    · rw [abs_of_pos (by linarith)]; exact h6
  have hTau : ∀ θ ∈ affAfH_53a Δ σ0sq L Θr HN n,
      affRaw Δ σ0sq n θ.1 0 + 2 * L n * affRaw Δ σ0sq n θ.1 1 ≤ thi := fun θ hθ => (hv θ hθ).2.1
  have hσl : ∀ θ ∈ affAfH_53a Δ σ0sq L Θr HN n, σlo ≤ affRaw Δ σ0sq n θ.1 2 := fun θ hθ => (hv θ hθ).2.2.2.2.1
  have htH : C4 * ρ = tH_52w L κ₃ (2 * β0 - d) n := by rw [hC4ρ, hρr]; rfl
  rw [← htH] at hF
  obtain ⟨Bk, hδ, hδ', hBε, hBε', hBL, hBK, hcard, hcnt⟩ := HB L K xd σ0sq hσ n (affAfH_53a Δ σ0sq L Θr HN n) hne
    hR00 hR0 hbW halo hΘ hTau hρpos hρ1 hρs hsR (n' := K n) (C₂ := C₂) (C' := C'n) (Cρ := 2) hn3 rfl hC₂ hσlo hσl hρσ hρn
    hC' hC'σ hexp hnK H u hH Kf (sp n) hKf1 hsp0 hspK hspd haK hKfn (bβ := 2 / x) (by positivity) hbβ (c₀ := c₀)
    (Lb := L n) (Eb := Eb) hEb1 le_rfl hc₀ wr hcN h0 h0' hε hF
  refine ⟨Bk, hBL, ?_, ?_, ?_, ?_, ?_⟩
  · -- counting
    have h1 := count_lower (c := cs) (C := Csp) (κ := κ₁) d hcs.le hCsp hsp0 hspx hx1' hκ₁
    exact h1.trans hcnt
  · -- δ
    rw [hδ]
    show C'n * ρ * Real.log (K n) ≤ Cd * ρr * Real.log (K n)
    have hlog : 0 ≤ Real.log (K n) := Real.log_nonneg (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ hlog
    rw [hρe, ← mul_div_assoc, div_le_iff₀ hC40]
    have h8 : 8 / σlo ≤ 8 / σlo * C4 := le_mul_of_one_le_right (by positivity) (by linarith)
    have : C'n * ρr ≤ Cd * C4 * ρr := by
      refine mul_le_mul_of_nonneg_right ?_ hρr0.le
      simp only [C'n, Cd]; nlinarith
    linarith
  · -- δ'
    rw [hδ']
    show 3 * C4 * ρ * Real.log (K n) ≤ 3 * ρr * Real.log (K n)
    rw [mul_assoc 3 C4 ρ, hC4ρ]
  · rw [hBε, hBε']; exact hrate
  · -- log 𝒩
    show Real.log (Bk.s.card) ≤ CN * Real.log (K n)
    set Mx : ℝ := max (max R0 (max R Ru)) (max Rσ ahi) with hMxdef
    have hMx : 0 ≤ Mx := hR00.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hc1 : (1 : ℝ) ≤ Bk.s.card := by exact_mod_cast Bk.hs.card_pos
    have hb : 0 < 4 * Mx / ρ + 2 := by positivity
    have h1 : Real.log (Bk.s.card) ≤ 4 * Real.log (4 * Mx / ρ + 2) := by
      have := Real.log_pow (4 * Mx / ρ + 2) 4
      push_cast at this
      rw [← this]; exact Real.log_le_log (by linarith) hcard
    have hMxK : 2 * Mx ≤ (K n : ℝ) := by
      have hMxle : 2 * Mx ≤ Mc * x := by
        set S : ℝ := T + 2 * Bm + R + Ru + |Rσ| + ahi with hSdef
        have hσ0 : 0 ≤ |Rσ| := abs_nonneg _
        have hS0 : 0 ≤ S := by simp only [hSdef]; positivity
        have hSx : S ≤ S * x := le_mul_of_one_le_right hS0 hx1'
        have hTx : T ≤ T * x := le_mul_of_one_le_right hT0 hx1'
        have hrest : 0 ≤ (R + Ru + |Rσ|) * x := mul_nonneg (by positivity) hxpos.le
        have hahx : 0 ≤ ahi * x := mul_nonneg hahi0 hxpos.le
        have eS : S * x = T * x + 2 * (x * Bm) + (R + Ru + |Rσ|) * x + ahi * x := by simp only [hSdef]; ring
        have hR0' : R0 ≤ S * x := by
          have : R0 = T + 2 * (x * Bm) := by simp only [R0]; ring
          rw [this, eS]; linarith
        have hmax : max R Ru ≤ S * x := (max_le (by linarith) (by linarith)).trans
          (show R + Ru ≤ S * x by linarith)
        have hRσ' : Rσ ≤ S * x := (le_abs_self Rσ).trans (by linarith)
        have hah' : ahi ≤ S * x := by
          have : ahi ≤ ahi * x := le_mul_of_one_le_right hahi0 hx1'
          linarith
        have : Mx ≤ S * x := max_le (max_le hR0' hmax) (max_le hRσ' hah')
        have eM : Mc * x = 2 * (S * x) + x := by simp only [Mc, hSdef]; ring
        rw [eM]; linarith
      have hx6' : x * Real.exp (-(2 * β0) * x) ≤ 1 / Mc := by simpa [Real.rpow_one] using hx6
      have : Mc * x ≤ Real.exp (2 * β0 * x) := by
        have h1 : Mc * (x * Real.exp (-(2 * β0) * x)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hx6' hMc.le
          rwa [mul_one_div_cancel hMc.ne'] at this
        have e : Mc * x = Mc * (x * Real.exp (-(2 * β0) * x)) * Real.exp (2 * β0 * x) := by
          rw [mul_assoc Mc, mul_assoc x, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
        rw [e]
        calc Mc * (x * Real.exp (-(2 * β0) * x)) * Real.exp (2 * β0 * x) ≤ 1 * Real.exp (2 * β0 * x) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = _ := one_mul _
      rw [hKn]; linarith
    have h2 := log_cover_le_log_n' (q := 4) (R := 2 * Mx) (a := 2) (by positivity) hMxK (by linarith) hρn
      (hρle.trans hρr1)
    rw [show 2 * (2 * Mx) / ρ = 4 * Mx / ρ by ring] at h2
    push_cast at h2
    simp only [CN]
    linarith


end MLEJets.NlBetaW
