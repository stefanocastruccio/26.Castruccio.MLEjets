import MLEJets.NlBetaAffFarAssembly
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffFarFR13
import MLEJets.W.NlBetaAffFarBlocksEv

/-!
# `thm:part2`(c) for `affModelK`: `hblocks` (`P2FarBlocksCev`) from (FR2) alone

Paper: `supp/tool_far.tex`, proof of `cor:far`(c) for the affine-link family of `thm:part2`(c), along the sequence.
At each large `n` the block data come from `affK_blockData` ((FR1) + (FR3) + `δ'` proved, (FR2) = `AffFR2`) at the
explicit choices: raw bounds `R = max(B₀,B₁)`, `R_σ = σ₀²e^{B₂/σ₀²}`, `σ_lo = σ₀²e^{-B₂/σ₀²}`; cube side
`ρₙ = e^{dLₙ}Kₙ^{-1}Lₙ^{-κ₃}/C₄` (`affRho`, `κ₃ = (κ₁+2)d+4`, `C₄ = 3M/2 ≍ Lₙ`); band radius `Kₙ^f = e^{Lₙ}Lₙ^{-κ₁}`
(`affKf`); separation level `b_β = 2/Lₙ` (the far set), `c₀ = c'c_v log(3/2)²/2`; `Cρ = 2`, `C₂ = 4/(s-d)`.
All side conditions (`hρn`, `hnK`, the band, `hc₀`, ...) are proved for large `n` from `Lₙ → ∞`, `Kₙ = e^{2β₀Lₙ}`.

* Real helpers (general): `ev_rpow_exp_le`, `le_exp_rpow_of`, `exp_div_exp_rpow`, `count_lower`.
* `affKf`, `affRho`, `affAf` (the far set in plain coordinates), `affC4_ge`, `affC4_le`.
* **`affK_blocksEv_of_FR2`**: `P2FarBlocksCev` for `affModelK` on `P2far(1, L, 2, box) × {η₀}` from (FR2) at the rates
  (`(ε+ε')² ≤ C_εLₙ^{-2-η}`), for boxes with `max(B₀,B₁) ≤ (β₀-β_m)/2`, a lattice step `0 < sₙ ≤ C Lₙ`, a half-space.
* **`affFamilyK_nlbeta_c_box_FR2`**: `thm:part2`(c) on `H = {η₀}` with (FR2) as the only far-region input.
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

/-! ### Real-variable helpers -/

/-- `x^s e^{-bx} ≤ c` for all large `x` (`b, c > 0`). -/
theorem ev_rpow_exp_le (s b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ s * Real.exp (-b * x) ≤ c :=
  ((tendsto_order.1 (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb)).2 c hc).mono fun _ h => h.le

/-- `M x^j ≤ e^x x^{-κ}` from `x^{j+κ}e^{-x} ≤ 1/M`. -/
theorem le_exp_rpow_of {x κ j M : ℝ} (hx : 0 < x) (hM : 0 < M)
    (h : x ^ (j + κ) * Real.exp (-1 * x) ≤ 1 / M) : M * x ^ j ≤ Real.exp x * x ^ (-κ) := by
  rw [Real.rpow_add hx, neg_one_mul, Real.exp_neg] at h
  rw [Real.rpow_neg hx.le]
  have hk : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  have he : 0 < Real.exp x := Real.exp_pos x
  rw [← div_eq_mul_inv, le_div_iff₀ hk]
  rw [← div_eq_mul_inv, div_le_div_iff₀ he hM, one_mul] at h
  calc M * x ^ j * x ^ κ = x ^ j * x ^ κ * M := by ring
    _ ≤ _ := h

/-- `e^{ex}/e^{bx}·x^{-k} = x^{-k}e^{-(b-e)x}`. -/
theorem exp_div_exp_rpow (e b k x : ℝ) :
    Real.exp (e * x) / Real.exp (b * x) * x ^ (-k) = x ^ (-k) * Real.exp (-(b - e) * x) := by
  rw [← Real.exp_sub, mul_comm]; congr 2; ring

/-- **Counting**: `c/C^d e^{dx}x^{-(κ+2)d} ≤ c(e^x x^{-κ})^d/s^d` for `0 < s ≤ Cx`, `x ≥ 1`. -/
theorem count_lower {c C s x κ : ℝ} (dd : ℕ) (hc : 0 ≤ c) (hC : 0 < C) (hs : 0 < s) (hsx : s ≤ C * x)
    (hx : 1 ≤ x) (hκ : 0 ≤ κ) :
    c / C ^ dd * Real.exp (dd * x) * x ^ (-((κ + 2) * dd)) ≤ c * (Real.exp x * x ^ (-κ)) ^ dd / s ^ dd := by
  have hx0 : 0 < x := by linarith
  have e1 : Real.exp (dd * x) = Real.exp x ^ dd := by rw [← Real.exp_natCast_mul]
  have e2 : x ^ (-((κ + 2) * dd)) = (x ^ (-κ)) ^ dd * ((x ^ (2 : ℝ)) ^ dd)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le,
      ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e1, e2, mul_pow]
  have hsd : s ^ dd ≤ (C * x) ^ dd := pow_le_pow_left₀ hs.le hsx dd
  have hx2 : (C * x) ^ dd ≤ C ^ dd * (x ^ (2 : ℝ)) ^ dd := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le ?_ dd) (by positivity)
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hpos : 0 < s ^ dd := pow_pos hs dd
  have hA : 0 ≤ c * (Real.exp x ^ dd * (x ^ (-κ)) ^ dd) := by positivity
  calc c / C ^ dd * Real.exp x ^ dd * ((x ^ (-κ)) ^ dd * ((x ^ (2 : ℝ)) ^ dd)⁻¹)
      = c * (Real.exp x ^ dd * (x ^ (-κ)) ^ dd) / (C ^ dd * (x ^ (2 : ℝ)) ^ dd) := by
        field_simp
    _ ≤ c * (Real.exp x ^ dd * (x ^ (-κ)) ^ dd) / s ^ dd :=
        div_le_div_of_nonneg_left hA hpos (hsd.trans hx2)

/-! ### The per-`n` choices -/

/-- The band radius `Kₙ^f = e^{Lₙ}Lₙ^{-κ₁}` (`= N_n/M_n`). -/
def affKf (L : ℕ → ℝ) (κ₁ : ℝ) (n : ℕ) : ℝ := Real.exp (L n) * L n ^ (-κ₁)

/-- The cube side `ρₙ = e^{dLₙ}Kₙ^{-1}Lₙ^{-κ₃}/C₄` (the rate of `cor:far`(c) divided by `C₄ ≍ Lₙ`). -/
def affRho (dR : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (κ₃ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (dR * L n) / (K n : ℝ) * L n ^ (-κ₃) / affC4 a η0 L n

/-- The far set in plain coordinates: `θ₂ = η₀`, `|Δₙₐθ₁ₐ| ≤ Bₐ`, `2/Lₙ ≤ |Δₙ₁θ₁₁|`. -/
def affAf (Δ : ℕ → Fin (2 + 1) → ℝ) (L : ℕ → ℝ) (B : Fin (2 + 1) → ℝ) (n : ℕ) :
    Set ((Fin (2 + 1) → ℝ) × P2Vec r) :=
  {θ | θ.2 = η0 ∧ (∀ b, |Δ n b * θ.1 b| ≤ B b) ∧ 2 / L n ≤ |Δ n 1 * θ.1 1|}

lemma affC4_ge (L : ℕ → ℝ) (n : ℕ) : 9 / 2 ≤ affC4 a η0 L n := by
  unfold affC4; push_cast
  have := abs_nonneg (L n); have := abs_nonneg (Real.log (a η0)); linarith

lemma affC4_le (L : ℕ → ℝ) (n : ℕ) (hx : 1 ≤ L n) :
    affC4 a η0 L n ≤ 3 * (|Real.log (a η0)| + 5) * L n := by
  unfold affC4; push_cast
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L n)]
  have := abs_nonneg (Real.log (a η0))
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **`hblocks` of `affFamilyK_nlbeta_c_box_BlocksEv` from (FR2) alone**: `P2FarBlocksCev` for the covariances of
`affModelK` on `P2far(1, L, 2, box) × {η₀}`, with (FR1), (FR3), `δ'`, the cover count and all rates proved, given the
box constraint `max(B₀, B₁) ≤ (β₀-β_m)/2` (the raw far set lies where the link is affine), a lattice step
`0 < sₙ ≤ C Lₙ`, a half-space `H`, and (FR2) (`AffFR2`) at the explicit choices `ρₙ = affRho`, `Kₙ^f = affKf`
(`κ₃ = (κ₁+2)d + 4`) with `(ε+ε')² ≤ C_εLₙ^{-2-η}`. -/
theorem affK_blocksEv_of_FR2 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ}
    (hB : ∀ b, 0 < B b) (hBβ : max (B 0) (B 1) ≤ Wq.h) {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (sp : ℕ → ℝ) {Csp : ℝ} (hCsp : 0 < Csp) (hsp : ∀ᶠ n in atTop, 0 < sp n ∧ sp n ≤ Csp * L n)
    (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H u)
    (hFR2 : ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        AffFR2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n
          ((fun θ : (Fin (2 + 1) → ℝ) × P2Vec r =>
            affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1) ''
            affAf η0 ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L B n)
          (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) (sp n) (affKf L κ₁ n) H wr cN ε ε') :
    P2FarBlocksCev (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss
      (P2far (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0})
      (Fin 3 → ℤ) (Fin d → ℤ) L d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβm0 : 0 < βm := by linarith
  have hβ0 : 0 < β0 := by linarith
  obtain ⟨C₀s, cs, c', Cs, hC₀s, hcs, hc', hCs, HB⟩ := affK_blockData a ha hdm hmβ Wq τ0 η0 (r := r) hd
  obtain ⟨Cε, η, hCε, hη, hev⟩ := hFR2
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  -- constants
  set R : ℝ := max (B 0) (B 1) with hRdef
  set Rσ : ℝ := σ0sq * Real.exp (B 2 / σ0sq)
  set σlo : ℝ := σ0sq * Real.exp (-(B 2) / σ0sq)
  set κ₃ : ℝ := (κ₁ + 2) * d + 4
  set sR : ℝ := (d + 2 * (β0 - R)) / 2
  have hR0 : 0 ≤ R := (hB 0).le.trans (le_max_left _ _)
  have hRβ0 : R < β0 := by (have := Wq.pos; have := Wq.lt; linarith)
  have h2R : (d : ℝ) < 2 * (β0 - R) := by (have := Wq.pos; have := Wq.lt; linarith)
  have hsR : (d : ℝ) < sR := by simp only [sR]; linarith
  set g : ℝ := 2 * (β0 - R) - sR
  have hg : 0 < g := by simp only [g, sR]; linarith
  have hσlo : 0 < σlo := by positivity
  set C₂ : ℝ := 4 / (sR - d)
  have hC₂ : 0 ≤ C₂ := div_nonneg (by norm_num) (by linarith)
  have hexp : 2 + 2 ≤ C₂ * (sR - d) := by
    simp only [C₂]; rw [div_mul_cancel₀ _ (by linarith : sR - d ≠ 0)]; norm_num
  set Cd : ℝ := 8 * (C₂ + 1) + 8 / σlo
  set la : ℝ := |Real.log (a η0)|
  set l : ℝ := Real.log (3 / 2)
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  have hl1 : l ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); simp only [l]; linarith
  have hcv : 0 < bandCv d := bandCv_pos hd
  set c₀ : ℝ := c' * bandCv d * l ^ 2 / 2
  set cm : ℝ := cs / Csp ^ d
  set Mx : ℝ := max R Rσ
  have hMx : 0 ≤ Mx := hR0.trans (le_max_left _ _)
  set CN : ℝ := 3 * (Real.log (2 * (2 * Mx) + 2) / Real.log 2 + 2)
  have hCN : 0 ≤ CN := by
    have : 0 ≤ Real.log (2 * (2 * Mx) + 2) := Real.log_nonneg (by linarith)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  set Ca : ℝ := (2 / min (a η0) 1) ^ (β0 + R)
  have hCa : 0 ≤ Ca := Real.rpow_nonneg (div_nonneg zero_le_two (le_min (ha η0).le zero_le_one)) _
  set vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol : 0 ≤ vol := measureReal_nonneg
  set Kc : ℝ := max (Real.exp (τ0 + R) * Ca * Real.exp 1 * d * vol / (sR - d) / 2) 1
  have hKc : 0 < Kc := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M1 : ℝ := max (max (C₀s * Csp) (4 * √d * Csp)) 1
  have hM1 : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M2 : ℝ := 2 * Cs * (1 + 8 * R) * Csp / (bandCv d * l ^ 2) + 1
  have hM2 : 0 < M2 := by have : 0 ≤ 2 * Cs * (1 + 8 * R) * Csp / (bandCv d * l ^ 2) := by positivity
                          linarith
  -- the eventual facts in `x = Lₙ`
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  have X0 := hLt.eventually (eventually_ge_atTop (max (max 1 (a η0 + 1)) (2 / B 1)))
  have X1 := hLt.eventually (ev_rpow_exp_le (-κ₃) (2 * β0 - d) (min 1 (min g (σlo / 2))) (by linarith)
    (lt_min one_pos (lt_min hg (by positivity))))
  have X2 := hLt.eventually (ev_rpow_exp_le (κ₃ + 1) (2 * β0 + d) (1 / (3 * (la + 5))) (by linarith)
    (by positivity))
  have X3 := hLt.eventually (ev_rpow_exp_le 0 (2 * (β0 - R)) (1 / Kc) (by linarith) (by positivity))
  have X4 := hLt.eventually (ev_rpow_exp_le (1 + κ₁) 1 (1 / M1) one_pos (by positivity))
  have X5 := hLt.eventually (ev_rpow_exp_le (3 + κ₁) 1 (1 / M2) one_pos (by positivity))
  refine ⟨c₀, affAf η0 Δ L B, κ₁, κ₃, η, cm, Cd, 3, Cε, CN, by positivity, by positivity, by positivity,
    by norm_num, hCε, hCN, hη, hκ₁, by simp only [κ₃]; linarith, fun n p hp => ⟨hp.2.2, hp.1, hp.2.1⟩, ?_⟩
  filter_upwards [hev, hsp, affK_hN hβ0 L K hL hK, hK.eventually_ge_atTop 3, X0, X1, X2, X3, X4, X5] with n hFn
    hspn hKn hK3 hx0 hx1 hx2 hx3 hx4 hx5
  obtain ⟨wr, cN, ε, ε', hcN, h0, h0', hε, hrate, hF⟩ := hFn
  set x := L n with hxdef
  have hx1' : 1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx0)
  have hxa : a η0 + 1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx0)
  have hxB : 2 / B 1 ≤ x := (le_max_right _ _).trans hx0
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
  set C4 : ℝ := affC4 a η0 L n
  have hC4 : 9 / 2 ≤ C4 := affC4_ge a η0 L n
  have hC4le : C4 ≤ 3 * (la + 5) * x := affC4_le a η0 L n hx1'
  have hC40 : 0 < C4 := by linarith
  set ρ : ℝ := affRho a η0 d L K κ₃ n
  have hρe : ρ = ρr / C4 := rfl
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
  have hnK : 4 * (Real.exp (τ0 + R + 2 * |L n| * R) * Ca * Real.exp 1 * d * vol / (sR - d)) / (C'n * σlo) ≤
      (K n : ℝ) := by
    rw [div_le_iff₀ hC'σ0]
    rw [Real.rpow_zero, one_mul] at hx3
    have hKc' : Kc * Real.exp (2 * R * x) ≤ Real.exp (2 * β0 * x) := by
      have h1 : Kc * Real.exp (-(2 * (β0 - R)) * x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hx3 hKc.le
        rwa [mul_one_div_cancel hKc.ne'] at this
      have e : Kc * Real.exp (2 * R * x) = Kc * Real.exp (-(2 * (β0 - R)) * x) * Real.exp (2 * β0 * x) := by
        rw [mul_assoc Kc, ← Real.exp_add]; congr 2; ring
      rw [e]
      calc Kc * Real.exp (-(2 * (β0 - R)) * x) * Real.exp (2 * β0 * x) ≤ 1 * Real.exp (2 * β0 * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := one_mul _
    have hT : Real.exp (τ0 + R) * Ca * Real.exp 1 * d * vol / (sR - d) / 2 ≤ Kc := le_max_left _ _
    have hsd : 0 < sR - d := by linarith
    have hT0 : 0 ≤ Real.exp (τ0 + R) * Ca * Real.exp 1 * d * vol / (sR - d) := by positivity
    have e : Real.exp (τ0 + R + 2 * |L n| * R) * Ca * Real.exp 1 * d * vol / (sR - d) =
        Real.exp (τ0 + R) * Ca * Real.exp 1 * d * vol / (sR - d) * Real.exp (2 * R * x) := by
      rw [abs_of_nonneg hxpos.le, show τ0 + R + 2 * x * R = (τ0 + R) + 2 * R * x by ring, Real.exp_add]; ring
    rw [e, hKn]
    have hE : 0 < Real.exp (2 * R * x) := Real.exp_pos _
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
  have haK : a η0 ≤ 4 * Kf ^ 2 / 9 := by
    have := (ha η0).le
    have h1 : (a η0 + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hxa 2
    have h2 : x ^ 2 ≤ Kf ^ 2 := pow_le_pow_left₀ (by linarith) hKx 2
    nlinarith [sq_nonneg (a η0 - 1)]
  have hKfn : Kf ≤ (K n : ℝ) := by
    rw [hKfe, hKn]
    have h1 : x ^ (-κ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1' (neg_nonpos.2 hκ₁)
    have h2 : Real.exp x ≤ Real.exp (2 * β0 * x) := Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp x * x ^ (-κ₁) ≤ Real.exp x * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact h2
  have hbβ : ∀ θ ∈ affAf η0 Δ L B n, 2 / x ≤ |affRaw Δ σ0sq n θ.1 1| := fun θ hθ => by
    simpa [affRaw] using hθ.2.2
  have hc₀ : c₀ / x ^ 2 ≤ c' * (bandCv d * min ((2 / x * l / 2) ^ 2) 1 -
      Cs * (sp n / Kf + 8 * R / Kf * sp n)) := by
    have hlx : 2 / x * l / 2 = l / x := by field_simp
    have hmin : min ((2 / x * l / 2) ^ 2) 1 = l ^ 2 / x ^ 2 := by
      rw [hlx, div_pow]
      refine min_eq_left ?_
      rw [div_le_one (by positivity)]
      nlinarith
    rw [hmin]
    have hKf0 : 0 < Kf := by linarith
    have hrem : Cs * (sp n / Kf + 8 * R / Kf * sp n) ≤ bandCv d * l ^ 2 / (2 * x ^ 2) := by
      have e : Cs * (sp n / Kf + 8 * R / Kf * sp n) = Cs * (1 + 8 * R) * sp n / Kf := by field_simp
      rw [e, div_le_div_iff₀ hKf0 (by positivity)]
      have hA : 0 ≤ Cs * (1 + 8 * R) := by positivity
      have h1 : Cs * (1 + 8 * R) * sp n ≤ Cs * (1 + 8 * R) * (Csp * x) := mul_le_mul_of_nonneg_left hspx hA
      have hM2' : 2 * Cs * (1 + 8 * R) * Csp ≤ M2 * (bandCv d * l ^ 2) := by
        have hb : 0 < bandCv d * l ^ 2 := by positivity
        simp only [M2]; rw [add_mul, div_mul_cancel₀ _ hb.ne']; linarith
      have h3 : bandCv d * l ^ 2 * (M2 * x ^ 3) ≤ bandCv d * l ^ 2 * Kf :=
        mul_le_mul_of_nonneg_left hK5 (by positivity)
      have hx2 : 0 ≤ x ^ 3 := by positivity
      have h4 : 2 * Cs * (1 + 8 * R) * Csp * x ^ 3 ≤ M2 * (bandCv d * l ^ 2) * x ^ 3 :=
        mul_le_mul_of_nonneg_right hM2' hx2
      calc Cs * (1 + 8 * R) * sp n * (2 * x ^ 2) ≤ Cs * (1 + 8 * R) * (Csp * x) * (2 * x ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * Cs * (1 + 8 * R) * Csp * x ^ 3 := by ring
        _ ≤ M2 * (bandCv d * l ^ 2) * x ^ 3 := h4
        _ = bandCv d * l ^ 2 * (M2 * x ^ 3) := by ring
        _ ≤ _ := h3
    have e2 : c₀ / x ^ 2 = c' * (bandCv d * (l ^ 2 / x ^ 2) - bandCv d * l ^ 2 / (2 * x ^ 2)) := by
      simp only [c₀]; field_simp; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    linarith
  -- the far set
  have hΔ1 : 0 < Δ n 1 := P.natΔ_pos L K xd σ0sq n 1
  have hne : (affAf η0 Δ L B n).Nonempty := by
    refine ⟨(fun b => if b = 1 then 2 / (x * Δ n 1) else 0, η0), rfl, fun b => ?_, ?_⟩
    · have h2x : 2 / x ≤ B 1 := by rw [div_le_iff₀ hxpos]; rw [div_le_iff₀ (hB 1)] at hxB; linarith
      fin_cases b
      · simp; exact (hB 0).le
      · simp only [Fin.mk_one, ite_true]
        rw [show Δ n 1 * (2 / (x * Δ n 1)) = 2 / x by field_simp, abs_of_pos (by positivity)]
        exact h2x
      · simp; exact (hB 2).le
    · simp only [ite_true]
      rw [show Δ n 1 * (2 / (x * Δ n 1)) = 2 / x by field_simp, abs_of_pos (by positivity)]
  have hraw2 : ∀ θ ∈ affAf η0 Δ L B n, affRaw Δ σ0sq n θ.1 2 = σ0sq * Real.exp (Δ n 2 * θ.1 2 / σ0sq) :=
    fun θ _ => by simp [affRaw]
  have hΘ : ∀ θ ∈ affAf η0 Δ L B n, θ.2 = η0 ∧ |affRaw Δ σ0sq n θ.1 0| ≤ R ∧ |affRaw Δ σ0sq n θ.1 1| ≤ R ∧
      |affRaw Δ σ0sq n θ.1 2| ≤ Rσ := fun θ hθ => by
    refine ⟨hθ.1, ?_, ?_, ?_⟩
    · have h : |Δ n 0 * θ.1 0| ≤ R := (hθ.2.1 0).trans (le_max_left _ _)
      simpa only [affRaw, Matrix.cons_val_zero] using h
    · have h : |Δ n 1 * θ.1 1| ≤ R := (hθ.2.1 1).trans (le_max_right _ _)
      simpa only [affRaw, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using h
    · rw [hraw2 θ hθ, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hσ.le
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hθ.2.1 2)) hσ.le
  have hσl : ∀ θ ∈ affAf η0 Δ L B n, σlo ≤ affRaw Δ σ0sq n θ.1 2 := fun θ hθ => by
    rw [hraw2 θ hθ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hσ.le
    refine div_le_div_of_nonneg_right ?_ hσ.le
    have := (hθ.2.1 2)
    have := neg_abs_le (Δ n 2 * θ.1 2)
    linarith
  obtain ⟨Bk, hδ, hδ', hBε, hBε', hBL, hBK, hcard, hcnt⟩ := HB L K xd σ0sq hσ n (affAf η0 Δ L B n) hne hR0 hBβ hΘ
    hρpos hρ1 hρs hsR (n' := K n) (C₂ := C₂) (C' := C'n) (Cρ := 2) hn3 rfl hC₂ hσlo hσl hρσ hρn hC' hC'σ hexp hnK
    H u hH Kf (sp n) hKf1 hsp0 hspK hspd haK hKfn (bβ := 2 / x) (by positivity) hbβ (c₀ := c₀) (Lb := L n) hc₀
    wr hcN h0 h0' hε hF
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
    have hc1 : (1 : ℝ) ≤ Bk.s.card := by exact_mod_cast Bk.hs.card_pos
    have hb : 0 < 4 * Mx / ρ + 2 := by positivity
    have h1 : Real.log (Bk.s.card) ≤ 3 * Real.log (4 * Mx / ρ + 2) := by
      have := Real.log_pow (4 * Mx / ρ + 2) 3
      push_cast at this
      rw [← this]; exact Real.log_le_log (by linarith) hcard
    have h2 := log_cover_le_log_n (q := 3) (R := 2 * Mx) (a := 2) (by positivity) (by linarith) hρn
      (hρle.trans hρr1)
    rw [show 2 * (2 * Mx) / ρ = 4 * Mx / ρ by ring] at h2
    push_cast at h2
    simp only [CN]
    linarith

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes with (FR2) as the only far-region input**: as
`affFamilyK_nlbeta_c_box_BlocksEv`, with `hblocks` derived (`affK_blocksEv_of_FR2`: (FR1), (FR3), the cover count and
the rates of `cor:far`(c) proved) from (FR2) at the explicit `ρₙ`, `Kₙ^f` (`AffFR2`, under the design hypotheses), on
boxes with `max(B₀, B₁) ≤ (β₀-β_m)/2`, a lattice step `0 < sₙ ≤ C Lₙ` and a half-space `H`. -/
theorem affFamilyK_nlbeta_c_box_FR2 (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hBβ : max (B 0) (B 1) ≤ Wq.h) (hCh : 0 < Ch) {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (sp : ℕ → ℝ) {Csp : ℝ} (hCsp : 0 < Csp) (hsp : ∀ᶠ n in atTop, 0 < sp n ∧ sp n ≤ Csp * L n)
    (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (hH : HalfSpaceLike H u)
    (hFR2 : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) → ∃ Cε η : ℝ, 0 ≤ Cε ∧ 0 < η ∧ ∀ᶠ n in atTop,
      ∃ (wr : (Fin d → ℤ) → Fin (K n) → ℂ) (cN ε ε' : ℝ), 0 < cN ∧ 0 ≤ ε ∧ 0 ≤ ε' ∧ ε + ε' ≤ 1 / 20 ∧
        (ε + ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
        AffFR2 a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n
          ((fun θ : (Fin (2 + 1) → ℝ) × P2Vec r =>
            affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1) ''
            affAf η0 ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L B n)
          (affRho a η0 d L K ((κ₁ + 2) * d + 4) n) (sp n) (affKf L κ₁ n) H wr cN ε ε')
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  affFamilyK_nlbeta_c_box_BlocksEv a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (fun hb' hdes' => affK_blocksEv_of_FR2 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL A0 hK w Cn hB hBβ hκ₁ sp
      hCsp hsp H u hH (hFR2 hb' hdes')) hb hdes

end MLEJets.NlBetaW
