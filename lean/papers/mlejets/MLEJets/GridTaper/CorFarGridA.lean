import MLEJets.GridTaper.FarGridBlocksSeq
import MLEJets.GridTaper.FarGridSeq
import MLEJets.GridTaper.FarBlockDataGrid
import GaussianLean.Covering.CubeCover
import GaussianLean.Lattice.GridDesignCard
import GaussianLean.Lattice.BandHalfSpace

/-!
# `cor:far`(a) on grids along `hₙ → 0` and `thm:far-U` on grids

* `cor_far_budget_a_ev`: `cor_far_budget_a` with its hypotheses required only eventually.
* `farDensProb_eq_zero_of_empty`, `farDensProb_le_of_blockData`: the far bound at one `n`.
* `cor_far_grid_a`: **`cor:far`(a)** for the grid model `Σₙ(θ) = Σ_{hₙ}[f_{e(θ)}]` along `hₙ → 0⁺`, `Λₙ = log(1/hₙ)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.FarGridA

open MeasureTheory Filter Topology Real Finset GaussianLean MLEJets.FarBlocks MLEJets.Bridge
open scoped ENNReal

/-- **`cor_far_budget_a` with eventual hypotheses.** -/
theorem cor_far_budget_a_ev {L n m δ δ' εb N : ℕ → ℝ} (hL : Tendsto L atTop atTop) {d q : ℕ} (hd : 1 ≤ d)
    {cn cm C' cs Cε CN cA CA c₀ : ℝ} (hcn : 0 < cn) (hcm : 0 < cm) (hC'cs : 0 ≤ C' * cs) (hCε : 0 ≤ Cε)
    (hCN : 1 ≤ CN) (hcA : 0 < cA) (hCA : 0 ≤ CA) (hc₀ : 0 < c₀)
    (hev : ∀ᶠ k in atTop, cn * exp (L k) ≤ n k ∧ cm * n k * L k ^ (-(2 * d : ℝ)) ≤ m k ∧
      δ k = C' * cs * L k ^ (-(2 * d + 2 : ℝ)) ∧ δ' k = C' * cs * L k ^ (-(2 * d + 2 : ℝ)) ∧
      εb k ^ 2 ≤ Cε * L k ^ (-(8 : ℝ)))
    (hN : ∀ k, N k = CN * L k ^ ((2 * d + 3) * q : ℝ))
    (hsmall : C' * cs ≤ cA * c₀ * cm) :
    (∀ᶠ k in atTop, n k * δ k / 4 + cA * m k * δ' k + CA * m k * εb k ^ 2 ≤ cA * c₀ * m k / L k ^ 2 / 2) ∧
    Tendsto (fun k => cA * c₀ * m k / L k ^ 2) atTop atTop ∧
    Tendsto (fun k => Real.log (N k) / (cA * c₀ * m k / L k ^ 2)) atTop (𝓝 0) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  have hsh : ∀ k, cn * exp (L (k + k₀)) ≤ n (k + k₀) ∧ cm * n (k + k₀) * L (k + k₀) ^ (-(2 * d : ℝ)) ≤ m (k + k₀) ∧
      δ (k + k₀) = C' * cs * L (k + k₀) ^ (-(2 * d + 2 : ℝ)) ∧
      δ' (k + k₀) = C' * cs * L (k + k₀) ^ (-(2 * d + 2 : ℝ)) ∧
      εb (k + k₀) ^ 2 ≤ Cε * L (k + k₀) ^ (-(8 : ℝ)) := fun k => hk₀ _ (Nat.le_add_left _ _)
  obtain ⟨h1, h2, h3⟩ := cor_far_budget_a (L := fun k => L (k + k₀)) (n := fun k => n (k + k₀))
    (m := fun k => m (k + k₀)) (δ := fun k => δ (k + k₀)) (δ' := fun k => δ' (k + k₀))
    (εb := fun k => εb (k + k₀)) (N := fun k => N (k + k₀)) ((tendsto_add_atTop_iff_nat k₀).2 hL) hd hcn hcm
    hC'cs hCε hCN hcA hCA hc₀ (fun k => (hsh k).1) (fun k => (hsh k).2.1) (fun k => (hsh k).2.2.1)
    (fun k => (hsh k).2.2.2.1) (fun k => (hsh k).2.2.2.2) (fun k => hN _) hsmall
  refine ⟨?_, (tendsto_add_atTop_iff_nat k₀).1 h2, (tendsto_add_atTop_iff_nat k₀).1 h3⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 h1
  refine eventually_atTop.2 ⟨a + k₀, fun b hb => ?_⟩
  have := ha (b - k₀) (by omega)
  rwa [Nat.sub_add_cancel (by omega : k₀ ≤ b)] at this

/-! ### Rate arithmetic for `cor:far`(a) -/

/-- `m ≍ n Λ^{-2d}`: the card lower bound `c_m K^d/s^d ≤ 2#𝒦` (`K = π/(2h)`, `s = 2π⌈Λ²⌉/L_χ`) gives
`c'_m n' Λ^{-2d} ≤ 2#𝒦` for `n' = (2R+3)^d h^{-d}`. -/
lemma rate_m_grid {d : ℕ} {h Λ Lχ cm R X : ℝ} (hh : 0 < h) (hΛ : 1 ≤ Λ) (hLχ : 0 < Lχ) (hcm : 0 < cm)
    (hR : 0 ≤ R) (hX : cm * (π / (2 * h)) ^ d / (2 * π * ⌈Λ ^ 2⌉₊ / Lχ) ^ d ≤ X) :
    cm * (Lχ / 8) ^ d / (2 * R + 3) ^ d * ((2 * R + 3) ^ d / h ^ d) * Λ ^ (-(2 * d : ℝ)) ≤ X := by
  refine le_trans ?_ hX
  have hΛ0 : 0 < Λ := by linarith
  have hs1 : (⌈Λ ^ 2⌉₊ : ℝ) ≤ 2 * Λ ^ 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg Λ)
    nlinarith
  have hs0 : 0 < 2 * π * (⌈Λ ^ 2⌉₊ : ℝ) / Lχ := by
    have : (1 : ℝ) ≤ ⌈Λ ^ 2⌉₊ := by
      have : (1 : ℝ) ≤ Λ ^ 2 := by nlinarith
      exact this.trans (Nat.le_ceil _)
    positivity
  have hsle : 2 * π * (⌈Λ ^ 2⌉₊ : ℝ) / Lχ ≤ 4 * π * Λ ^ 2 / Lχ := by
    exact div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hLχ.le
  have hR3 : 0 < (2 * R + 3) ^ d := by positivity
  have e1 : Λ ^ (-(2 * d : ℝ)) = ((Λ ^ 2) ^ d)⁻¹ := by
    rw [rpow_neg hΛ0.le, show (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, rpow_natCast, pow_mul]
  have e2 : cm * (Lχ / 8) ^ d / (2 * R + 3) ^ d * ((2 * R + 3) ^ d / h ^ d) * Λ ^ (-(2 * d : ℝ)) =
      cm * (π / (2 * h)) ^ d / (4 * π * Λ ^ 2 / Lχ) ^ d := by
    rw [e1, div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, show (8 : ℝ) ^ d = 2 ^ d * 4 ^ d by
      rw [← mul_pow]; norm_num]
    have : (0 : ℝ) < π := pi_pos
    field_simp
  rw [e2]
  gcongr

/-- `#cubes ≤ C_N Λ^{(2d+3)q}` for `ρ = c_*Λ^{-2d-3}`, `Λ ≥ 1`. -/
lemma rate_N_grid {d q : ℕ} {Λ R cs : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) (hcs : 0 < cs) :
    (4 * R / (cs * Λ ^ (-(2 * d + 3 : ℝ))) + 3) ^ q ≤ (4 * R / cs + 3) ^ q * Λ ^ ((2 * d + 3) * q : ℝ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hp : 1 ≤ Λ ^ (2 * d + 3 : ℝ) := one_le_rpow hΛ (by positivity)
  have e : 4 * R / (cs * Λ ^ (-(2 * d + 3 : ℝ))) = 4 * R / cs * Λ ^ (2 * d + 3 : ℝ) := by
    rw [rpow_neg hΛ0.le]; field_simp
  rw [e, rpow_mul hΛ0.le, rpow_natCast, ← mul_pow]
  gcongr
  have : 0 ≤ 4 * R / cs := by positivity
  nlinarith

/-- `δ₁ = C_p a Λ` with `a = k ρ`, `ρ = c_* Λ^{-2d-3}`: `2δ₁ = (2C_p k) c_* Λ^{-2d-2}`. -/
lemma rate_delta_grid {d : ℕ} {Λ Cp k cs : ℝ} (hΛ : 0 < Λ) :
    2 * (Cp * (k * (cs * Λ ^ (-(2 * d + 3 : ℝ)))) * Λ) = 2 * Cp * k * cs * Λ ^ (-(2 * d + 2 : ℝ)) := by
  have : Λ ^ (-(2 * d + 2 : ℝ)) = Λ ^ (-(2 * d + 3 : ℝ)) * Λ := by
    rw [← rpow_add_one hΛ.ne']; congr 1; ring
  rw [this]; ring

/-- `ε ≤ C_e Λ^{-4}` gives `ε² ≤ C_e² Λ^{-8}`. -/
lemma rate_eps_grid {Λ ε Ce : ℝ} (hΛ : 0 < Λ) (hε : 0 ≤ ε) (h : ε ≤ Ce / Λ ^ 4) :
    ε ^ 2 ≤ Ce ^ 2 * Λ ^ (-(8 : ℝ)) := by
  have e : Λ ^ (-(8 : ℝ)) = (Λ ^ 4) ⁻¹ ^ 2 := by
    rw [rpow_neg hΛ.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow, ← pow_mul]
  rw [e, ← mul_pow, ← div_eq_mul_inv]
  exact pow_le_pow_left₀ hε h 2

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- The far bound over an empty set vanishes. -/
lemma farDensProb_eq_zero_of_empty (C : CovData m q N) (n : ℕ) {A : Set ((Fin q → ℝ) × N)} (hA : A = ∅)
    (t : ℝ) : farDensProb C n A t = 0 := by
  subst hA
  unfold farDensProb
  have : {x : Fin (m n) → ℝ | ENNReal.ofReal (Real.exp (-t)) *
      ENNReal.ofReal (gaussDens (C.Sig n 0 C.η₀) x) ≤
      ⨆ θ ∈ (∅ : Set ((Fin q → ℝ) × N)), ENNReal.ofReal (gaussDens (C.Sig n θ.1 θ.2) x)} = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot, Set.mem_ofPred_eq, iff_false, not_le]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
      (ENNReal.ofReal_pos.2 (by
        have := (C.Sig_pd n 0 C.η₀).det_pos
        unfold gaussDens; positivity)).ne'
  rw [this, measure_empty]

/-- **The far bound at one `n`** from block data for the grid covariances identified with `C`. -/
lemma farDensProb_le_of_blockData {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} (C : CovData m q N) (n : ℕ)
    {A : Set ((Fin q → ℝ) × N)} {S₀ : Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Sig : (Fin q → ℝ) × N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (B : FarBlockData ((Fin q → ℝ) × N) ι κ' c₀ S₀ Sig A) (hS : S₀ = C.Sig n 0 C.η₀)
    (hSig : Sig = fun θ => C.Sig n θ.1 θ.2) (hb : B.budget) :
    farDensProb C n A (B.kap / 2) ≤ ENNReal.ofReal (B.s.card * exp (-B.kap / 4)) := by
  subst hS hSig
  refine (B.prob_le (C.Sig_pd n 0 C.η₀) (fun θ => C.Sig_pd n θ.1 θ.2) _).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (B.exponent_le hb le_rfl)) (by positivity)

open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Taper MLEJets.FarGrid GaussianLean.Covering in
/-- **`cor:far`(a) on grids** (`supp/tool_far.tex`, Corollary `cor:far`(a)), along `hₙ → 0⁺` with `Λₙ = log(1/hₙ)`.

The model: `Σₙ(θ) = Σ_{hₙ}[f_{e(θ)}]` (`gridSig`, the grid covariance of the spectral density `f_p` at the design
`hₙ mₙ(i)`), where `e : (ℝ^q × N) → ℝ^{q'}` embeds the parameter `θ = (u, η)` in the paper's coordinates
`p ∈ 𝒫 ⊆ 𝒫'` ("nuisance and noise variance being coordinates of `p`"), `e(0, η₀) = p₀`. Hypotheses (the paper's):
* the grid design on `D`: all grid points of the open nonempty `D°` are observed, all observed points lie in
  `|x| ≤ R_D` (`D` bounded);
* the bounds of `sec:far-brackets` on the open convex `𝒫' = U ⊇ 𝒫` (`𝒫` bounded): the class `𝒢` at exponent
  `s(p) ∈ [s₋, s₊ - 1]` (`InFarClass`) and the Euclidean log-score bound `|∂_{p_a}log f_p(ω)| ≤ M(1+log(1+|ω|))`;
* `eq:far-bandgrid` at `a = 0`: for `p ∈ 𝒫` with `|β - β₀| ≥ 1/Λₙ`,
  `h^d ∫_{B_h} min{log(f_{p,h}/f_{0,h})², 1} ≥ c_b min{(β-β₀)², 1}` for large `n`;
* `C₀ ≥ 1` and the far set `Aₙ ⊆ {θ : e(θ) ∈ 𝒫, |β - β₀| ≥ C₀/Λₙ}`.
Conclusion: there is `κₙ → ∞` (`κₙ = c_A c₀ m Λₙ^{-2}`, `m = 2#𝒦 ≍ h^{-d}Λ^{-2d}`) with
`P₀(sup_{Aₙ} Lₙ ≥ -κₙ/2) ≤ farDensProb C n Aₙ (κₙ/2) → 0`. The cover (`exists_cube_cover`, `ρ = c_*Λ^{-2d-3}`), the
fold-level brackets (`fold_bracket_cube`), the blocks and separation at each `n` (`farBlockData_grid`), `ε ≤ CΛ^{-4}`
(`far_eps_eventually`), the spacing (`far_grid_spacing_eventually`), the number of observations
`dim ≤ (2R_D+3)^d h^{-d}` (`card_le_of_grid_abs_le'`), and the budget (`cor_far_budget_a`) are all derived. -/
theorem cor_far_grid_a {d : ℕ} (hd : 0 < d) {q : ℕ} {N : Type*} {dim : ℕ → ℕ} (C : CovData dim q N)
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0))
    (mdes : ∀ n, Fin (dim n) → Fin d → ℤ) (hinj : ∀ n, Function.Injective (mdes n))
    {Do : Set (EuclideanSpace ℝ (Fin d))} (hDo : IsOpen Do) (hDne : Do.Nonempty)
    (hdesign : ∀ n z, h n • zE z ∈ Do → z ∈ Set.range (mdes n))
    {RD : ℝ} (hRD : 0 ≤ RD) (hDb : ∀ n i, ‖h n • zE (mdes n i)‖ ≤ RD)
    {q' : ℕ} (e : (Fin q → ℝ) × N → (Fin q' → ℝ)) (f : (Fin q' → ℝ) → (Fin d → ℝ) → ℝ)
    (hSig : ∀ n θ, C.Sig n θ.1 θ.2 = gridSig B (h n) (mdes n) (f (e θ)))
    (hFD : ∀ n θ, FoldDens (h n) (f (e θ)))
    {P U : Set (Fin q' → ℝ)} (hPU : P ⊆ U) {RP : ℝ} (hRP : 0 ≤ RP) (hPb : ∀ p ∈ P, ‖p‖ ≤ RP)
    (p₀ : Fin q' → ℝ) (hp₀ : p₀ ∈ U) (he₀ : e (0, C.η₀) = p₀)
    {c Cc Acl sm sp : ℝ} (hc : 0 < c) (hcC : c ≤ Cc) (hsm : (d : ℝ) < sm) (hA : 0 ≤ Acl)
    (sexp : (Fin q' → ℝ) → ℝ)
    (hclass : ∀ p ∈ U, sm ≤ sexp p ∧ sexp p + 1 ≤ sp ∧ InFarClass c Cc Acl (sexp p) (f p))
    (hfpos : ∀ p x, 0 < f p x) (hUc : Convex ℝ U)
    {F' : (Fin d → ℝ) → (Fin q' → ℝ) → (Fin q' → ℝ) →L[ℝ] ℝ}
    (hF : ∀ ω, ∀ x ∈ U, HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U x) {Msc : ℝ} (hMsc : 0 ≤ Msc)
    (hscore : ∀ ω, ∀ x ∈ U, ∀ a, |F' ω x (Pi.single a 1)| ≤
      Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)))
    (iβ : Fin q') {cb : ℝ} (hcb : 0 < cb)
    (hband : ∀ᶠ n in atTop, ∀ p ∈ P, 1 / Real.log (1 / h n) ≤ |p iβ - p₀ iβ| →
      cb * min ((p iβ - p₀ iβ) ^ 2) 1 ≤ h n ^ d * ∫ ω in (closedAnnulus (π / (4 * h n)) (π / (2 * h n)) :
        Set (EuclideanSpace ℝ (Fin d))), min (logRatioFold (h n) (f p) (f p₀) ω ^ 2) 1)
    {C0 : ℝ} (hC0 : 1 ≤ C0) {A : ℕ → Set ((Fin q → ℝ) × N)}
    (hAfar : ∀ n, ∀ θ ∈ A n, e θ ∈ P ∧ C0 / Real.log (1 / h n) ≤ |e θ iβ - p₀ iβ|) :
    ∃ κ : ℕ → ℝ, Tendsto κ atTop atTop ∧ (∃ c₁ > 0, ∀ᶠ n in atTop,
      c₁ * exp (1 * Real.log (1 / h n)) * Real.log (1 / h n) ^ (-(2 * d + 2 : ℝ)) ≤ κ n) ∧
      Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0) := by
  classical
  have hd1 : 1 ≤ d := hd
  set Λ : ℕ → ℝ := fun n => Real.log (1 / h n) with hΛdef
  have hΛ : Tendsto Λ atTop atTop := by
    refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)).congr (fun n => ?_)
    simp [Λ, one_div]
  obtain ⟨χ, hχt, hne, hχdes⟩ := exists_taper_grid (d := d) hDo hDne
  -- constants of the brackets
  set η₀ : ℝ := (sm - d) / 4 with hη₀
  have hε₀ : 0 < η₀ := by rw [hη₀]; linarith
  have hsmη : (d : ℝ) < sm - η₀ - 2 * η₀ := by rw [hη₀]; linarith
  set kq : ℝ := (q' : ℝ) * (Msc * (1 + Real.log (max 1 √(d : ℝ)))) / 2 with hkq
  have hkq0 : 0 ≤ kq := by
    have : 0 ≤ Real.log (max 1 √(d : ℝ)) := Real.log_nonneg (le_max_left _ _)
    positivity
  set Cp : ℝ := 2 * (2 + Real.log (1 + 2 * π) + foldBrDU (c * exp (-1)) Cc sm sp η₀ η₀ d) with hCp
  have hCp0 : 0 ≤ Cp := by
    have h1 : 0 ≤ Real.log (1 + 2 * π) := Real.log_nonneg (by linarith [pi_pos])
    have h2 : 0 ≤ foldBrDU (c * exp (-1)) Cc sm sp η₀ η₀ d := by
      unfold foldBrDU
      have : 0 ≤ ∑' z : Fin d → ℤ, ‖intVec z‖ ^ (-(sm - η₀ - 2 * η₀)) :=
        tsum_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
      have hC : 0 ≤ Cc := hc.le.trans hcC
      positivity
    positivity
  -- constants at one `h`
  obtain ⟨Cs, hCs, Cd, hCd, h0, hh0, C₀, c', C'1, Lg, r, hC₀, hc', hC'1, hLg, hr, HB⟩ :=
    farBlockData_grid B hd (sp := sp) hc hcC hsm hA hχt hne (M := (d : ℝ) + 2) (by linarith)
  obtain ⟨C₀2, cm2, Cm2, c'2, C'2, L2, r2, hC₀2, hcm2, hCm2, -, -, hL2, hr2, HS2⟩ := far_sep_grid_band (d := d) hd hA
  obtain ⟨Ce, hCe, hEps⟩ := far_eps_eventually (d := d) hCd hCs hCm2.le (Lχ := 1) one_pos
  set c₀ : ℝ := c' * (2 / π) ^ d * cb / 2 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; have := pi_pos; positivity
  set cmr : ℝ := cm2 * (1 / 8) ^ d / (2 * RD + 3) ^ d with hcmr
  have hcmr0 : 0 < cmr := by rw [hcmr]; positivity
  set C' : ℝ := 2 * Cp * kq with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set cs : ℝ := cA * c₀ * cmr / (C' + 1) with hcs
  have hcs0 : 0 < cs := by rw [hcs]; have := cA_pos; positivity
  set ρ : ℕ → ℝ := fun n => cs * Λ n ^ (-(2 * d + 3 : ℝ)) with hρ
  set δ₁ : ℕ → ℝ := fun n => Cp * (kq * ρ n) * Λ n with hδ₁
  set sN : ℕ → ℝ := fun n => 2 * π * ⌈Λ n ^ 2⌉₊ / 1 with hsN
  set Kc : ℕ → ℕ := fun n => (bandPts d (sN n) (π / (2 * h n)) (lexHalf d)).card with hKc
  set εn : ℕ → ℝ := fun n => Cd * h n + 2 * ((1 + Cd * h n) * (Cs * sN n ^ (-((d : ℝ) + 2)) +
    Cs * (Kc n : ℝ) * h n ^ ((d : ℝ) + 2))) with hεn
  set nn : ℕ → ℝ := fun n => (2 * RD + 3) ^ d / h n ^ d with hnn
  set CN : ℝ := (4 * RP / cs + 3) ^ q' with hCN
  have hCN1 : 1 ≤ CN := by
    have : 0 ≤ 4 * RP / cs := by positivity
    exact one_le_pow₀ (by linarith)
  -- eventual facts
  have ev_h : ∀ᶠ n in atTop, 0 < h n := hh.eventually self_mem_nhdsWithin
  have ev_h0 : ∀ᶠ n in atTop, h n ≤ min h0 (min 1 (π / 2)) :=
    hh.eventually (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by
        have := pi_pos; exact lt_min hh0 (lt_min one_pos (by positivity)))))
  have ev_Λ : ∀ᶠ n in atTop, 1 ≤ Λ n := hΛ.eventually (eventually_ge_atTop 1)
  have ev_sp1 := hh.eventually (far_grid_spacing_eventually (d := d) hC₀ hr hLg hC'1 hcb one_pos)
  have ev_sp2 := hh.eventually (far_grid_spacing_eventually (d := d) hC₀2 hr2 hL2 le_rfl hcb one_pos)
  have ev_eps := hh.eventually hEps
  have hρ0 : Tendsto (fun n => Λ n ^ (-(2 * d + 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp hΛ
  have hρ1 : Tendsto (fun n => Λ n ^ (-(2 * d + 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp hΛ
  have ev_a : ∀ᶠ n in atTop, kq * ρ n ≤ 1 ∧ 2 * (kq * ρ n) ≤ η₀ := by
    have ht : Tendsto (fun n => kq * ρ n) atTop (𝓝 0) := by
      simpa [hρ, mul_assoc] using (hρ1.const_mul cs).const_mul kq
    filter_upwards [ht.eventually (ge_mem_nhds one_pos), ht.eventually (ge_mem_nhds (half_pos hε₀))]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hδeq : ∀ n, 0 < Λ n → 2 * δ₁ n = C' * cs * Λ n ^ (-(2 * d + 2 : ℝ)) := fun n hn => by
    simp only [hδ₁, hρ]; rw [rate_delta_grid hn]
  have ev_δ : ∀ᶠ n in atTop, δ₁ n ≤ 1 := by
    have ht : Tendsto (fun n => C' * cs * Λ n ^ (-(2 * d + 2 : ℝ))) atTop (𝓝 0) := by
      simpa using hρ0.const_mul (C' * cs)
    filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2)), ev_Λ] with n hn hΛn
    have := hδeq n (by linarith); linarith
  -- card bounds of the band
  have ev_card : ∀ᶠ n in atTop, cm2 * (π / (2 * h n)) ^ d / sN n ^ d ≤ 2 * (Kc n : ℝ) ∧
      2 * (Kc n : ℝ) ≤ Cm2 * (π / (2 * h n)) ^ d / sN n ^ d := by
    filter_upwards [ev_h, ev_h0, ev_sp2, ev_Λ] with n hn hn0 hsp hΛn
    have hs0 : 0 < sN n := by
      have : (1 : ℝ) ≤ ⌈Λ n ^ 2⌉₊ := by
        exact (one_le_pow₀ hΛn).trans (Nat.le_ceil _)
      simp only [hsN]; positivity
    obtain ⟨h1, h2, -⟩ := HS2 (lexHalf d) (e0 hd) (halfSpaceLike_lex hd) (h n) (sN n) hn
      ((hn0.trans (min_le_right _ _)).trans (min_le_right _ _)) hs0 hsp.1 hsp.2.1 hsp.2.2.1
    simp only [hKc]; rw [bandPts_card hs0.ne']
    exact ⟨h1, h2⟩
  have ev_epsn : ∀ᶠ n in atTop, εn n ≤ Ce / Λ n ^ 4 ∧ εn n ≤ 1 / 20 := by
    filter_upwards [ev_eps, ev_card] with n hn hcard
    have hK : (Kc n : ℝ) ≤ Cm2 * (π / (2 * h n)) ^ d / sN n ^ d := by
      have : (0 : ℝ) ≤ Kc n := Nat.cast_nonneg _
      linarith [hcard.2]
    exact hn (Kc n) (Nat.cast_nonneg _) hK
  -- the budget along the sequence (`cor_far_budget_a`)
  have hevA : ∀ᶠ k in atTop, 1 * exp (Λ k) ≤ nn k ∧ cmr * nn k * Λ k ^ (-(2 * d : ℝ)) ≤ 2 * (Kc k : ℝ) ∧
      2 * δ₁ k = C' * cs * Λ k ^ (-(2 * d + 2 : ℝ)) ∧ 2 * δ₁ k = C' * cs * Λ k ^ (-(2 * d + 2 : ℝ)) ∧
      εn k ^ 2 ≤ Ce ^ 2 * Λ k ^ (-(8 : ℝ)) := by
    filter_upwards [ev_h, ev_h0, ev_Λ, ev_card, ev_epsn] with n hn hn0 hΛn hcard heps
    have hn1 : h n ≤ 1 := (hn0.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hΛ0 : 0 < Λ n := by linarith
    refine ⟨?_, ?_, hδeq n hΛ0, hδeq n hΛ0, ?_⟩
    · simp only [hΛdef, hnn]
      rw [exp_log (by positivity), one_mul]
      have h1 : h n ^ d ≤ h n := pow_le_of_le_one hn.le hn1 (by omega)
      have h2 : (1 : ℝ) ≤ (2 * RD + 3) ^ d := one_le_pow₀ (by linarith)
      calc 1 / h n ≤ 1 / h n ^ d := one_div_le_one_div_of_le (by positivity) h1
        _ ≤ (2 * RD + 3) ^ d / h n ^ d := div_le_div_of_nonneg_right h2 (by positivity)
    · exact rate_m_grid hn hΛn one_pos hcm2 hRD (by simpa [hsN] using hcard.1)
    · exact rate_eps_grid hΛ0 (by simp only [hεn]; have := hCd; have := hCs; have := hn.le; positivity)
        heps.1
  have ev_bud := cor_far_budget_a_ev (L := Λ) (n := nn) (m := fun n => 2 * (Kc n : ℝ))
    (δ := fun n => 2 * δ₁ n) (δ' := fun n => 2 * δ₁ n) (εb := εn)
    (N := fun n => CN * Λ n ^ ((2 * d + 3) * q' : ℝ)) hΛ hd1 (cn := 1) (cm := cmr) (C' := C') (cs := cs)
    (Cε := Ce ^ 2) (CN := CN) (cA := cA) (CA := CA) (c₀ := c₀) one_pos hcmr0 (by positivity) (by positivity)
    hCN1 cA_pos (by norm_num [CA]) hc₀0 hevA
    (fun _ => rfl) (by
      rw [hcs, mul_div_assoc']
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ cA * c₀ * cmr := by have := cA_pos; positivity
      have e : C' * (cA * c₀ * cmr) + cA * c₀ * cmr = cA * c₀ * cmr * (C' + 1) := by ring
      linarith)
  obtain ⟨hbud, hκ, hlog⟩ := ev_bud
  set Nn : ℕ → ℝ := fun n => max 1 (CN * Λ n ^ ((2 * d + 3) * q' : ℝ)) with hNn
  set κ : ℕ → ℝ := fun n => cA * c₀ * (2 * (Kc n : ℝ)) / Λ n ^ 2 with hκdef
  refine ⟨κ, hκ, ⟨cA * c₀ * cmr, by have := cA_pos; positivity, ?_⟩, ?_⟩
  · filter_upwards [hevA, ev_Λ] with n hn hΛn
    have hΛ0 : 0 < Λ n := by linarith
    have e : Λ n ^ (-(2 * d + 2 : ℝ)) = Λ n ^ (-(2 * d : ℝ)) / Λ n ^ 2 := by
      rw [show -(2 * d + 2 : ℝ) = -(2 * d : ℝ) - (2 : ℕ) by push_cast; ring, rpow_sub hΛ0, rpow_natCast]
    have hp : 0 ≤ Λ n ^ (-(2 * d : ℝ)) := rpow_nonneg hΛ0.le _
    have h1 : cmr * exp (Λ n) * Λ n ^ (-(2 * d : ℝ)) ≤ 2 * (Kc n : ℝ) := by
      refine le_trans ?_ hn.2.1
      have := mul_le_mul_of_nonneg_left hn.1 hcmr0.le
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_right this hp
    rw [one_mul, e]
    show _ ≤ cA * c₀ * (2 * (Kc n : ℝ)) / Λ n ^ 2
    have hc : 0 ≤ cA * c₀ := by have := cA_pos; positivity
    have := mul_le_mul_of_nonneg_left h1 hc
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hi : 0 ≤ (Λ n ^ 2)⁻¹ := by positivity
    calc cA * c₀ * cmr * exp (Λ n) * (Λ n ^ (-(2 * d : ℝ)) * (Λ n ^ 2)⁻¹)
        = cA * c₀ * (cmr * exp (Λ n) * Λ n ^ (-(2 * d : ℝ))) * (Λ n ^ 2)⁻¹ := by ring
      _ ≤ cA * c₀ * (2 * (Kc n : ℝ)) * (Λ n ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this hi
  have hlog' : Tendsto (fun n => Real.log (Nn n) / κ n) atTop (𝓝 0) := by
    refine hlog.congr' ?_
    filter_upwards [ev_Λ] with n hΛn
    have : 1 ≤ CN * Λ n ^ ((2 * d + 3) * q' : ℝ) :=
      one_le_mul_of_one_le_of_one_le hCN1 (one_le_rpow hΛn (by positivity))
    show _ = Real.log (max 1 _) / _
    rw [max_eq_right this]
  have hlim := far_tendsto_zero Nn κ (fun n => le_max_left _ _) hκ hlog'
  have hlim' : Tendsto (fun n => ENNReal.ofReal (Nn n * exp (-κ n / 4))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ev_h, ev_h0, ev_Λ, ev_card, ev_epsn, ev_a, ev_δ, ev_sp1, hband, hbud] with n hn hn0 hΛn hcard heps
    ha hδ1 hsp hbandn hbudn
  have hn1 : h n ≤ 1 := (hn0.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hnh0 : h n ≤ h0 := hn0.trans (min_le_left _ _)
  have hΛ0 : 0 < Λ n := by linarith
  have hρpos : 0 < ρ n := by simp only [hρ]; positivity
  have hs0 : 0 < sN n := by
    have : (1 : ℝ) ≤ ⌈Λ n ^ 2⌉₊ := by
      exact (one_le_pow₀ hΛn).trans (Nat.le_ceil _)
    simp only [hsN]; positivity
  set Pfar : Set (Fin q' → ℝ) := {p | p ∈ P ∧ C0 / Λ n ≤ |p iβ - p₀ iβ|} with hPfar
  obtain ⟨sc, ctr, hctr, hcov, hcardc⟩ := exists_cube_cover (S := Pfar) hRP (fun x hx => hPb x hx.1) hρpos
  have hδ0 : 0 ≤ δ₁ n := by simp only [hδ₁, hρ]; positivity
  have hcardN : (sc.card : ℝ) ≤ Nn n :=
    le_max_of_le_right (hcardc.trans (by simpa [hρ] using rate_N_grid (d := d) (q := q') hΛn hRP hcs0))
  rcases sc.eq_empty_or_nonempty with hsc | hsc
  · rw [farDensProb_eq_zero_of_empty C n (Set.eq_empty_of_forall_notMem fun θ hθ => ?_)]
    · exact zero_le
    obtain ⟨k, hk, -⟩ := hcov (e θ) (hAfar n θ hθ)
    simp [hsc] at hk
  haveI : Nonempty sc := hsc.to_subtype
  have hctrU : ∀ Q : sc, ctr Q.1 ∈ U := fun Q => hPU (hctr Q.1 Q.2).1
  obtain ⟨Bd, hBs, hBK, hBδ, hBδ', hBε, hBε', hBL⟩ := HB (h n) hn hnh0 hn1 (sN n) hs0 hsp.1 hsp.2.1 hsp.2.2.1
    (lexHalf d) (e0 hd) (halfSpaceLike_lex hd) (εn n) rfl heps.2 hBdot (hinj n)
    (hχdes (h n) (mdes n) (hdesign n)) (f p₀) (sexp p₀) (hclass p₀ hp₀).1 (by linarith [(hclass p₀ hp₀).2.1])
    (hclass p₀ hp₀).2.2 (Θ := (Fin q → ℝ) × N) (ι := sc) (A n)
    (fun Q => {θ | e θ ∈ U ∧ ‖e θ - ctr Q.1‖ < ρ n / 2})
    (fun θ hθ => by
      obtain ⟨k, hk, hlt⟩ := hcov (e θ) (hAfar n θ hθ)
      exact ⟨⟨k, hk⟩, hPU (hAfar n θ hθ).1, hlt⟩)
    (fun θ => f (e θ)) (hFD n) (fun Q => f (ctr Q.1)) (fun Q => sexp (ctr Q.1))
    (fun Q => ⟨(hclass _ (hctrU Q)).1, by linarith [(hclass _ (hctrU Q)).2.1], (hclass _ (hctrU Q)).2.2⟩)
    (δ₁ n) hδ0 hδ1
    (fun Q θ hθ ω => by
      obtain ⟨hs1, hs2, -, hlo, hhi, -⟩ := hclass _ (hctrU Q)
      exact fold_bracket_cube f hfpos hUc hF hMsc hscore hθ.1 (hctrU Q) hθ.2.le hc hlo hhi hρpos.le ha.1 ha.2
        hε₀ hsmη hs1 hs2 hn hΛn ω)
    cb (Λ n) (fun Q => by
      have hQ := hctr Q.1 Q.2
      have hx : 1 / Λ n ≤ |ctr Q.1 iβ - p₀ iβ| :=
        (div_le_div_of_nonneg_right hC0 hΛ0.le).trans hQ.2
      refine le_trans ?_ (hbandn _ hQ.1 hx)
      refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hcb.le
      · have : (1 / Λ n) ^ 2 ≤ |ctr Q.1 iβ - p₀ iβ| ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
        rwa [sq_abs, div_pow, one_pow] at this
      · rw [div_le_one (by positivity)]; exact one_le_pow₀ hΛn)
    hsp.2.2.2
  have hS0 : gridSig B (h n) (mdes n) (f p₀) = C.Sig n 0 C.η₀ := by rw [hSig n (0, C.η₀), he₀]
  have hSg : (fun θ => gridSig B (h n) (mdes n) (f (e θ))) = fun θ : (Fin q → ℝ) × N => C.Sig n θ.1 θ.2 := by
    funext θ; rw [hSig]
  have hkap : Bd.kap = κ n := by simp only [FarBlockData.kap, hBK, hBL, hκdef, hKc, hc₀]
  have hdim : (dim n : ℝ) ≤ nn n := card_le_of_grid_abs_le' hn hn1 hRD (mdes n) (hinj n) (fun i j =>
    le_trans (by simp [zE, zvec]) ((PiLp.norm_apply_le _ j).trans (hDb n i)))
  have hbudB : Bd.budget := by
    unfold FarBlockData.budget
    rw [hkap, hBδ, hBδ', hBε, hBε', add_zero]
    have hKB : (Bd.K.card : ℝ) = Kc n := by rw [hBK]
    rw [hKB]
    have h1 : (dim n : ℝ) * (2 * δ₁ n) / 4 ≤ nn n * (2 * δ₁ n) / 4 := by gcongr
    have h2 : cA * (2 * (Kc n : ℝ)) * δ₁ n ≤ cA * (2 * (Kc n : ℝ)) * (2 * δ₁ n) := by
      have := cA_pos
      gcongr; linarith
    have e : κ n / 2 = cA * c₀ * (2 * (Kc n : ℝ)) / Λ n ^ 2 / 2 := rfl
    rw [e]; linarith
  have hb := farDensProb_le_of_blockData C n Bd hS0 hSg hbudB
  rw [hkap] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hBs, Finset.card_univ, Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right hcardN (exp_pos _).le

end MLEJets.FarGridA
