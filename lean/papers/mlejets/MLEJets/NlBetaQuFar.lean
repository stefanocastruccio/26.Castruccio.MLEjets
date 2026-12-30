import MLEJets.QuFarFR1
import MLEJets.QuFarFR3
import MLEJets.QuFarCrude
import MLEJets.Bridge.FarFR1Rows
import MLEJets.NlBetaQuNear

/-!
# `prop:qumle`, far region: the block data of `cor:far`(b) for the noiseless model on quasi-uniform designs

Paper: `supp/part1.tex` l.668-670 (`prop:qumle`, *Far region*: "Assumption `ass:nlbeta`(i) gives the bounds of
Section `sec:far-brackets` on `Θ'×H'` (log-score bounds by Assumption F(i) and `|∂_ηlog f| ≤ C`), and (iii) is
`eq:far-bandK`"), `supp/tool_far.tex`, `cor:far`(b) and its proof.

The model is `p1CovC` (the noiseless data in centred coordinates, `Σₙ(u,η) = Σ[f_{ϑ(n,u),η}]`). The parameter
`(u, η)` is read in raw coordinates `φₙ(u,η) = (ϑ(n,u), η) ∈ ℝ^{q+r}` (`rawφ`), with the raw family
`f_p = exp ℓ_{p_ϑ,p_η}` (`rawF`).

* `QuFarF`: the paper's hypotheses for the far region: `ass:nlbeta`(i) on `Θ_c × H` (two-sided power bounds with the
  smoothness coordinate, `β ∈ [β₋,β₊]`, `2β₋ > d`; the `ω`-gradient bound `|∇_ωlog f| ≤ G(1+|ω|)^{-1}` off the
  origin; the nuisance bound `|ℓ_{ϑ,η} − ℓ_{ϑ,η'}| ≤ M_η|η − η'|`, from `|∂_ηlog f| ≤ C`) and `ass:nlbeta`(iii)
  (`eq:far-bandK`, for every level `a`, i.e. the infimum over `a`) on `Θₙ × H₁`. The log-score bounds in `ϑ` are those
  of `QuNearF` (Assumption F(i): `|∂_βℓ + 2log(1+|ω|)| ≤ C_F`, `|∂_jℓ| ≤ C_F`, `∂_τℓ = 1`).
* `QuFR2`: the (FR2) input, `lem:nlsparse`(b) (superseded by its smoothed-bracket version `QuFR2S`, which is
  **proved** for the model in `MLEJets/NlBetaQuFR2.lean`, `quFR2S_of_paper`): a statistic on the band lattice `𝒦 = sℤ^d ∩ B ∩ H`
  (`s = 2π⌈𝓛²⌉/L_χ`, `B = {K/2 ≤ |ω| ≤ K}`, `K = n^{1/d}𝓛^{-κ₁}`, `𝓛 = (1/d)log n`) whose normalized covariances
  at `f₀` and at every upper bracket `f_{ϑ,η}e^{aX}` (`ϑ ∈ Θ_c`, `η ∈ H`, `0 ≤ a ≤ a₀`) are within `εₙ` of the
  identity on every subset of `𝒦`.
* `bracket_bound`: the bracket bound `|log f_p − log f_c| ≤ C₄ρX` on cubes of side `ρ` (`sec:far-brackets`).
* **`quFar_blockData_at`**: at one `n`, a `FarBlockData` on the far set `Afₙ` from (FR1) (`farFR1_sep`), (FR2)
  (`QuFR2` through `farBlockData_of_rows`) and (FR3) (`far_sep_grad` with `eq:far-bandK`), given the numerical
  side conditions at that `n`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Matrix MLEJets.QuFar MLEJets.FarBlocks
open MLEJets.Bridge GaussianLean.Skeleton
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Raw coordinates -/

/-- The jet part of a raw parameter `p ∈ ℝ^{q+r}`. -/
def rawθ {q r : ℕ} (p : Fin (q + r) → ℝ) : Fin q → ℝ := fun i => p (Fin.castAdd r i)

/-- The nuisance part of a raw parameter `p ∈ ℝ^{q+r}`. -/
def rawη {q r : ℕ} (p : Fin (q + r) → ℝ) : P2Vec r := WithLp.toLp 2 (fun j => p (Fin.natAdd q j))

lemma norm_rawθ_sub_le {q r : ℕ} (p p' : Fin (q + r) → ℝ) : ‖rawθ p - rawθ p'‖ ≤ ‖p - p'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa [rawθ] using norm_le_pi_norm (p - p') (Fin.castAdd r i)

lemma norm_rawη_sub_le {q r : ℕ} (p p' : Fin (q + r) → ℝ) : ‖rawη p - rawη p'‖ ≤ r * ‖p - p'‖ := by
  have h : ∀ j, ‖(rawη p - rawη p') j‖ ≤ ‖p - p'‖ := fun j => by
    simpa [rawη] using norm_le_pi_norm (p - p') (Fin.natAdd q j)
  have hsum : ∀ v : P2Vec r, ‖v‖ ≤ ∑ j, ‖v j‖ := fun v => by
    have hsq : ‖v‖ ^ 2 ≤ (∑ j, ‖v j‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
      two_ne_zero).1 hsq
  calc ‖rawη p - rawη p'‖ ≤ ∑ j, ‖(rawη p - rawη p') j‖ := hsum _
    _ ≤ ∑ _j : Fin r, ‖p - p'‖ := Finset.sum_le_sum fun j _ => h j
    _ = r * ‖p - p'‖ := by simp

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The raw family `f_p = exp ℓ_{p_ϑ,p_η}`. -/
def rawF (p : Fin (q + r) → ℝ) (ω : E) : ℝ := Real.exp (P.ℓ (rawθ p) (rawη p) ω)

/-- The raw coordinates of `(u, η)`: `(ϑ(n,u), η)`. -/
def rawφ (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (θ : (Fin q → ℝ) × P2Vec r) : Fin (q + r) → ℝ :=
  Fin.append (P.cptN L Δ n θ.1) (fun j => θ.2 j)

lemma rawθ_φ (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (θ : (Fin q → ℝ) × P2Vec r) :
    rawθ (P.rawφ L Δ n θ) = P.cptN L Δ n θ.1 := by
  funext i; simp [rawθ, rawφ, Fin.append_left]

lemma rawη_φ (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (θ : (Fin q → ℝ) × P2Vec r) :
    rawη (P.rawφ L Δ n θ) = θ.2 := by
  simp only [rawη, rawφ, Fin.append_right]

lemma rawF_φ (L : ℕ → ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) (n : ℕ)
    (θ : (Fin q → ℝ) × P2Vec r) : P.rawF (P.rawφ L Δ n θ) = (P.p1CovC L K x Δ).F n θ.1 θ.2 := by
  funext ω; simp only [rawF, rawθ_φ, rawη_φ, p1CovC]

lemma rawF_integrable (p : Fin (q + r) → ℝ) : Integrable (P.rawF p) := P.integrable_exp _ _

/-- The raw far set: `ϑ ∈ Θₙ`, `|β − β₀| ≥ b`, `η ∈ H₁`. -/
def farRaw (Θn : Set (Fin q → ℝ)) (H₁ : Set (P2Vec r)) (b : ℝ) : Set (Fin (q + r) → ℝ) :=
  {p | rawθ p ∈ Θn ∧ b ≤ |rawθ p P.iβ - P.β0| ∧ rawη p ∈ H₁}

/-- **The far set** `Afₙ = {(u,η) : ϑ(n,u) ∈ Θₙ, |Δₙ_βu_β| > bₙ, η ∈ H₁}`. -/
def farSet (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Θn : Set (Fin q → ℝ)) (H₁ : Set (P2Vec r)) (b : ℕ → ℝ) (n : ℕ) :
    Set ((Fin q → ℝ) × P2Vec r) :=
  {θ | P.cptN L Δ n θ.1 ∈ Θn ∧ b n < |Δ n P.iβ * θ.1 P.iβ| ∧ θ.2 ∈ H₁}

lemma rawφ_mem_farRaw (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) {Θn : Set (Fin q → ℝ)} {H₁ : Set (P2Vec r)}
    (b : ℕ → ℝ) (n : ℕ) {θ : (Fin q → ℝ) × P2Vec r} (hθ : θ ∈ P.farSet L Δ Θn H₁ b n) :
    P.rawφ L Δ n θ ∈ P.farRaw Θn H₁ (b n) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨by rw [rawθ_φ]; exact h1, ?_, by rw [rawη_φ]; exact h3⟩
  rw [rawθ_φ, P.cptN_beta, P.β0_eq, add_sub_cancel_left]; exact h2.le

/-- The far set contains `(Uₙ \ 𝒰ₙ) × H₁` for `Uₙ = {u : ϑ(n,u) ∈ Θₙ}`. -/
lemma diff_calU_subset_farSet (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Θn : Set (Fin q → ℝ)) (H₁ : Set (P2Vec r))
    (b : ℕ → ℝ) (n : ℕ) :
    ({u | P.cptN L Δ n u ∈ Θn} \ P.calU L Δ Θn b n) ×ˢ H₁ ⊆ P.farSet L Δ Θn H₁ b n := by
  rintro ⟨u, η⟩ ⟨⟨hu, hnot⟩, hη⟩
  refine ⟨hu, ?_, hη⟩
  by_contra h
  exact hnot ⟨hu, not_lt.1 h⟩

lemma calU_subset_U (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Θn : Set (Fin q → ℝ)) (b : ℕ → ℝ) (n : ℕ) :
    P.calU L Δ Θn b n ⊆ {u | P.cptN L Δ n u ∈ Θn} := fun _ hu => hu.1

/-! ### The hypotheses of the far region -/

/-- **`ass:nlbeta`(i) (the bounds of `sec:far-brackets`) on `Θ_c × H` and `ass:nlbeta`(iii) (`eq:far-bandK`) on
`Θₙ × H₁`**, see the module docstring. -/
structure QuFarF (Θc Θn : Set (Fin q → ℝ)) (H H₁ : Set (P2Vec r)) (βm βp cP CP Mη G cb K₀ : ℝ)
    (Lω : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)) : Prop where
  sub : Θn ⊆ Θc
  sub1 : H₁ ⊆ H
  βlo : (d : ℝ) < 2 * βm
  βrange : ∀ θ ∈ Θc, βm ≤ θ P.iβ ∧ θ P.iβ ≤ βp
  cP_pos : 0 < cP
  lo : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ η ω)
  hi : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, Real.exp (P.ℓ θ η ω) ≤ CP * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))
  nuis : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ η' ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ Mη * ‖η - η'‖
  grad : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, ω ≠ 0 →
    HasFDerivAt (P.ℓ θ η) (Lω θ η ω) ω ∧ ‖Lω θ η ω‖ ≤ G * (1 + ‖ω‖)⁻¹
  cb_pos : 0 < cb
  band : ∀ θ ∈ Θn, ∀ η ∈ H₁, ∀ K : ℝ, K₀ ≤ K → 1 / Real.log K ≤ |θ P.iβ - P.β0| → ∀ a : ℝ,
    cb * min ((θ P.iβ - P.β0) ^ 2) 1 ≤
      (∫ ω in closedAnnulus (K / 2) K, min ((P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω - a) ^ 2) 1) / K ^ d

/-- The far scale `𝓛 = (1/d)log n`. -/
def Lf (d : ℕ) (Kd : ℕ → ℕ) (n : ℕ) : ℝ := Real.log (Kd n) / d

/-- The lattice step `s = 2π⌈𝓛²⌉/L_χ`. -/
def sF (Lχ Λ : ℝ) : ℝ := 2 * Real.pi * ⌈Λ ^ 2⌉₊ / Lχ

/-- The band scale `K = e^𝓛𝓛^{-κ₁}` (`= n^{1/d}𝓛^{-κ₁}`). -/
def KF (κ₁ Λ : ℝ) : ℝ := (Λ ^ κ₁)⁻¹ * Real.exp Λ

/-- The normalized covariance of the rows `w` on `S` at nominal values `D`. -/
def nrmCov {n : ℕ} {κ' : Type*} [DecidableEq κ'] (w : κ' → Fin n → ℂ) (S : Finset κ') (D : κ' → ℝ)
    (Sg : Matrix (Fin n) (Fin n) ℝ) : Matrix (S ⊕ S) (S ⊕ S) ℝ :=
  nrmDiag (nomOn D S) * (rowsOn w S * Sg * (rowsOn w S)ᵀ) * nrmDiag (nomOn D S)

/-- **`lem:nlsparse`(b), the remaining named input** (see the module docstring): for large `n` there are rows `w` and
`c_N > 0` such that on every subset `S` of the band lattice `𝒦ₙ`, the normalized covariances at `f₀` and at every
`f_{ϑ,η}e^{aX}` (`ϑ ∈ Θ_c`, `η ∈ H`, `0 ≤ a ≤ a₀`), with nominal values `c_Ng(k)`, are within `εₙ` of `I`. -/
def QuFR2 (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Θc : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (a₀ κ₁ Lχ : ℝ)
    (Hs : Set E) (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (w : (Fin d → ℤ) → Fin (Kd n) → ℂ) (cN : ℝ), 0 < cN ∧
    ∀ S ⊆ bandIdx d (sF Lχ (Lf d Kd n)) (KF κ₁ (Lf d Kd n)) Hs,
      ‖nrmCov w S (fun k => cN * P.f0 (lcPt d (sF Lχ (Lf d Kd n)) k)) (specCov volume (x n) P.f0) - 1‖ ≤ ε n ∧
      ∀ θ ∈ Θc, ∀ η ∈ H, ∀ a : ℝ, 0 ≤ a → a ≤ a₀ →
        ‖nrmCov w S (fun k => cN * (Real.exp (P.ℓ θ η (lcPt d (sF Lχ (Lf d Kd n)) k)) *
            Real.exp (a * brW (lcPt d (sF Lχ (Lf d Kd n)) k))))
          (specCov volume (x n) (fun ω => Real.exp (P.ℓ θ η ω) * Real.exp (a * brW ω))) - 1‖ ≤ ε n

/-! ### The bracket bound -/

/-- **The bracket bound of `sec:far-brackets`**: on a cube of side `ρ` (sup norm) inside `Θ_c × H`,
`|log f_p − log f_c| ≤ (q(C_F+2)/2 + M_ηr/2)ρX(ω)`, from the log-score bounds of F(i) (`QuNearF`) and the nuisance
bound. -/
theorem bracket_bound {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → E → ℝ} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H w RΘ CF BH) {Mη : ℝ} (hMη : 0 ≤ Mη)
    (hnuis : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ η' ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ Mη * ‖η - η'‖)
    {p c : Fin (q + r) → ℝ} (hp : rawθ p ∈ Θc) (hpη : rawη p ∈ H) (hc : rawθ c ∈ Θc) (hcη : rawη c ∈ H)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hpc : ‖p - c‖ ≤ ρ / 2) (ω : E) :
    |Real.log (P.rawF p ω) - Real.log (P.rawF c ω)| ≤ ((q * (CF + 2) / 2 + Mη * r / 2) * ρ) * brW ω := by
  have hCF := hN.CF_nonneg
  have hX1 : 1 ≤ brW ω := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); unfold brW; linarith
  have hl : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  simp only [rawF, Real.log_exp]
  -- the jet part
  have hscore : ∀ y ∈ Θc, ∀ a, |P.Dℓ y (rawη p) ω (Pi.single a 1)| ≤ (CF + 2) * brW ω := by
    intro y hy a
    by_cases hτ : a = P.iτ
    · subst hτ; rw [P.score_τ]; simp only [abs_one, brW]; nlinarith
    by_cases hβ : a = P.iβ
    · subst hβ
      have h := hN.Fβ y hy _ hpη ω
      have : |P.Dℓ y (rawη p) ω (Pi.single P.iβ 1)| ≤ CF + 2 * Real.log (1 + ‖ω‖) := by
        have := abs_sub_abs_le_abs_sub (P.Dℓ y (rawη p) ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
          (2 * Real.log (1 + ‖ω‖))
        rw [add_sub_cancel_right, abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log (1 + ‖ω‖))] at this
        have h2 := abs_add_le (P.Dℓ y (rawη p) ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
          (-(2 * Real.log (1 + ‖ω‖)))
        rw [add_neg_cancel_right, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * Real.log (1 + ‖ω‖))] at h2
        linarith
      unfold brW; nlinarith
    · have h := hN.Fj y hy _ hpη a hτ hβ ω
      have hw := hN.w1 a ω
      have : CF * w a ω ≤ CF := by nlinarith [hN.w0 a ω]
      unfold brW; nlinarith
  have h1 := abs_sub_le_of_partial_bound hN.conv (F := fun t => P.ℓ t (rawη p) ω)
    (fun y _ => (P.d1 y (rawη p) ω).hasFDerivWithinAt) (by nlinarith) hscore hp hc
    ((norm_rawθ_sub_le p c).trans hpc)
  -- the nuisance part
  have h2 := hnuis _ hc _ hpη _ hcη ω
  have hη : ‖rawη p - rawη c‖ ≤ r * (ρ / 2) :=
    (norm_rawη_sub_le p c).trans (mul_le_mul_of_nonneg_left hpc (Nat.cast_nonneg _))
  have h3 : Mη * ‖rawη p - rawη c‖ ≤ Mη * r / 2 * ρ * brW ω := by
    calc Mη * ‖rawη p - rawη c‖ ≤ Mη * (r * (ρ / 2)) := mul_le_mul_of_nonneg_left hη hMη
      _ = Mη * r / 2 * ρ * 1 := by ring
      _ ≤ Mη * r / 2 * ρ * brW ω := by gcongr
  calc |P.ℓ (rawθ p) (rawη p) ω - P.ℓ (rawθ c) (rawη c) ω|
      ≤ |P.ℓ (rawθ p) (rawη p) ω - P.ℓ (rawθ c) (rawη p) ω| +
          |P.ℓ (rawθ c) (rawη p) ω - P.ℓ (rawθ c) (rawη c) ω| := abs_sub_le _ _ _
    _ ≤ q * ((CF + 2) * brW ω) / 2 * ρ + Mη * r / 2 * ρ * brW ω := add_le_add h1 (h2.trans h3)
    _ = ((q * (CF + 2) / 2 + Mη * r / 2) * ρ) * brW ω := by ring

end NlBetaFamily

end MLEJets.NlBeta
