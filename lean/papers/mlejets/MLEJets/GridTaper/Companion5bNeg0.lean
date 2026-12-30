import MLEJets.GridTaper.Companion5bHSGram7
import MLEJets.GridTaper.Companion5bLamSlow
import AsymptoticStats.Rates.StochasticOrderHelpers
/-!
# Companion Theorem 5(b), conclusion (3): negligibility with the deterministic centring `c₀ = 2μ_0 log N`

(supplement `app:unknownbeta`, Proposition `onestep`, "Centered coordinates" and step (d).)

The paper's conclusion (3) re-centres with the one-step output `μ̂_0` (`results.tex`, Theorem `unknownbeta`:
`μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂ - β) log N`; `thetaHatC`), while its proof centres the regressors with the pilot `μ̃_0`
(`appendix.tex`, `Q = I + 2μ̃_0 log N e_β e_0ᵀ`) and corrects by `2(μ̂_0 - μ̃_0)(β̂ - β) log N`. Here the regressors
are centred with the deterministic `c₀ = 2μ_0 log N`, so no input on any estimated centring is needed:

* `gnStep_Qc_score_form`: `δ^{1/2}Q_{-c}ᵀ(θ̂ - θ) = (δ^{-1/2}𝓗^c δ^{-1/2})⁻¹ δ^{-1/2}∑_k (Q_c∇m_k){…}` for every `c`;
* `recentre_eq`: `δ^{1/2}Q_{-ĉ}ᵀ(θ̂-θ) = v + e_0·(-2 log N)(v_0v_β/√δ_β + c₀√δ_0 v_β²/δ_β)`, `v = δ^{1/2}Q_{-c₀}ᵀ(θ̂-θ)`,
  using only `ĉ - c₀ = 2 log N (μ̂_0 - μ_0)` (exact);
* `logNh_sq_div_sqrt_diag`: `log² N / (D^e_{ββ})^{1/2} → 0`;
* **`negligible_of_score0`**: `Ĥ^{c₀}_N →P G_{e,c}` (`HcT0`) and `ŝ^{c₀}_N - s^e_N = o_P(1)` (`scT0`) give the
  negligibility of `thetaNorm` (centring `μ̂_0`, as in `Thm5b'`);
* **`thm5b'_of_HB_HS0`**: `Thm5b'` from HB and HS0 (HS with `HcT0`, `scT0`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- The normalized centred random score with the deterministic centring `c₀ = 2μ_0 log N`. -/
def scT0 (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ ∑ m ∈ D.K N,
    (Zk D bβ N βt y m - gT D bβ N βt y m ⬝ᵥ snoc μ (β - βt)) • (Qc (cTrue D μ N) *ᵥ gT D bβ N βt y m)

/-- **The one-step error in score form, any centring `c`** (exact). -/
theorem gnStep_Qc_score_form (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ)
    (hH : IsUnit (gramOn (D.K N) (gradm D bβ N (muTilde D bβ N βt y) βt)).det)
    (δ : Fin (J + 2) → ℝ) (hδ : ∀ j, 0 < δ j) (c : ℝ) :
    let g := gradm D bβ N (muTilde D bβ N βt y) βt
    diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-c))ᵀ *ᵥ (gnStep D bβ N βt y - snoc μ β)) =
      (diagonal (fun j => (Real.sqrt (δ j))⁻¹) * gramOn (D.K N) (fun m => Qc c *ᵥ g m) *
          diagonal (fun j => (Real.sqrt (δ j))⁻¹))⁻¹ *ᵥ
        (diagonal (fun j => (Real.sqrt (δ j))⁻¹) *ᵥ
          ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • (Qc c *ᵥ g m)) := by
  intro g
  set s := ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • g m
  have h1 : gnStep D bβ N βt y - snoc μ β = (gramOn (D.K N) g)⁻¹ *ᵥ s := by
    have e := gnStep_score_form D bβ N βt y hH (fun _ => 1) (fun _ => one_pos) μ β
    simp only [Real.sqrt_one, inv_one] at e
    rw [diagonal_one, one_mulVec, Matrix.one_mul, Matrix.mul_one, one_mulVec] at e
    exact e
  have hQ := Qc_det (J := J) c
  have hHc : IsUnit (gramOn (D.K N) (fun m => Qc c *ᵥ g m)).det := by
    rw [gramOn_mulVec_left, det_mul, det_mul, det_transpose]
    exact (hQ.mul hH).mul hQ
  have hs : ∑ m ∈ D.K N, (Zk D bβ N βt y m - g m ⬝ᵥ snoc μ (β - βt)) • (Qc c *ᵥ g m) = Qc c *ᵥ s := by
    rw [mulVec_sum]; simp only [mulVec_smul]
  have h2 : (Qc (-c))ᵀ *ᵥ (gnStep D bβ N βt y - snoc μ β) =
      (gramOn (D.K N) (fun m => Qc c *ᵥ g m))⁻¹ *ᵥ (Qc c *ᵥ s) := by
    rw [h1, ← transpose_mulVec_inv_conj (Qc c) _ hQ s, ← gramOn_mulVec_left, mulVec_mulVec,
      ← transpose_mul, Qc_mul_Qc_neg, transpose_one, one_mulVec]
  rw [h2, hs]
  have := ls_normalized_error _ hHc δ hδ (Qc c *ᵥ s) 0
  simpa using this

end Defs

/-- **Changing the centring** (exact): with `v = δ^{1/2}Q_{-c₀}ᵀe` and `c - c₀ = 2L e_0`,
`δ^{1/2}Q_{-c}ᵀe = v + e_0·(-2L)(v_0v_β/√δ_β + c₀√δ_0 v_β²/δ_β)`. -/
lemma recentre_eq (δ : Fin (J + 2) → ℝ) (h0 : 0 < δ 0) (hb : 0 < δ (Fin.last _)) (e : Fin (J + 2) → ℝ)
    (c c₀ L : ℝ) (hc : c - c₀ = 2 * L * e 0) :
    diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-c))ᵀ *ᵥ e) =
      diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-c₀))ᵀ *ᵥ e) +
        Pi.single (M := fun _ : Fin (J + 2) => ℝ) 0 (-(2 * L) *
          ((diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-c₀))ᵀ *ᵥ e)) 0 *
              (diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-c₀))ᵀ *ᵥ e)) (Fin.last _) /
              Real.sqrt (δ (Fin.last _)) +
            c₀ * Real.sqrt (δ 0) *
              (diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-c₀))ᵀ *ᵥ e)) (Fin.last _) ^ 2 /
              δ (Fin.last _))) := by
  have hl0 : (Fin.last (J + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hsb : 0 < Real.sqrt (δ (Fin.last _)) := Real.sqrt_pos.2 hb
  have hsq : Real.sqrt (δ (Fin.last _)) ^ 2 = δ (Fin.last _) := Real.sq_sqrt hb.le
  funext i
  simp only [mulVec_diagonal, Qc_transpose_mulVec, Pi.add_apply, ite_eq_right hl0, add_zero]
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true, Pi.single_eq_same]
    have hc' : c = c₀ + 2 * L * e 0 := by linarith
    rw [hc']
    field_simp
    rw [hsq]
    ring
  · simp [hi, Pi.single_apply]

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `N = cπ/h → ∞`. -/
theorem Nh_tendsto (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    Tendsto (Nh D) atTop atTop := by
  have hh : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Mo.design.h_tendsto, Eventually.of_forall Mo.design.h_pos⟩
  have hc : 0 < D.c * π := mul_pos Mo.design.c_pos Real.pi_pos
  have := (tendsto_inv_nhdsGT_zero.comp hh).const_mul_atTop hc
  exact this.congr fun N => by simp [Nh, div_eq_mul_inv]

/-- **`log² N/(D^e_{ββ})^{1/2} → 0`** (`D^e_{ββ} ≍ h^{-d}`, `thm5b'_diag`). -/
theorem logNh_sq_div_sqrt_diag (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    Tendsto (fun N => Real.log (Nh D N) ^ 2 /
      Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))) atTop (𝓝 0) := by
  set I : ℝ := ∫ u in closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 :=
      integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold PhiB; ring
    rw [e] at h; exact h
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  have hL : 0 < D.L := Mo.design.L_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hd : (0 : ℝ) < (d : ℝ) / 2 := by have := Mo.d_pos; positivity
  -- `D^e_{ββ} ≥ κ' N^d`, `κ' = μ_0²(1/4)(L/(2π))^d I/(cπ)^d`
  set κ : ℝ := μ 0 ^ 2 * (1 / 4) * (D.L / (2 * π) / (D.c * π)) ^ d * I
  have hκ : 0 < κ := by positivity
  have hratio := (thm5b'_diag (μ := μ) R Mo A).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hlow : ∀ᶠ N in atTop, κ * Nh D N ^ d ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    filter_upwards [hratio] with N hN
    have hhN := hh N
    set den := μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I
    have hden : 0 < den := by positivity
    have hG : den / 2 ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
      have := (lt_div_iff₀ hden).1 hN
      linarith
    refine le_trans (le_of_eq ?_) hG
    simp only [κ, den, Nh, div_pow, mul_pow]
    field_simp
    ring
  -- `log² x / x^{d/2} → 0`
  have hlo : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x ^ ((d : ℝ) / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop 2 hd).tendsto_div_nhds_zero
  have hlo' := (hlo.comp (Nh_tendsto Mo)).const_mul (Real.sqrt κ)⁻¹
  rw [mul_zero] at hlo'
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) ?_ hlo'
  have hNpos : ∀ N, 0 < Nh D N := fun N => by unfold Nh; have := hh N; positivity
  filter_upwards [hlow] with N hN
  have hx := hNpos N
  have hxd : 0 < Nh D N ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have hsq : Real.sqrt κ * Nh D N ^ ((d : ℝ) / 2) ≤
      Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)) := by
    have e : Real.sqrt κ * Nh D N ^ ((d : ℝ) / 2) = Real.sqrt (κ * Nh D N ^ d) := by
      rw [Real.sqrt_mul hκ.le, Real.sqrt_eq_rpow (Nh D N ^ d), ← Real.rpow_natCast,
        ← Real.rpow_mul hx.le]
      congr 2; ring
    rw [e]; exact Real.sqrt_le_sqrt hN
  have hpos : 0 < Real.sqrt κ * Nh D N ^ ((d : ℝ) / 2) := mul_pos (Real.sqrt_pos.2 hκ) hxd
  simp only [Function.comp, Real.rpow_two]
  calc Real.log (Nh D N) ^ 2 / Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))
      ≤ Real.log (Nh D N) ^ 2 / (Real.sqrt κ * Nh D N ^ ((d : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hpos hsq
    _ = (Real.sqrt κ)⁻¹ * (Real.log (Nh D N) ^ 2 / Nh D N ^ ((d : ℝ) / 2)) := by
        field_simp

/-- Real-number step: the size of the centring correction. -/
lemma recentre_corr_le {L c₀ m C a b δ0 δb n : ℝ} (hc₀ : c₀ = 2 * m * L) (h0 : 0 ≤ δ0) (hb : 0 < δb)
    (hC : 0 ≤ C) (hδ : δ0 ≤ C * δb) (ha : |a| ≤ n) (hb' : |b| ≤ n) :
    |-(2 * L) * (a * b / Real.sqrt δb + c₀ * Real.sqrt δ0 * b ^ 2 / δb)| ≤
      (2 * |L| + 4 * |m| * Real.sqrt C * L ^ 2) / Real.sqrt δb * (n * n) := by
  set s := Real.sqrt δb
  have hs : 0 < s := Real.sqrt_pos.2 hb
  have hss : s ^ 2 = δb := Real.sq_sqrt hb.le
  have hn : 0 ≤ n := (abs_nonneg a).trans ha
  set t := Real.sqrt δ0 / s
  have ht0 : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hs.le
  have ht : t ≤ Real.sqrt C := by
    rw [div_le_iff₀ hs]
    calc Real.sqrt δ0 ≤ Real.sqrt (C * δb) := Real.sqrt_le_sqrt hδ
      _ = Real.sqrt C * s := Real.sqrt_mul hC _
  have e : -(2 * L) * (a * b / s + c₀ * Real.sqrt δ0 * b ^ 2 / δb) =
      -(2 * L) / s * (a * b + c₀ * t * b ^ 2) := by
    rw [← hss]; simp only [t]; field_simp
  rw [e, abs_mul, abs_div, abs_neg, abs_mul, abs_two, abs_of_pos hs]
  have hab : |a * b| ≤ n * n := by rw [abs_mul]; exact mul_le_mul ha hb' (abs_nonneg _) hn
  have hb2 : b ^ 2 ≤ n * n := by rw [← sq_abs, sq]; exact mul_le_mul hb' hb' (abs_nonneg _) hn
  have h2 : |c₀ * t * b ^ 2| ≤ 2 * |m| * |L| * Real.sqrt C * (n * n) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg b), hc₀, abs_mul, abs_mul, abs_two]
    have h1 : 0 ≤ 2 * |m| * |L| := by positivity
    have h3 := mul_le_mul ht hb2 (sq_nonneg b) (Real.sqrt_nonneg C)
    have h4 := mul_le_mul_of_nonneg_left h3 h1
    have e1 : 2 * |m| * |L| * t * b ^ 2 = 2 * |m| * |L| * (t * b ^ 2) := by ring
    have e2 : 2 * |m| * |L| * Real.sqrt C * (n * n) = 2 * |m| * |L| * (Real.sqrt C * (n * n)) := by ring
    rw [e1, e2]; exact h4
  have hsum : |a * b + c₀ * t * b ^ 2| ≤ (1 + 2 * |m| * |L| * Real.sqrt C) * (n * n) := by
    refine (abs_add_le _ _).trans ?_
    linarith
  have hL2 : |L| * |L| = L ^ 2 := by rw [← sq, sq_abs]
  calc 2 * |L| / s * |a * b + c₀ * t * b ^ 2| ≤ 2 * |L| / s * ((1 + 2 * |m| * |L| * Real.sqrt C) * (n * n)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * |L| + 4 * |m| * Real.sqrt C * (|L| * |L|)) / s * (n * n) := by ring
    _ = _ := by rw [hL2]

/-- The deterministic rate of the centring correction. -/
def recRate (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β C : ℝ)
    (N : ℕ) : ℝ :=
  (2 * |Real.log (Nh D N)| + 4 * |μ 0| * Real.sqrt C * Real.log (Nh D N) ^ 2) /
    Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))

theorem recRate_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) (C : ℝ) :
    Tendsto (recRate D bβ μ β C) atTop (𝓝 0) := by
  have h2 := logNh_sq_div_sqrt_diag R Mo A
  have h1 : Tendsto (fun N => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (aE_diag_tendsto R Mo A (Fin.last _)))
  have hL : Tendsto (fun N => |Real.log (Nh D N)| /
      Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))) atTop (𝓝 0) := by
    have hs := h1.add h2
    rw [add_zero] at hs
    refine squeeze_zero (fun N => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (fun N => ?_) hs
    have hle : |Real.log (Nh D N)| ≤ 1 + Real.log (Nh D N) ^ 2 := by
      nlinarith [sq_nonneg (|Real.log (Nh D N)| - 1), sq_abs (Real.log (Nh D N))]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc |Real.log (Nh D N)| * (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)))⁻¹
        ≤ (1 + Real.log (Nh D N) ^ 2) * (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = _ := by ring
  have := (hL.const_mul 2).add (h2.const_mul (4 * |μ 0| * Real.sqrt C))
  rw [mul_zero, mul_zero, add_zero] at this
  refine this.congr fun N => ?_
  simp only [recRate]; ring

/-- `D^e_{00} ≤ #𝒦_N` (`a^h_0 = B^h_0/B^h_0`). -/
lemma gramDiag_aE_zero_le (N : ℕ) :
    gramDiag (D.K N) (aE D bβ N μ β) 0 ≤ ((D.K N).card : ℝ) := by
  unfold gramDiag
  have h : ∀ k, aE D bβ N μ β k 0 ^ 2 ≤ 1 := fun k => by
    rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl, aE_castSucc]
    exact div_self_sq_le_one _
  simpa using Finset.sum_le_sum (s := D.K N) fun k _ => h k

/-- **Negligibility of the one-step error from the limits with the deterministic centring `c₀`**: if
`Ĥ^{c₀}_N →P G_{e,c}` and `ŝ^{c₀}_N - s^e_N = o_P(1)`, then `D^{e 1/2}(θ̂^c - θ) - D^{e 1/2}(μ̂^e - (μ,0)) = o_P(1)`,
with `θ̂^c` re-centred by the one-step output `μ̂_0` (as in `Thm5b'`). -/
theorem negligible_of_score0 (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hG : TendstoInProb P atTop (fun N ω => toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)))
    (hS : IsLittleOP P atTop (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      sE D bβ μ β N (ξ N ω).ofLp) 1) :
    IsLittleOP P atTop (fun N ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      oracleNorm D bβ μ β N (ξ N ω).ofLp) 1 := by
  set G := gridGec (eβ β) (ℓ β 0) β γ D.c
  have W := pgramInputsW_aE R Mo A H
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 W.gram_posDef.det_pos.ne'
  obtain ⟨Y, hY⟩ : ∃ Y : EuclideanSpace ℝ (Fin (J + 2)) → EuclideanSpace ℝ (Fin (J + 2)),
      HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • G⁻¹))
        (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • G⁻¹)) :=
    ⟨id, HasLaw.id⟩
  have hO := oracleE_clt R Mo A H ξ hξ hY
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (J + 2) => ℝ)).toContinuousLinearMap
  have hOb : AsymptoticStats.IsBigOP P atTop (fun N ω => (oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp) 1 :=
    (AsymptoticStats.TendstoInDistribution.isBigOP_one hO).clm L
  obtain ⟨C, hC⟩ := card_K_le_gramDiag_last (μ := μ) R Mo A
  have hev : ∀ᶠ N in atTop, (∀ j, 0 < gramDiag (D.K N) (aE D bβ N μ β) j) ∧
      IsUnit (gramOn (D.K N) (aE D bβ N μ β)).det ∧ IsUnit (normGram (D.K N) (aE D bβ N μ β)).det ∧
      gramDiag (D.K N) (aE D bβ N μ β) 0 ≤ max C 0 * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    have hdet : Tendsto (fun N => (normGram (D.K N) (aE D bβ N μ β)).det) atTop (𝓝 G.det) :=
      ((continuous_id.matrix_det).tendsto G).comp H.normGram_tendsto
    filter_upwards [W.eventually_diag_pos, W.eventually_isUnit, hdet.eventually_ne hGu.ne_zero, hC]
      with N h1 h2 h3 h4
    refine ⟨h1, h2, isUnit_iff_ne_zero.2 h3, ?_⟩
    refine (gramDiag_aE_zero_le N).trans (h4.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (h1 _).le
  have hNb : IsBigOP P atTop (fun N (_ : Ω N) => toPi (normGram (D.K N) (aE D bβ N μ β))) 1 := by
    refine isBigOP_of_isBigO ?_
    have ht : Tendsto (fun N => toPi (normGram (D.K N) (aE D bβ N μ β))) atTop (𝓝 (toPi G)) :=
      continuous_toPi.continuousAt.tendsto.comp H.normGram_tendsto
    exact ht.isBigO_one (F := ℝ)
  have hy : IsBigOP P atTop (fun N ω => sE D bβ μ β N (ξ N ω).ofLp) 1 := by
    have := hNb.of_norm_le_mul (W := fun N ω => sE D bβ μ β N (ξ N ω).ofLp) hOb ((J + 2 : ℕ) : ℝ) ?_
    · simpa using this
    filter_upwards [hev] with N hN ω
    have e := oracle_score_form D bβ μ β N (ξ N ω).ofLp hN.2.1 hN.1
    have e' : sE D bβ μ β N (ξ N ω).ofLp =
        normGram (D.K N) (aE D bβ N μ β) *ᵥ (oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp := by
      rw [e, mulVec_mulVec, mul_nonsing_inv _ hN.2.2.1, one_mulVec]
    rw [e']
    exact_mod_cast norm_mulVec_le_pi _ _
  -- Slutsky for the fit with centring `c₀`
  have hLS := ls_slutsky (fun N ω => HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)
    (fun N => normGram (D.K N) (aE D bβ N μ β)) G hGu hG
    (continuous_toPi.continuousAt.tendsto.comp H.normGram_tendsto)
    (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (fun N ω => sE D bβ μ β N (ξ N ω).ofLp) hS hy
  set V0 : ∀ N, Ω N → Fin (J + 2) → ℝ := fun N ω =>
    (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)⁻¹ *ᵥ scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp
  set ora : ∀ N, Ω N → Fin (J + 2) → ℝ := fun N ω =>
    (normGram (D.K N) (aE D bβ N μ β))⁻¹ *ᵥ sE D bβ μ β N (ξ N ω).ofLp
  have hora : IsBigOP P atTop ora 1 := by
    refine hOb.of_norm_le 1 ?_
    filter_upwards [hev] with N hN ω
    rw [one_mul, oracle_score_form D bβ μ β N (ξ N ω).ofLp hN.2.1 hN.1]
  have hV0 : IsBigOP P atTop V0 1 :=
    (hLS.isBigOP.add hora).of_norm_le 1 (Eventually.of_forall fun N ω => by simp [V0, ora])
  have hq : IsBigOP P atTop (fun N ω => ‖V0 N ω‖ * ‖V0 N ω‖) 1 := by
    have := hV0.of_norm_le_mul (W := fun N ω => ‖V0 N ω‖ * ‖V0 N ω‖) hV0 1
      (Eventually.of_forall fun N ω => by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    rwa [mul_one] at this
  have hrq : IsLittleOP P atTop (fun N ω => recRate D bβ μ β (max C 0) N * (‖V0 N ω‖ * ‖V0 N ω‖)) 1 :=
    hq.scale_tendsto (by simpa using recRate_tendsto R Mo A (max C 0))
  have hYo : IsLittleOP P atTop (fun N ω => ‖V0 N ω - ora N ω‖ +
      recRate D bβ μ β (max C 0) N * (‖V0 N ω‖ * ‖V0 N ω‖)) 1 :=
    (hLS.congr_norm (Y := fun N ω => ‖V0 N ω - ora N ω‖)
      (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, abs_norm])).add hrq
  -- the event `{𝓗(θ̃) invertible}`
  set S : ∀ N, Set (Ω N) := fun N =>
    {ω | IsUnit (gramOn (D.K N) (gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)).det}
  have hSc : Tendsto (fun N => P N (S N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (prob_det_zero _ G hGu hG) (fun _ => zero_le) fun N => measure_mono fun ω hω => ?_
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω
    simp only [Set.mem_ofPred_eq, HcT0, gramOn_mulVec_left, det_mul, hω]
    ring
  have hXs : IsLittleOP P atTop (fun N ω => (thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp) 1 := by
    refine isLittleOP_of_le_on S hSc ?_ hYo
    filter_upwards [hev] with N hN ω hω
    set y := (ξ N ω).ofLp
    set b := βt N y
    set δ := gramDiag (D.K N) (aE D bβ N μ β)
    set e := gnStep D bβ N b y - snoc μ β
    have hv : diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-cTrue D μ N))ᵀ *ᵥ e) = V0 N ω :=
      gnStep_Qc_score_form D bβ μ β N b y hω δ hN.1 (cTrue D μ N)
    have hth : (thetaNorm D bβ μ β N b y).ofLp =
        diagonal (fun j => Real.sqrt (δ j)) *ᵥ ((Qc (-(2 * gnStep D bβ N b y 0 * Real.log (Nh D N))))ᵀ *ᵥ e) := by
      rw [thetaNorm, ← WithLp.toLp_sub, ofLp_toEuclideanCLM]
      rw [thetaHatC_sub]
      rfl
    have hc : 2 * gnStep D bβ N b y 0 * Real.log (Nh D N) - cTrue D μ N = 2 * Real.log (Nh D N) * e 0 := by
      simp only [e, Pi.sub_apply, snoc_zero, cTrue]; ring
    have hre := recentre_eq δ (hN.1 0) (hN.1 _) e _ _ _ hc
    rw [hv] at hre
    have hor : (oracleNorm D bβ μ β N y).ofLp = ora N ω := oracle_score_form D bβ μ β N y hN.2.1 hN.1
    rw [WithLp.ofLp_sub, hth, hre, hor]
    set corr := -(2 * Real.log (Nh D N)) * (V0 N ω 0 * V0 N ω (Fin.last _) / Real.sqrt (δ (Fin.last _)) +
      cTrue D μ N * Real.sqrt (δ 0) * V0 N ω (Fin.last _) ^ 2 / δ (Fin.last _))
    have hcorr : |corr| ≤ recRate D bβ μ β (max C 0) N * (‖V0 N ω‖ * ‖V0 N ω‖) :=
      recentre_corr_le (m := μ 0) (by simp [cTrue]) (hN.1 0).le (hN.1 _) (le_max_right _ _) hN.2.2.2
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ _))
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ _))
    have hsplit : V0 N ω + Pi.single (M := fun _ : Fin (J + 2) => ℝ) 0 corr - ora N ω =
        (V0 N ω - ora N ω) + Pi.single (M := fun _ : Fin (J + 2) => ℝ) 0 corr := by abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    gcongr
    rw [Pi.norm_single, Real.norm_eq_abs]
    exact hcorr
  have h2 := hXs.clm (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (J + 2) => ℝ)).symm.toContinuousLinearMap
  exact h2.congr_norm (Eventually.of_forall fun N ω => rfl)

/-- `LamRegInputs` from the hypotheses of `Thm5b'` (all deterministic inputs on `λ^h_N` are proved). -/
theorem lamRegInputs_of (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f :=
  (LamStep2.toRest R Mo A ⟨step2_factorsE R Mo A, (lamStep2'_of R Mo A).step2_symm,
    (lamStep2'_of R Mo A).step2_complete, (lamStep2'_of R Mo A).step2_conj⟩).toInputs R Mo A

/-- **`Thm5b'` from HB and HS0**: HS with the deterministic centring `c₀ = 2μ_0 log N` (`HcT0`, `scT0`) in place
of the one-step centring `ĉ = 2μ̂_0 log N` (`HcT`, `scT`); no input on `ĉ` (G3) is needed. -/
theorem thm5b'_of_HB_HS0
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HS0 : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        TendstoInProb P atTop (fun N ω => toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
          (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) ∧
        IsLittleOP P atTop (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi := by
  refine thm5b'_of_negligible (fun R Mo A => lamRegInputs_of R Mo A)
    fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ => ⟨fun N => ?_, ?_⟩
  · exact thetaNorm_aemeasurable D bβ μ β N (HB N) (ξ N) (hξ N).aemeasurable (βt N) (hβm N)
  · obtain ⟨hG, hS⟩ := HS0 R Mo A Ω mΩ P ξ hξ βt hβm hβ
    exact negligible_of_score0 R Mo A (lamRegInputs_of R Mo A) ξ hξ βt hG hS

end Microergodic.C5b
