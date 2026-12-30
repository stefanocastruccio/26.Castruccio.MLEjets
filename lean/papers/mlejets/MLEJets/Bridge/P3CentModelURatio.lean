import MLEJets.Bridge.GridCentNearSymb
import MLEJets.Bridge.P3CentModelU

/-!
# The ratio bounds of `lem:pc-symb`(b) for the unclipped centred model `centModelU`

Paper: `supp/part3.tex`, `lem:pc-symb`(b), `lem:pc-near` (folding paragraph), `ass:K`(i) (the bounds
`c(1+|ω|)^{-2β} ≤ f_ϑ ≤ C(1+|ω|)^{-2β}` uniform on `Θ'`).

`centModel` reads its log-ratio bound `|log(f_y/f_0)| ≤ C₀ + 2|β-β₀|Λ_h` from the MVT and `dist y ϑ₀ < 1`
(`abs_log_centRatio_le(_K)`). Here the bound comes from the uniform two-sided bounds of `ass:K`(i) (`centAssKi`), with
no distance restriction:

* `abs_log_centRatio_le_U`: for `y = A_hϑᶜ ∈ U` with `2|β-β₀| ≤ ε₀` and `|β-β₀|log(1/h) ≤ K₀`,
  `|log(f_y/f_0)| ≤ C₀ + 2|β-β₀|Λ_h` (`C₀ = log(C/c) + ε₀log(1+√d) + 2K₀`);
* `centFold_ratio_le_KU`: the folded ratio bounds `|(∂_aF^c)_h/f_h| ≤ KM^h_a`, `|(∂_a∂_bF^c)_h/f_h| ≤ KM^h_aM^h_b`
  under the same hypotheses;
* `centModelU_beta_sub`, `centModelU_F_zero`;
* `centModelU_ratio_bounds_K`, `centModelU_l2Rep_range_K`: the model-level versions for `centModelU` (the
  `β`-clipping `|Δ_ββu_β| < ε₀/2` is a hypothesis; on the near region it holds for small `h`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

section bounds

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- `log(1+|η|₂) ≤ log(1+√d) + Λ_h(η) + log(1/h)`. -/
lemma log_one_add_eNorm_le_lamH {h : ℝ} (hh : 0 < h) (η : Fin d → ℝ) :
    Real.log (1 + Partials19b.eNorm η) ≤ Real.log (1 + √d) + (lamH h η + Real.log (1 / h)) := by
  have he := eNorm_nonneg η
  have hn := norm_nonneg η
  have hs := Real.sqrt_nonneg (d : ℝ)
  have h1 : 1 + Partials19b.eNorm η ≤ (1 + √d) * (1 + ‖η‖) := by
    have := eNorm_le_sqrt_mul_norm η
    nlinarith [mul_nonneg hs hn]
  have h2 := Real.log_le_log (by linarith) h1
  rw [Real.log_mul (by positivity) (by positivity)] at h2
  linarith [log_one_add_le_lamH hh η]

/-- **The log-ratio off the truth from `ass:K`(i)** (no distance restriction): for `y = A_hϑᶜ ∈ U` with
`2|β-β₀| ≤ ε₀` and `|β-β₀|log(1/h) ≤ K₀`, `|log(f_y/f_0)| ≤ C₀ + 2|β-β₀|Λ_h`. -/
theorem abs_log_centRatio_le_U (K0 : ℝ) (hK : centAssKi L U γ) (hx₀ : x₀ ∈ U) :
    ∃ C₀ : ℝ, ∀ h, 0 < h → h ≤ 1 → ∀ v : P3Vec (p + 2), cent x₀.2.2 h v ∈ U →
      2 * |(jetOf v).2.2 - x₀.2.2| ≤ cmEps d x₀ →
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ K0 → ∀ η,
      |Real.log (Real.exp (L (cent x₀.2.2 h v) η) / Real.exp (L x₀ η))| ≤
        C₀ + 2 * |(jetOf v).2.2 - x₀.2.2| * lamH h η := by
  obtain ⟨-, ⟨c, C, hc, hCb⟩, -, -⟩ := hK
  have hcC : c ≤ C := by
    have h1 := (hCb x₀ hx₀ 0).1.trans (hCb x₀ hx₀ 0).2
    have hp : 0 < (1 + Partials19b.eNorm (0 : Fin d → ℝ)) ^ (-2 * x₀.2.2) :=
      Real.rpow_pos_of_pos (by linarith [eNorm_nonneg (0 : Fin d → ℝ)]) _
    exact le_of_mul_le_mul_right h1 hp
  have hC : 0 < C := hc.trans_le hcC
  have hl2 : 0 ≤ Real.log (1 + √d) := Real.log_nonneg (by linarith [Real.sqrt_nonneg (d : ℝ)])
  refine ⟨Real.log C - Real.log c + max (cmEps d x₀) 0 * Real.log (1 + √d) + 2 * K0,
    fun h hh hh1 v hy hδε hδ η => ?_⟩
  set y := cent x₀.2.2 h v
  have hyβ : y.2.2 = (jetOf v).2.2 := rfl
  set δ := (jetOf v).2.2 - x₀.2.2
  rw [← Real.exp_sub, Real.log_exp]
  set ℓ := Real.log (1 + Partials19b.eNorm η)
  have hpos : 0 < 1 + Partials19b.eNorm η := by linarith [eNorm_nonneg η]
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith [eNorm_nonneg η])
  -- two-sided bounds on `L z η` for `z ∈ U`
  have hbd : ∀ z ∈ U, Real.log c - 2 * z.2.2 * ℓ ≤ L z η ∧ L z η ≤ Real.log C - 2 * z.2.2 * ℓ := by
    intro z hz
    obtain ⟨hlo, hhi⟩ := hCb z hz η
    have hX : 0 < (1 + Partials19b.eNorm η) ^ (-2 * z.2.2) := Real.rpow_pos_of_pos hpos _
    have elog : Real.log ((1 + Partials19b.eNorm η) ^ (-2 * z.2.2)) = -2 * z.2.2 * ℓ := Real.log_rpow hpos _
    constructor
    · have := Real.log_le_log (mul_pos hc hX) hlo
      rw [Real.log_exp, Real.log_mul hc.ne' hX.ne', elog] at this; linarith
    · have := Real.log_le_log (Real.exp_pos _) hhi
      rw [Real.log_exp, Real.log_mul hC.ne' hX.ne', elog] at this; linarith
  obtain ⟨hy1, hy2⟩ := hbd y hy
  obtain ⟨hx1, hx2⟩ := hbd x₀ hx₀
  rw [hyβ] at hy1 hy2
  have hdiff : |L y η - L x₀ η| ≤ (Real.log C - Real.log c) + 2 * |δ| * ℓ := by
    have e1 : 2 * (jetOf v).2.2 * ℓ = 2 * x₀.2.2 * ℓ + 2 * δ * ℓ := by simp only [δ]; ring
    have hδℓ : |2 * δ * ℓ| = 2 * |δ| * ℓ := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hℓ0]
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self (2 * δ * ℓ), neg_abs_le (2 * δ * ℓ)]
  have hℓb := log_one_add_eNorm_le_lamH hh η
  have hδ0 := abs_nonneg δ
  have hlh : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hlam0 : 0 ≤ lamH h η := zero_le_one.trans (one_le_lamH h η)
  have hm : 2 * |δ| * Real.log (1 + √d) ≤ max (cmEps d x₀) 0 * Real.log (1 + √d) :=
    mul_le_mul_of_nonneg_right (hδε.trans (le_max_left _ _)) hl2
  have : 2 * |δ| * ℓ ≤ 2 * |δ| * Real.log (1 + √d) + 2 * (|δ| * Real.log (1 / h)) + 2 * |δ| * lamH h η := by
    have := mul_le_mul_of_nonneg_left hℓb (by positivity : (0 : ℝ) ≤ 2 * |δ|)
    linarith
  linarith

/-- **`centFold_ratio_le_K` without the distance clipping** (`ass:K`(i) uniform on `U`): for `A_hϑᶜ ∈ U`,
`|β-β₀| < ε₀/2` and `|β-β₀|log(1/h) ≤ K₀`. -/
theorem centFold_ratio_le_KU (K0 : ℝ) (hK0 : 0 ≤ K0) (hKi : centAssKi L U γ) (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v : P3Vec (p + 2), cent x₀.2.2 h v ∈ U →
      |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 →
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ K0 → ∀ ω,
      (∀ a, |foldSum h (fun η => Real.exp (L (cent x₀.2.2 h v) η) *
          pd L (cent x₀.2.2 h v) (centLin h (EuclideanSpace.single a 1)) η) ω /
          foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤ K * centEnv γ h a ω) ∧
      (∀ a b, |foldSum h (centD2 L x₀.2.2 h v a b) ω / foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤
          K * (centEnv γ h a ω * centEnv γ h b ω)) := by
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set ε := (2 * x₀.2.2 - d) / 8
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((2 : ℕ) : ℝ) * ε + cmEps d x₀) := by
    simp only [ε, cmEps]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 2 * K0) 2 hc (fun η => (hb η).1)
    (fun η => (hb η).2) hε he₀ (by linarith) has
  obtain ⟨A, hA, hpd⟩ := abs_pd_centLin_le hF hU hLS
  obtain ⟨A₂, hA₂, hpd2⟩ := abs_pd2_centLin_le hF hU hLS
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U (d := d) K0 hKi hx₀
  have hγ' := cgam_nonneg (fun j => (hF.order j).1)
  set B := A + A * A + A₂
  refine ⟨K' * (B * Real.exp C₀), by positivity, fun h hh hh1 v hy hδε hδ ω => ?_⟩
  set y := cent x₀.2.2 h v
  set δ := (jetOf v).2.2 - x₀.2.2
  have he : 0 ≤ 2 * |δ| := by positivity
  have hee : 2 * |δ| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |δ| * Real.log (1 / h) ≤ 2 * K0 := by linarith
  have hlog := hC₀ h hh hh1 v hy (by linarith) hδ
  have hEnv : ∀ a, 0 ≤ centEnv γ h a ω := fun a => centEnv_nonneg h a ω
  have hBe : 0 ≤ Real.exp C₀ := (Real.exp_pos _).le
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have hk : ck a ≤ 2 := (ck_le_one a).trans (by norm_num)
    have := hR (ck a) hk h hh hh1 (2 * |δ|) he hee heK A (cgam γ a) C₀ hA (hγ' a)
      (fun η => Real.exp (L y η)) (fun η => Real.exp (L y η) * pd L y (centLin h (EuclideanSpace.single a 1)) η)
      (fun η => Real.exp_pos _) hlog (fun η => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hpd h hh y hy a η) (Real.exp_pos _).le) ω
    rw [← centEnv_eq] at this
    refine this.trans ?_
    have : A ≤ B := by have := mul_nonneg hA hA; simp only [B]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hBe) hK')
      (hEnv a)
  · have hk : ck a + ck b ≤ 2 := by have := ck_le_one a; have := ck_le_one b; omega
    have hG : ∀ η, |centD2 L x₀.2.2 h v a b η| ≤
        (A * A + A₂) * GaussianLean.wEnv (cgam γ a + cgam γ b) η * lamH h η ^ (ck a + ck b) *
          Real.exp (L y η) := fun η => by
      unfold centD2
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hl1 : 1 ≤ lamH h η ^ (ck a + ck b) := one_le_pow₀ (one_le_lamH h η)
      have hW := GaussianLean.wEnv_nonneg (cgam γ a + cgam γ b) η
      have h1 := hpd h hh y hy a η
      have h2 := hpd h hh y hy b η
      have h3 := hpd2 h y hy a b η
      have e1 : A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a *
          (A * GaussianLean.wEnv (cgam γ b) η * lamH h η ^ ck b) =
          A * A * GaussianLean.wEnv (cgam γ a + cgam γ b) η * lamH h η ^ (ck a + ck b) := by
        rw [GaussianLean.wEnv_add, pow_add]; ring
      calc |pd L y (centLin h (EuclideanSpace.single a 1)) η * pd L y (centLin h (EuclideanSpace.single b 1)) η +
            pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η|
          ≤ |pd L y (centLin h (EuclideanSpace.single a 1)) η| * |pd L y (centLin h (EuclideanSpace.single b 1)) η| +
            |pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) η| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ A * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a *
            (A * GaussianLean.wEnv (cgam γ b) η * lamH h η ^ ck b) +
            A₂ * GaussianLean.wEnv (cgam γ a + cgam γ b) η * 1 := by
            rw [mul_one]; exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
        _ ≤ _ := by
            rw [e1]
            have := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hA₂ hW)
            nlinarith
    have := hR (ck a + ck b) hk h hh hh1 (2 * |δ|) he hee heK (A * A + A₂) (cgam γ a + cgam γ b) C₀
      (by positivity) (add_nonneg (hγ' a) (hγ' b)) (fun η => Real.exp (L y η)) (centD2 L x₀.2.2 h v a b)
      (fun η => Real.exp_pos _) hlog hG ω
    rw [mEnv_add, pow_add, show mEnv h (cgam γ a) ω * mEnv h (cgam γ b) ω *
        (LambdaBar h (dualLattice h) ω ^ ck a * LambdaBar h (dualLattice h) ω ^ ck b) =
        (mEnv h (cgam γ a) ω * LambdaBar h (dualLattice h) ω ^ ck a) *
        (mEnv h (cgam γ b) ω * LambdaBar h (dualLattice h) ω ^ ck b) by ring, ← centEnv_eq, ← centEnv_eq] at this
    refine this.trans ?_
    have : A * A + A₂ ≤ B := by simp only [B]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hBe) hK')
      (mul_nonneg (hEnv a) (hEnv b))

end bounds

section centModelURatio

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma centModelU_beta_sub (n : ℕ) (u : Fin (p + 2) → ℝ) :
    (jetOf ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
      Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
  simp only [P3FoldModelN.pt, jetOf]
  show (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) + Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) -
    x₀.2.2 = _
  simp [ofJet]

lemma centModelU_F_zero (n : ℕ) (η : P3Vec r) :
    (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.F n 0 η = foldE (h n) (fun ω => Real.exp (L x₀ ω)) := by
  rw [P3FoldModelN.toFoldCov_F_zero]
  show foldE (h n) (fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω)) = _
  rw [cent_ofJet]

/-- **`centModel_ratio_bounds_K` for `centModelU`**: on `{u : ϑ₀+Δₙu ∈ A_h⁻¹U, |Δ_ββu_β| < ε₀/2,
|Δ_ββu_β|log(1/h) ≤ K₀}`. -/
theorem centModelU_ratio_bounds_K (K0 : ℝ) (hK0 : 0 ≤ K0) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ n (u : Fin (p + 2) → ℝ),
      (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
        (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ K0 → ∀ x : E × Fin 2,
      (∀ a, |(centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).DrN n u η0 x (Pi.single a 1)| ≤
        Cb * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))) ∧
      (∀ a b, |(centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h) n a u η0 x
          (Pi.single b 1)| ≤
        Cb * ((Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) * (Δ n b * centEnv γ (h n) b (WithLp.ofLp x.1)))) := by
  obtain ⟨K, hKn, hR⟩ := centFold_ratio_le_KU K0 hK0 hK hE hF hU hx₀ hLS
  refine ⟨K, hKn, fun n u hu hε hδ x => ?_⟩
  set M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
  set v := M.ptS n (WithLp.toLp 2 u)
  have hv : cent x₀.2.2 (h n) v ∈ U := M.ptS_mem n _
  have hvpt : v = M.pt n (WithLp.toLp 2 u) := by simp only [v, P3FoldModelN.ptS, ite_eq_left hu]
  have hδ' : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ K0 := by
    rw [hvpt, centModelU_beta_sub]; exact hδ
  have hε' : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by
    rw [hvpt, centModelU_beta_sub]; exact hε
  obtain ⟨h1, h2⟩ := hR (h n) (hh n) (hh1 n) v hv hε' hδ' (WithLp.ofLp x.1)
  have hF0 : M.toFoldCov.F n 0 M.toFoldCov.η0 = foldE (h n) (fun ω => Real.exp (L x₀ ω)) :=
    centModelU_F_zero hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm n _
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [P3FoldModelN.DrN_single, hF0]
    show |Δ n a * foldSum (h n) (fun η => Real.exp (L (cent x₀.2.2 (h n) v) η) *
      pd L (cent x₀.2.2 (h n) v) (centLin (h n) (EuclideanSpace.single a 1)) η) (WithLp.ofLp x.1) /
        foldSum (h n) (fun ω => Real.exp (L x₀ ω)) (WithLp.ofLp x.1)| ≤ _
    rw [mul_div_assoc, abs_mul, abs_of_pos (hΔ n a)]
    have := mul_le_mul_of_nonneg_left (h1 a) (hΔ n a).le
    linarith
  · rw [P3FoldModelN.D2rN_single, hF0]
    show |Δ n a * Δ n b * foldSum (h n) (centD2 L x₀.2.2 (h n) v a b) (WithLp.ofLp x.1) /
        foldSum (h n) (fun ω => Real.exp (L x₀ ω)) (WithLp.ofLp x.1)| ≤ _
    rw [mul_div_assoc, abs_mul, abs_of_pos (mul_pos (hΔ n a) (hΔ n b))]
    have := mul_le_mul_of_nonneg_left (h2 a b) (mul_pos (hΔ n a) (hΔ n b)).le
    linarith

/-- **`centModel_l2Rep_range_K` for `centModelU`**: `c ≤ f_{u,h}/f_{0,h} ≤ C` when `|Δ_ββu_β| < ε₀/2` and
`|Δ_ββu_β|log(1/h) ≤ K₀`. -/
theorem centModelU_l2Rep_range_K (K0 : ℝ) (hK0 : 0 ≤ K0) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ K0 →
      ∀ Dr D2r Me ρ η x,
      c ≤ 1 + ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).r n u η x ∧
      1 + ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).r n u η x ≤ C := by
  set M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c0, C0, hc0, -, hb⟩ := assE_sup hE
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U (d := d) K0 hK hx₀
  have hdec := hE.decay
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - cmEps d x₀ := by unfold cmEps; linarith
  obtain ⟨c, C, hc, hcC, hR⟩ := foldRatio_two_sided (K := 2 * K0) hc0 (fun η => (hb η).1) (fun η => (hb η).2) he₀
    (by linarith) has C₀
  refine ⟨c, C, hc, hcC, fun n u hε hu Dr D2r Me ρ η x => ?_⟩
  set v := M.ptS n (WithLp.toLp 2 u)
  have hv : cent x₀.2.2 (h n) v ∈ U := M.ptS_mem n _
  have hδ2 : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ K0 ∧ |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by
    have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
    by_cases hpt : M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n
    · have ev : v = M.pt n (WithLp.toLp 2 u) := ite_eq_left hpt
      have hpt' : ∀ i, WithLp.ofLp (M.pt n (WithLp.toLp 2 u)) i =
          WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) i + Δ n i * u i := fun i => rfl
      have jβ : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) = x₀.2.2 := by simp [ofJet]
      have e3 : (jetOf v).2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
        rw [ev]; simp only [jetOf, hpt', jβ]; ring
      rw [e3]; exact ⟨hu, hε⟩
    · have ev : v = M.ϑ0 := ite_eq_right hpt
      have : (jetOf v).2.2 - x₀.2.2 = 0 := by
        rw [ev]; show (jetOf (ofJet x₀)).2.2 - x₀.2.2 = 0; simp
      rw [this, abs_zero, zero_mul]; exact ⟨hK0, by linarith⟩
  obtain ⟨hδ, hδε⟩ := hδ2
  set δ := (jetOf v).2.2 - x₀.2.2
  have hlog := hC₀ (h n) (hh n) (hh1 n) v hv (by linarith) hδ
  have hb' := hR (h n) (hh n) (hh1 n) (2 * |δ|) (by positivity) (by linarith) (by linarith)
    (fun η => Real.exp (L (cent x₀.2.2 (h n) v) η)) (fun η => Real.exp_pos _) hlog (WithLp.ofLp x.1)
  have hF0 : M.toFoldCov.F n 0 M.toFoldCov.η0 = foldE (h n) (fun ω => Real.exp (L x₀ ω)) := by
    rw [M.toFoldCov_F_zero]
    congr 1; funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  have e : 1 + (M.l2Rep Dr D2r Me ρ).r n u η x = foldSum (h n) (fun η => Real.exp (L (cent x₀.2.2 (h n) v) η))
      (WithLp.ofLp x.1) / foldSum (h n) (fun ω => Real.exp (L x₀ ω)) (WithLp.ofLp x.1) := by
    show 1 + (M.toFoldCov.F n (WithLp.toLp 2 u) η x.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 - 1) = _
    rw [hF0, add_sub_cancel]
    rfl
  rw [e]; exact hb'

end centModelURatio

end MLEJets.Bridge
