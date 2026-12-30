import MLEJets.Bridge.PcSymbEF_56a

/-!
# `lem:pc-symb`(c), general form

`ℓ e = log f_{ϑ,e}` at a fixed `ϑ`, `e` the nuisance in an open convex `H'`, `η₀, e ∈ H'`, `|e−η₀| ≤ D₀`. From
`|∂_ηℓ| ≤ C_Nw_{γ'}` (and `|∂_η∂_aℓ| ≤ C_Nw_{γ'}w_a`, `|∂_aℓ(η₀)| ≤ Aw_aΛ_h^k`, `|∂²_ηℓ| ≤ C_Nw_{γ'}`): the folded bounds.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Mean value bound on a convex open set. -/
lemma mv_56a {H' : Set V} (hc : Convex ℝ H') {φ : V → ℝ} (hd : ∀ e ∈ H', DifferentiableAt ℝ φ e) {B : ℝ}
    (hB : ∀ e ∈ H', ‖fderiv ℝ φ e‖ ≤ B) {a b : V} (ha : a ∈ H') (hb : b ∈ H') : |φ b - φ a| ≤ B * ‖b - a‖ := by
  rw [← Real.norm_eq_abs]
  exact hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hB ha hb

lemma foldSum_sub_56a {h : ℝ} {g₁ g₂ : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (h1 : Summable fun q : Fin d → ℤ => ‖g₁ (ω + (2 * π / h) • intVec q)‖)
    (h2 : Summable fun q : Fin d → ℤ => ‖g₂ (ω + (2 * π / h) • intVec q)‖) :
    foldSum h g₁ ω - foldSum h g₂ ω = ∑' q : Fin d → ℤ, (fun η => g₁ η - g₂ η) (ω + (2 * π / h) • intVec q) :=
  (h1.of_norm.tsum_sub h2.of_norm).symm

/-- `‖∂_η(e^ℓg)‖ ≤ (‖∂_ηg‖ + |g|‖∂_ηℓ‖)e^ℓ`. -/
lemma mix_pt_56a {ℓ g : V → ℝ} {e : V} (hℓ : DifferentiableAt ℝ ℓ e) (hg : DifferentiableAt ℝ g e) {b₁ b₂ b₃ : ℝ}
    (h1 : ‖fderiv ℝ g e‖ ≤ b₁) (h2 : |g e| ≤ b₂) (h3 : ‖fderiv ℝ ℓ e‖ ≤ b₃) :
    ‖fderiv ℝ (fun e => Real.exp (ℓ e) * g e) e‖ ≤ (b₁ + b₂ * b₃) * Real.exp (ℓ e) := by
  have hE := Real.exp_pos (ℓ e)
  have hd : HasFDerivAt (fun e => Real.exp (ℓ e) * g e)
      (Real.exp (ℓ e) • fderiv ℝ g e + g e • Real.exp (ℓ e) • fderiv ℝ ℓ e) e := hℓ.hasFDerivAt.exp.mul hg.hasFDerivAt
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hE.le, Real.norm_eq_abs]
  have h4 := mul_le_mul h2 h3 (norm_nonneg _) ((abs_nonneg _).trans h2)
  have h5 := mul_le_mul_of_nonneg_left h1 hE.le
  have h6 := mul_le_mul_of_nonneg_left h4 hE.le
  linarith

/-- `‖∂²_ηe^ℓ‖ ≤ (‖∂²_ηℓ‖ + ‖∂_ηℓ‖²)e^ℓ`. -/
lemma second_pt_56a {ℓ : V → ℝ} {H' : Set V} (ho : IsOpen H') (hℓ : ContDiffOn ℝ 2 ℓ H') {e : V} (he : e ∈ H') {b₁ b₂ : ℝ}
    (h1 : ‖fderiv ℝ (fderiv ℝ ℓ) e‖ ≤ b₁) (h2 : ‖fderiv ℝ ℓ e‖ ≤ b₂) :
    ‖fderiv ℝ (fderiv ℝ (fun e => Real.exp (ℓ e))) e‖ ≤ (b₁ + b₂ * b₂) * Real.exp (ℓ e) := by
  have hE := Real.exp_pos (ℓ e)
  have hd : ∀ e' ∈ H', HasFDerivAt ℓ (fderiv ℝ ℓ e') e' := fun e' he' =>
    ((hℓ.contDiffAt (ho.mem_nhds he')).differentiableAt (by norm_num)).hasFDerivAt
  have hev : fderiv ℝ (fun e => Real.exp (ℓ e)) =ᶠ[𝓝 e] fun e' => Real.exp (ℓ e') • fderiv ℝ ℓ e' :=
    eventually_of_mem (ho.mem_nhds he) fun e' he' => (hd e' he').exp.fderiv
  have hD2 : DifferentiableAt ℝ (fderiv ℝ ℓ) e :=
    ((hℓ.contDiffAt (ho.mem_nhds he)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasFDerivAt (fun e' => Real.exp (ℓ e') • fderiv ℝ ℓ e') (Real.exp (ℓ e) • fderiv ℝ (fderiv ℝ ℓ) e +
      (Real.exp (ℓ e) • fderiv ℝ ℓ e).smulRight (fderiv ℝ ℓ e)) e := (hd e he).exp.smul hD2.hasFDerivAt
  rw [hev.fderiv_eq, h3.fderiv]
  refine (norm_add_le (E := V →L[ℝ] V →L[ℝ] ℝ) _ _).trans ?_
  have h7 : ‖Real.exp (ℓ e) • fderiv ℝ (fderiv ℝ ℓ) e‖ ≤ Real.exp (ℓ e) * ‖fderiv ℝ (fderiv ℝ ℓ) e‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg hE.le]
  refine (add_le_add_left h7 _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hE.le]
  have h4 := mul_le_mul h2 h2 (norm_nonneg _) ((norm_nonneg _).trans h2)
  have h5 := mul_le_mul_of_nonneg_left h1 hE.le
  have h6 := mul_le_mul_of_nonneg_left h4 hE.le
  linarith

/-- `|Fg − F₀g₀| ≤ (abG + M b)F₀` pointwise. -/
lemma diff_pt_56a {F F₀ g g₀ w v l M X B : ℝ} (hF₀ : 0 < F₀) (hF : |F - F₀| ≤ M * X * w * F₀) (hg : |g| ≤ B * (v * l))
    (hd : |g - g₀| ≤ M * (w * v)) (hM : 0 ≤ M) (hw : 0 ≤ w) (hv : 0 ≤ v) (hl : 1 ≤ l) :
    |F * g - F₀ * g₀| ≤ (M * X * B + M) * (v * w) * l * F₀ := by
  have e1 : F * g - F₀ * g₀ = (F - F₀) * g + F₀ * (g - g₀) := by ring
  have n1 : |(F - F₀) * g| ≤ M * X * w * F₀ * (B * (v * l)) := by
    rw [abs_mul]; exact mul_le_mul hF hg (abs_nonneg _) ((abs_nonneg _).trans hF)
  have n2 : |F₀ * (g - g₀)| ≤ F₀ * (M * (w * v) * l) := by
    rw [abs_mul, abs_of_pos hF₀]
    exact mul_le_mul_of_nonneg_left (hd.trans (le_mul_of_one_le_right (by positivity) hl)) hF₀.le
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq ?_))
  ring

set_option maxHeartbeats 1600000 in
theorem nuis_fold_56a {c C s C₀ K CN D₀ A γ' : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : (d : ℝ) < s) (hK : 0 ≤ K) (hCN : 0 ≤ CN)
    (hD₀ : 0 ≤ D₀) (hA : 0 ≤ A) (hγ' : 0 ≤ γ') :
    ∃ C' e₀ : ℝ, 0 < C' ∧ 0 < e₀ ∧ ∀ (f₀ : (Fin d → ℝ) → ℝ) (ℓ : V → (Fin d → ℝ) → ℝ) (H' : Set V) (η₀ e : V) (h ε : ℝ),
      NearBase_56a f₀ (fun ω => Real.exp (ℓ η₀ ω)) c C s C₀ K h ε → ε ≤ e₀ → IsOpen H' → Convex ℝ H' → η₀ ∈ H' → e ∈ H' →
      ‖e - η₀‖ ≤ D₀ → (∀ ω, ∀ e' ∈ H', DifferentiableAt ℝ (fun e => ℓ e ω) e') →
      (∀ ω, ∀ e' ∈ H', ‖fderiv ℝ (fun e => ℓ e ω) e'‖ ≤ CN * GaussianLean.wEnv γ' ω) → ∀ ω : Fin d → ℝ,
      let F : V → (Fin d → ℝ) → ℝ := fun e η => Real.exp (ℓ e η)
      let f₀h := foldSum h f₀ ω
      (0 < foldSum h (F η₀) ω ∧ C'⁻¹ ≤ foldSum h (F e) ω / foldSum h (F η₀) ω ∧
        foldSum h (F e) ω / foldSum h (F η₀) ω ≤ C') ∧
      |foldSum h (F e) ω - foldSum h (F η₀) ω| ≤ C' * mEnv h γ' ω * f₀h ∧
      FoldLe_56a h (fun η => fderiv ℝ (fun e => F e η) e) ω (C' * mEnv h γ' ω * f₀h) ∧
      (∀ (ℓv : V → (Fin d → ℝ) → ℝ) (k : ℕ) (γa : ℝ), k ≤ 1 → 0 ≤ γa →
        (∀ ω, ∀ e' ∈ H', DifferentiableAt ℝ (fun e => ℓv e ω) e') →
        (∀ ω, ∀ e' ∈ H', ‖fderiv ℝ (fun e => ℓv e ω) e'‖ ≤ CN * (GaussianLean.wEnv γ' ω * GaussianLean.wEnv γa ω)) →
        (∀ ω, |ℓv η₀ ω| ≤ A * GaussianLean.wEnv γa ω * lamH h ω ^ k) →
        FoldLe_56a h (fun η => fderiv ℝ (fun e => F e η * ℓv e η) e) ω
          (C' * (mEnv h γa ω * LambdaBar h (dualLattice h) ω ^ k * mEnv h γ' ω) * f₀h) ∧
        |foldSum h (fun η => F e η * ℓv e η) ω - foldSum h (fun η => F η₀ η * ℓv η₀ η) ω| ≤
          C' * (mEnv h γa ω * LambdaBar h (dualLattice h) ω ^ k * mEnv h γ' ω) * f₀h) ∧
      ((∀ ω, ContDiffOn ℝ 2 (fun e => ℓ e ω) H') →
        (∀ ω, ∀ e' ∈ H', ‖fderiv ℝ (fderiv ℝ (fun e => ℓ e ω)) e'‖ ≤ CN * GaussianLean.wEnv γ' ω) →
        FoldLe_56a h (fun η => fderiv ℝ (fderiv ℝ (fun e => F e η)) e) ω (C' * mEnv h γ' ω * f₀h)) := by
  obtain ⟨K₁, e₀, hK₁, he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := C₀ + CN * D₀) hc hC hs hK
  set X := Real.exp (CN * D₀) with hXd
  have hX : 1 ≤ X := Real.one_le_exp (by positivity)
  set M := CN * D₀
  have hM : 0 ≤ M := by positivity
  set Q := 1 + CN + CN * CN + M * X + M + A + (A + M) * CN + M * X * (A + M)
  have hAM : 0 ≤ A + M := by positivity
  have p1 : 0 ≤ CN * CN := by positivity
  have p2 : 0 ≤ M * X := by positivity
  have p3 : 0 ≤ (A + M) * CN := by positivity
  have p4 : 0 ≤ M * X * (A + M) := by positivity
  have hQ1 : 1 ≤ Q := by simp only [Q]; linarith
  have hQ : 0 ≤ Q := by linarith
  refine ⟨K₁ * K₁ * Q + K₁ * Q, e₀, by positivity, he₀, fun f₀ ℓ H' η₀ e h ε hnear hε ho hco hη₀ he hD hd hb ω => ?_⟩
  intro F f₀h
  have hW := fun (t : ℝ) (η : Fin d → ℝ) => GaussianLean.wEnv_nonneg t η
  have hW1 := fun (η : Fin d → ℝ) => Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η] : 1 ≤ 1 + ‖η‖)
    (by linarith : -γ' ≤ 0)
  have hw1 : ∀ η : Fin d → ℝ, GaussianLean.wEnv γ' η ≤ 1 := hW1
  -- `|ℓ e − ℓ η₀| ≤ M w'`
  have hdiff : ∀ η, |ℓ e η - ℓ η₀ η| ≤ M * GaussianLean.wEnv γ' η := fun η => by
    refine (mv_56a hco (hd η) (hb η) hη₀ he).trans ?_
    calc CN * GaussianLean.wEnv γ' η * ‖e - η₀‖ ≤ CN * GaussianLean.wEnv γ' η * D₀ :=
          mul_le_mul_of_nonneg_left hD (mul_nonneg hCN (hW _ _))
      _ = _ := by ring
  have hdiff1 : ∀ η, |ℓ e η - ℓ η₀ η| ≤ M := fun η =>
    (hdiff η).trans (mul_le_of_le_one_right hM (hw1 η))
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hnear
  have hnear0 : NearBase_56a f₀ (F η₀) c C s (C₀ + M) K h ε :=
    ⟨g1, g2, g3, g4, g5, g6, g7, fun η => (g8 η).trans (by linarith)⟩
  have hf0 : ∀ η, 0 < f₀ η := fun η => lt_of_lt_of_le (by positivity) (g5 η)
  have hneare : NearBase_56a f₀ (F e) c C s (C₀ + M) K h ε := by
    refine ⟨g1, g2, g3, g4, g5, g6, fun η => Real.exp_pos _, fun η => ?_⟩
    have h1 := g8 η
    rw [Real.log_div (Real.exp_pos _).ne' (hf0 η).ne', Real.log_exp] at h1 ⊢
    have h2 := abs_add_le (ℓ e η - ℓ η₀ η) (ℓ η₀ η - Real.log (f₀ η))
    rw [sub_add_sub_cancel] at h2
    linarith [hdiff1 η]
  obtain ⟨⟨r0, r1, r2⟩, hv0, -⟩ := hcore _ _ h ε hnear0 hε ω
  obtain ⟨⟨-, s1, s2⟩, hve, -⟩ := hcore _ _ h ε hneare hε ω
  have hF0 : ∀ η, 0 < F η₀ η := fun η => Real.exp_pos _
  have hFe : ∀ η, 0 < F e η := fun η => Real.exp_pos _
  -- `|F e − F η₀| ≤ M X w' F η₀`
  have hFd : ∀ η, |F e η - F η₀ η| ≤ M * X * GaussianLean.wEnv γ' η * F η₀ η := fun η => by
    have h1 : F e η - F η₀ η = F η₀ η * (Real.exp (ℓ e η - ℓ η₀ η) - 1) := by
      simp only [F]; rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
    have h2 : |Real.exp (ℓ e η - ℓ η₀ η) - 1| ≤ |ℓ e η - ℓ η₀ η| * Real.exp |ℓ e η - ℓ η₀ η| := by
      set t := ℓ e η - ℓ η₀ η
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
        have h3 := Real.add_one_le_exp (-t)
        have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos t]
      · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
        have h3 := Real.add_one_le_exp t
        have h4 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        nlinarith
    rw [h1, abs_mul, abs_of_pos (hF0 η), mul_comm]
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) (hF0 η).le
    calc _ ≤ M * GaussianLean.wEnv γ' η * X :=
          mul_le_mul (hdiff η) (Real.exp_le_exp.2 (hdiff1 η)) (Real.exp_pos _).le (mul_nonneg hM (hW _ _))
      _ = _ := by ring
  have hf₀h : 0 < f₀h := r0
  have hm := fun t => mEnv_nonneg (d := d) h t ω
  have hbig : ∀ q x y : ℝ, q ≤ Q → 0 ≤ x → 0 ≤ y → K₁ * q * x * y ≤ (K₁ * K₁ * Q + K₁ * Q) * x * y := fun q x y hq hx hy => by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hx) hy
    have : K₁ * q ≤ K₁ * Q := mul_le_mul_of_nonneg_left hq hK₁.le
    have : 0 ≤ K₁ * K₁ * Q := by positivity
    linarith
  -- the derivative of `F` in `e`
  have hFderiv : ∀ η, ∀ e' ∈ H', HasFDerivAt (fun e => F e η) (F e' η • fderiv ℝ (fun e => ℓ e η) e') e' := fun η e' he' =>
    (hd η e' he').hasFDerivAt.exp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun ℓv k γa hk hγa hdv hbv hv0' => ?_, fun hC2 hb2 => ?_⟩
  · have := mul_pos (lt_of_lt_of_le (inv_pos.2 hK₁) r1) r0
    rwa [div_mul_cancel₀ _ r0.ne'] at this
  · have p0 : 0 < foldSum h (F η₀) ω := by
      have := mul_pos (lt_of_lt_of_le (inv_pos.2 hK₁) r1) r0
      rwa [div_mul_cancel₀ _ r0.ne'] at this
    rw [le_div_iff₀ p0]
    rw [le_div_iff₀ r0] at s1
    rw [div_le_iff₀ r0] at r2
    have hKK : (K₁ * K₁ * Q + K₁ * Q)⁻¹ ≤ (K₁ * K₁)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have : K₁ * K₁ * 1 ≤ K₁ * K₁ * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
      have : 0 ≤ K₁ * Q := by positivity
      linarith
    calc _ ≤ (K₁ * K₁)⁻¹ * (K₁ * foldSum h f₀ ω) := mul_le_mul hKK r2 p0.le (by positivity)
      _ = K₁⁻¹ * foldSum h f₀ ω := by field_simp
      _ ≤ _ := s1
  · have p0 : 0 < foldSum h (F η₀) ω := by
      have := mul_pos (lt_of_lt_of_le (inv_pos.2 hK₁) r1) r0
      rwa [div_mul_cancel₀ _ r0.ne'] at this
    rw [div_le_iff₀ p0]
    rw [div_le_iff₀ r0] at s2
    rw [le_div_iff₀ r0, inv_mul_le_iff₀ hK₁] at r1
    refine s2.trans ((mul_le_mul_of_nonneg_left r1 hK₁.le).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ p0.le
    have : K₁ * K₁ * 1 ≤ K₁ * K₁ * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
    have : 0 ≤ K₁ * Q := by positivity
    linarith
  · -- value difference
    have t0 := (hv0 ℝ (F η₀) 0 0 1 (by norm_num) le_rfl zero_le_one (fun η => by
      rw [pow_zero, mul_one, wEnv_zero_56a, one_mul, one_mul, Real.norm_of_nonneg (hF0 η).le])).1
    have t1 := (hve ℝ (F e) 0 0 1 (by norm_num) le_rfl zero_le_one (fun η => by
      rw [pow_zero, mul_one, wEnv_zero_56a, one_mul, one_mul, Real.norm_of_nonneg (hFe η).le])).1
    rw [foldSum_sub_56a t1 t0]
    have h1 := (hv0 ℝ (fun η => F e η - F η₀ η) 0 γ' (M * X) (by norm_num) hγ' p2 (fun η => by
      rw [pow_zero, mul_one]; exact hFd η)).2
    rw [pow_zero, mul_one] at h1
    exact h1.trans (hbig _ _ _ (by simp only [Q]; linarith) (hm _) hf₀h.le)
  · have h1 := (hve (V →L[ℝ] ℝ) (fun η => fderiv ℝ (fun e => F e η) e) 0 γ' CN (by norm_num) hγ' hCN (fun η => by
      rw [(hFderiv η e he).fderiv, norm_smul, Real.norm_of_nonneg (hFe η).le, pow_zero, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb η e he) (hFe η).le))
    rw [pow_zero, mul_one] at h1
    exact FoldLe_56a.mono h1 (hbig _ _ _ (by simp only [Q]; linarith) (hm _) hf₀h.le)
  · -- mixed derivatives
    have hΛ := fun (η : Fin d → ℝ) => one_le_lamH h η
    have hΛk := fun (η : Fin d → ℝ) => (one_le_pow₀ (hΛ η) : 1 ≤ lamH h η ^ k)
    have hvd : ∀ η, |ℓv e η - ℓv η₀ η| ≤ M * (GaussianLean.wEnv γ' η * GaussianLean.wEnv γa η) := fun η => by
      refine (mv_56a hco (hdv η) (hbv η) hη₀ he).trans ?_
      calc _ ≤ CN * (GaussianLean.wEnv γ' η * GaussianLean.wEnv γa η) * D₀ :=
            mul_le_mul_of_nonneg_left hD (mul_nonneg hCN (mul_nonneg (hW _ _) (hW _ _)))
        _ = _ := by ring
    have hve' : ∀ η, |ℓv e η| ≤ (A + M) * (GaussianLean.wEnv γa η * lamH h η ^ k) := fun η => by
      have h1 := abs_add_le (ℓv e η - ℓv η₀ η) (ℓv η₀ η)
      rw [sub_add_cancel] at h1
      have h2 : M * (GaussianLean.wEnv γ' η * GaussianLean.wEnv γa η) ≤ M * (GaussianLean.wEnv γa η * lamH h η ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((hw1 η).trans (hΛk η)) (hW _ _)
      calc _ ≤ _ := h1
        _ ≤ M * (GaussianLean.wEnv γa η * lamH h η ^ k) + A * GaussianLean.wEnv γa η * lamH h η ^ k :=
            add_le_add ((hvd η).trans h2) (hv0' η)
        _ = _ := by ring
    have hx0 : ∀ η, 0 ≤ GaussianLean.wEnv γa η * lamH h η ^ k * GaussianLean.wEnv γ' η := fun η =>
      mul_nonneg (mul_nonneg (hW _ _) (by linarith [hΛk η])) (hW _ _)
    have fin : ∀ {q : ℝ}, q ≤ Q → K₁ * q * (mEnv h (γa + γ') ω * LambdaBar h (dualLattice h) ω ^ k) * f₀h ≤
        (K₁ * K₁ * Q + K₁ * Q) * (mEnv h γa ω * LambdaBar h (dualLattice h) ω ^ k * mEnv h γ' ω) * f₀h := fun {q} hq => by
      rw [GaussianLean.mEnv_add, mul_right_comm (mEnv h γa ω)]
      exact hbig _ _ _ hq (mul_nonneg (mul_nonneg (hm _)
        (pow_nonneg (by linarith [one_le_LambdaBar h (dualLattice (d := d) h) ω]) _)) (hm _)) hf₀h.le
    constructor
    · have h1 := (hve (V →L[ℝ] ℝ) (fun η => fderiv ℝ (fun e => F e η * ℓv e η) e) k (γa + γ') ((A + M) * CN + CN)
        (by omega) (by linarith) (by positivity) (fun η => by
          have n0 := mix_pt_56a (hd η e he) (hdv η e he) (hbv η e he) (hve' η) (hb η e he)
          refine n0.trans (mul_le_mul_of_nonneg_right ?_ (hFe η).le)
          rw [GaussianLean.wEnv_add]
          have n1 : CN * (GaussianLean.wEnv γ' η * GaussianLean.wEnv γa η) ≤
              CN * (GaussianLean.wEnv γ' η * GaussianLean.wEnv γa η) * lamH h η ^ k :=
            le_mul_of_one_le_right (mul_nonneg hCN (mul_nonneg (hW _ _) (hW _ _))) (hΛk η)
          linarith))
      exact FoldLe_56a.mono h1 (fin (by simp only [Q]; linarith))
    · have t0 := (hv0 ℝ (fun η => F η₀ η * ℓv η₀ η) k γa A (by omega) hγa hA (fun η => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hF0 η), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv0' η) (hF0 η).le)).1
      have t1 := (hve ℝ (fun η => F e η * ℓv e η) k γa (A + M) (by omega) hγa hAM (fun η => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hFe η), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hve' η).trans_eq (by ring)) (hFe η).le)).1
      rw [foldSum_sub_56a (g₁ := fun η => F e η * ℓv e η) (g₂ := fun η => F η₀ η * ℓv η₀ η) t1 t0]
      have h1 := (hv0 ℝ (fun η => F e η * ℓv e η - F η₀ η * ℓv η₀ η) k (γa + γ') (M * X * (A + M) + M) (by omega)
        (by linarith) (by positivity) (fun η => by
          rw [GaussianLean.wEnv_add]
          exact diff_pt_56a (hF0 η) (hFd η) (hve' η) (hvd η) hM (hW _ _) (hW _ _) (hΛk η))).2
      exact h1.trans (fin (by simp only [Q]; linarith))
  · -- second derivative
    have h1 := (hve (V →L[ℝ] V →L[ℝ] ℝ) (fun η => fderiv ℝ (fderiv ℝ (fun e => F e η)) e) 0 γ' (CN + CN * CN)
      (by norm_num) hγ' (by positivity) (fun η => by
        have n0 := second_pt_56a ho (hC2 η) he (hb2 η e he) (hb η e he)
        refine n0.trans (mul_le_mul_of_nonneg_right ?_ (hFe η).le)
        rw [pow_zero, mul_one]
        have b0 : 0 ≤ CN * GaussianLean.wEnv γ' η := mul_nonneg hCN (hW _ _)
        have b1 : CN * GaussianLean.wEnv γ' η * (CN * GaussianLean.wEnv γ' η) ≤ CN * GaussianLean.wEnv γ' η * CN :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hCN (hw1 η)) b0
        linarith))
    rw [pow_zero, mul_one] at h1
    exact FoldLe_56a.mono h1 (hbig _ _ _ (by simp only [Q]; linarith) (hm _) hf₀h.le)

end MLEJets.Bridge
