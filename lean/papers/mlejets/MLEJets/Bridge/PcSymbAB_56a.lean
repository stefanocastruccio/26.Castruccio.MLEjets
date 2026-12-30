import MLEJets.Bridge.PcSymbCore_56a
import MLEJets.Bridge.P3CentRatio

/-!
# `lem:pc-symb`(a)

`foldSum h g ω = ∑_q g(ω + 2πq/h) = g_h(ω)`, `FoldLe_56a h g ω B`: `|g_h(ω)| ≤ B`, the series converging absolutely; `mEnv h γ = m_γ`, `LambdaBar h (dualLattice h) = Λ̄_h`, `centEnv γ h a = M^h_a`
(`|ω|` in the periodic envelopes is the sup norm, equivalent to the Euclidean one). `dirD_56a f x v = ∂_vf(x)`,
`dirD2_56a f x u v = ∂_u∂_vf(x)`. Gradients in `ω` are derivatives at every `ω ∈ ℝ^d`, with the operator norm.

* `pc_symb_a_56a`: known smoothness, Assumptions A–B (`AssAB_56a`);

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {p q d : ℕ}

/-- `∂_vf(x)`. -/
def dirD_56a {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W → ℝ) (x v : W) : ℝ := deriv (fun t : ℝ => f (x + t • v)) 0

/-- `∂_u∂_vf(x)`. -/
def dirD2_56a {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W → ℝ) (x u v : W) : ℝ :=
  deriv (fun t : ℝ => dirD_56a f (x + t • u) v) 0

section Calc

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma line_tendsto_56a (x v : W) : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  have : Continuous fun t : ℝ => x + t • v := by fun_prop
  simpa using this.tendsto 0

lemma dirD_eq_56a {f : W → ℝ} {x : W} (hf : DifferentiableAt ℝ f x) (v : W) : dirD_56a f x v = fderiv ℝ f x v := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).deriv

lemma dirD_hasDerivAt_56a {f : W → ℝ} {x : W} (hf : DifferentiableAt ℝ f x) (v : W) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (dirD_56a f x v) 0 := by
  rw [dirD_eq_56a hf]
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- `∂_ve^ℓ = e^ℓ∂_vℓ`. -/
lemma dirD_exp_56a {ℓ : W → ℝ} {x : W} (hℓ : DifferentiableAt ℝ ℓ x) (v : W) :
    dirD_56a (fun y => Real.exp (ℓ y)) x v = Real.exp (ℓ x) * dirD_56a ℓ x v := by
  have h1 := (dirD_hasDerivAt_56a hℓ v).exp.deriv
  simp only [zero_smul, add_zero] at h1
  exact h1

/-- `∂_u∂_ve^ℓ = e^ℓ(∂_u∂_vℓ + ∂_uℓ∂_vℓ)`. -/
lemma dirD2_exp_56a {ℓ : W → ℝ} {U : Set W} (hU : IsOpen U) (hℓ : ContDiffOn ℝ 2 ℓ U) {x : W} (hx : x ∈ U) (u v : W) :
    dirD2_56a (fun y => Real.exp (ℓ y)) x u v =
      Real.exp (ℓ x) * (dirD2_56a ℓ x u v + dirD_56a ℓ x u * dirD_56a ℓ x v) := by
  have hd : ∀ y ∈ U, DifferentiableAt ℝ ℓ y := fun y hy =>
    (hℓ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have h1 : (fun t : ℝ => dirD_56a (fun y => Real.exp (ℓ y)) (x + t • u) v) =ᶠ[𝓝 0]
      fun t => Real.exp (ℓ (x + t • u)) * dirD_56a ℓ (x + t • u) v :=
    ((line_tendsto_56a x u).eventually (hU.mem_nhds hx)).mono fun t ht => dirD_exp_56a (hd _ ht) v
  have h2 : DifferentiableAt ℝ (fun y => dirD_56a ℓ y v) x := by
    have h3 : (fun y => dirD_56a ℓ y v) =ᶠ[𝓝 x] fun y => fderiv ℝ ℓ y v :=
      (hU.mem_nhds hx |> fun h => Filter.eventually_of_mem h fun y hy => dirD_eq_56a (hd y hy) v)
    have hc := ((hℓ.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hc.clm_apply (differentiableAt_const v)).congr_of_eventuallyEq h3
  unfold dirD2_56a
  rw [h1.deriv_eq]
  have h4 := ((dirD_hasDerivAt_56a (hd x hx) u).exp).mul (dirD_hasDerivAt_56a h2 u)
  have h5 := h4.deriv
  simp only [zero_smul, add_zero] at h5
  refine Eq.trans (by rfl) (h5.trans ?_)
  show _ = Real.exp (ℓ x) * (dirD_56a (fun y => dirD_56a ℓ y v) x u + _)
  ring

end Calc

lemma wEnv_zero_56a (η : Fin d → ℝ) : GaussianLean.wEnv 0 η = 1 := by simp [GaussianLean.wEnv]
lemma mEnv_zero_56a (h : ℝ) (η : Fin d → ℝ) : mEnv h 0 η = 1 := by simp [mEnv]

/-- Two-sided bounds in the Euclidean norm give them in the sup norm. -/
lemma sup_bounds_56a {f : (Fin d → ℝ) → ℝ} {c C s : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hb : ∀ ω, c * (1 + Partials19b.eNorm ω) ^ (-s) ≤ f ω ∧ f ω ≤ C * (1 + Partials19b.eNorm ω) ^ (-s)) (ω : Fin d → ℝ) :
    c * (√d + 1) ^ (-s) * (1 + ‖ω‖) ^ (-s) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-s) := by
  have hd : 0 < √(d : ℝ) + 1 := by positivity
  refine ⟨le_trans ?_ (hb ω).1, (hb ω).2.trans ?_⟩
  · have h1 : 1 + Partials19b.eNorm ω ≤ (√d + 1) * (1 + ‖ω‖) := by
      nlinarith [eNorm_le_sqrt_mul_norm ω, Real.sqrt_nonneg (d : ℝ), norm_nonneg ω]
    have h2 := Real.rpow_le_rpow_of_nonpos (by linarith [eNorm_nonneg ω]) h1 (by linarith : -s ≤ 0)
    rw [Real.mul_rpow hd.le (by positivity)] at h2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hc.le
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_eNorm ω])
      (by linarith)) hC

/-! ### (a) known smoothness -/

/-- **Assumptions A–B** of `supp/part3.tex` on `Θ'`, orders `γ_j`, `w_j = w_{γ_j}`; `∂_jf_θ(ω) = dirD (θ ↦ f_θ(ω)) θ e_j`. -/
structure AssAB_56a (Θ' : Set (P3Vec q)) (f : P3Vec q → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ) (c C β : ℝ) : Prop where
  c_pos : 0 < c
  decay : (d : ℝ) < 2 * β
  even : ∀ θ ∈ Θ', ∀ ω, f θ (-ω) = f θ ω
  bounds : ∀ θ ∈ Θ', ∀ ω, c * (1 + Partials19b.eNorm ω) ^ (-(2 * β)) ≤ f θ ω ∧ f θ ω ≤ C * (1 + Partials19b.eNorm ω) ^ (-(2 * β))
  order : ∀ j, 0 ≤ γ j ∧ γ j ≤ d / 2
  smooth : ∀ ω, ContDiffOn ℝ 2 (fun θ => f θ ω) Θ'
  /-- (B1) -/
  b1 : ∀ θ ∈ Θ', ∀ ω j, |dirD_56a (fun θ => f θ ω) θ (EuclideanSpace.single j 1)| ≤ C * Partials19b.wEnv (γ j) ω * f θ ω
  b1' : ∀ θ ∈ Θ', ∀ ω j k, |dirD2_56a (fun θ => f θ ω) θ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)| ≤
    C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv (γ k) ω) * f θ ω
  /-- (B2) -/
  c1 : ∀ θ ∈ Θ', ContDiff ℝ 1 (f θ) ∧ ∀ j, ContDiff ℝ 1 fun ω => dirD_56a (fun θ => f θ ω) θ (EuclideanSpace.single j 1)
  b2 : ∀ θ ∈ Θ', ∀ ω, gradNorm (f θ) ω ≤ C * Partials19b.wEnv 1 ω * f θ ω
  b2' : ∀ θ ∈ Θ', ∀ ω j, gradNorm (fun ω => dirD_56a (fun θ => f θ ω) θ (EuclideanSpace.single j 1)) ω ≤
    C * (Partials19b.wEnv (γ j) ω * Partials19b.wEnv 1 ω) * f θ ω

theorem AssAB_56a.C_pos {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') : 0 < C := by
  have h1 := (H.bounds θ hθ 0).1.trans (H.bounds θ hθ 0).2
  have h2 : 0 < (1 + Partials19b.eNorm (0 : Fin d → ℝ)) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by linarith [eNorm_nonneg (0 : Fin d → ℝ)]) _
  exact H.c_pos.trans_le (le_of_mul_le_mul_right h1 h2)

/-- Any two densities of `Θ'` are comparable: the base hypotheses with `e = 0`. -/
theorem AssAB_56a.near {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) {θ θ' : P3Vec q} (hθ : θ ∈ Θ') (hθ' : θ' ∈ Θ') {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    NearBase_56a (f θ') (f θ) (c * (√d + 1) ^ (-(2 * β))) C (2 * β) (Real.log (C / c)) 0 h 0 := by
  have hC := H.C_pos hθ
  have hc := H.c_pos
  have hs : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans H.decay.le
  have hsup := sup_bounds_56a hc hC.le hs (H.bounds θ' hθ')
  have hw : ∀ ω : Fin d → ℝ, 0 < (1 + Partials19b.eNorm ω) ^ (-(2 * β)) := fun ω =>
    Real.rpow_pos_of_pos (by linarith [eNorm_nonneg ω]) _
  have hpos : ∀ t ∈ Θ', ∀ ω, 0 < f t ω := fun t ht ω => (mul_pos hc (hw ω)).trans_le (H.bounds t ht ω).1
  refine ⟨hh, hh1, le_rfl, by simp, fun η => (hsup η).1, fun η => (hsup η).2, hpos θ hθ, fun η => ?_⟩
  rw [zero_mul, add_zero, abs_le]
  have h1 := H.bounds θ hθ η
  have h2 := H.bounds θ' hθ' η
  have p1 := hpos θ hθ η
  have p2 := hpos θ' hθ' η
  constructor
  · rw [neg_le, ← Real.log_inv, inv_div]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ p1 hc]
    calc f θ' η * c ≤ C * (1 + Partials19b.eNorm η) ^ (-(2 * β)) * c := mul_le_mul_of_nonneg_right h2.2 hc.le
      _ = C * (c * (1 + Partials19b.eNorm η) ^ (-(2 * β))) := by ring
      _ ≤ C * f θ η := mul_le_mul_of_nonneg_left h1.1 hC.le
  · refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ p2 hc]
    calc f θ η * c ≤ C * (1 + Partials19b.eNorm η) ^ (-(2 * β)) * c := mul_le_mul_of_nonneg_right h1.2 hc.le
      _ = C * (c * (1 + Partials19b.eNorm η) ^ (-(2 * β))) := by ring
      _ ≤ C * f θ' η := mul_le_mul_of_nonneg_left h2.1 hC.le

/-- **`lem:pc-symb`(a)**, uniformly in `θ, θ' ∈ Θ'`, `0 < h ≤ 1`, `ω ∈ ℝ^d`. -/
theorem pc_symb_a_56a {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ θ ∈ Θ', ∀ θ' ∈ Θ', ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω : Fin d → ℝ,
      (0 < foldSum h (f θ') ω ∧ C'⁻¹ ≤ foldSum h (f θ) ω / foldSum h (f θ') ω ∧
        foldSum h (f θ) ω / foldSum h (f θ') ω ≤ C') ∧
      (∀ j, FoldLe_56a h (fun η => dirD_56a (fun θ => f θ η) θ (EuclideanSpace.single j 1)) ω
        (C' * mEnv h (γ j) ω * foldSum h (f θ') ω)) ∧
      (∀ j k, FoldLe_56a h (fun η => dirD2_56a (fun θ => f θ η) θ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) ω
        (C' * (mEnv h (γ j) ω * mEnv h (γ k) ω) * foldSum h (f θ') ω)) ∧
      (∀ j, ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (foldSum h (fun η => dirD_56a (fun θ => f θ η) θ (EuclideanSpace.single j 1))) D ω ∧
        ‖D‖ ≤ C' * (mEnv h (γ j) ω * mEnv h 1 ω) * foldSum h (f θ') ω) ∧
      ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h (f θ)) D ω ∧ ‖D‖ ≤ C' * mEnv h 1 ω * foldSum h (f θ') ω := by
  rcases Θ'.eq_empty_or_nonempty with rfl | ⟨θ₁, hθ₁⟩
  · exact ⟨1, one_pos, fun θ hθ => absurd hθ (notMem_empty _)⟩
  have hC := H.C_pos hθ₁
  have hc := H.c_pos
  obtain ⟨C₁, e₀, hC₁, he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := Real.log (C / c)) (K := 0)
    (by positivity : 0 < c * (√d + 1) ^ (-(2 * β))) hC.le H.decay le_rfl
  have hsd := Real.sqrt_nonneg (d : ℝ)
  set A := C + √d * C
  have hA : 0 ≤ A := by positivity
  have hCA : C ≤ A := by simp only [A]; nlinarith
  have hdA : √d * C ≤ A := by simp only [A]; linarith
  refine ⟨C₁ * A + C₁, by positivity, fun θ hθ θ' hθ' h hh hh1 ω => ?_⟩
  have hnear := H.near hθ hθ' hh hh1
  obtain ⟨⟨r0, r1, r2⟩, hv, hg⟩ := hcore _ _ h 0 hnear he₀.le ω
  have hF := hnear.pos
  have hw := fun (t : ℝ) (η : Fin d → ℝ) => Partials19b.wEnv_nonneg t η
  have hW := fun (t : ℝ) (η : Fin d → ℝ) => GaussianLean.wEnv_nonneg t η
  have hle := fun j η => wEnvE_le_wEnv (d := d) (H.order j).1 η
  have hle1 := fun η => wEnvE_le_wEnv (d := d) zero_le_one η
  have hbig : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → C₁ * A * x * y ≤ (C₁ * A + C₁) * x * y := fun x y hx hy =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx) hy
  have hm := fun t => mEnv_nonneg (d := d) h t ω
  have hbd1 : ∀ j η, |dirD_56a (fun θ => f θ η) θ (EuclideanSpace.single j 1)| ≤
      A * GaussianLean.wEnv (γ j) η * lamH h η ^ 0 * f θ η := fun j η => by
    rw [pow_zero, mul_one]
    refine (H.b1 θ hθ η j).trans (mul_le_mul_of_nonneg_right ?_ (hF η).le)
    exact mul_le_mul hCA (hle j η) (hw _ _) hA
  have hdF : ∀ {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ 1 g → ∀ η, HasFDerivAt g (fderiv ℝ g η) η := fun hg η =>
    (hg.differentiable one_ne_zero η).hasFDerivAt
  refine ⟨⟨r0, ?_, ?_⟩, fun j => ?_, fun j k => ?_, fun j => ?_, ?_⟩
  · exact (inv_anti₀ hC₁ (by nlinarith)).trans r1
  · exact r2.trans (by nlinarith)
  · have h1 := (hv ℝ (fun η => dirD_56a (fun θ => f θ η) θ (EuclideanSpace.single j 1)) 0 (γ j) A (by norm_num)
      (H.order j).1 hA (hbd1 j))
    refine FoldLe_56a.mono h1 ?_
    rw [pow_zero, mul_one]
    exact hbig _ _ (hm _) r0.le
  · have h1 := (hv ℝ (fun η => dirD2_56a (fun θ => f θ η) θ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) 0
      (γ j + γ k) A (by norm_num) (add_nonneg (H.order j).1 (H.order k).1) hA (fun η => by
        rw [pow_zero, mul_one, GaussianLean.wEnv_add]
        refine (H.b1' θ hθ η j k).trans (mul_le_mul_of_nonneg_right ?_ (hF η).le)
        exact mul_le_mul hCA (mul_le_mul (hle j η) (hle k η) (hw _ _) (hW _ _)) (mul_nonneg (hw _ _) (hw _ _)) hA))
    refine FoldLe_56a.mono h1 ?_
    rw [pow_zero, mul_one, GaussianLean.mEnv_add]
    exact hbig _ _ (mul_nonneg (hm _) (hm _)) r0.le
  · obtain ⟨D, hD, hDb⟩ := hg _ _ 0 (γ j) A (by norm_num) (H.order j).1 hA (hdF ((H.c1 θ hθ).2 j)) (hbd1 j) (fun η => by
      rw [pow_zero, mul_one]
      refine (norm_fderiv_le_sqrt_mul_gradNorm (((H.c1 θ hθ).2 j).differentiable one_ne_zero η)).trans ?_
      refine (mul_le_mul_of_nonneg_left (H.b2' θ hθ η j) hsd).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hF η).le
      exact mul_le_mul hdA (mul_le_mul (hle j η) (hle1 η) (hw _ _) (hW _ _)) (mul_nonneg (hw _ _) (hw _ _)) hA)
    refine ⟨D, hD, hDb.trans ?_⟩
    rw [pow_zero, mul_one]
    exact hbig _ _ (mul_nonneg (hm _) (hm _)) r0.le
  · obtain ⟨D, hD, hDb⟩ := hg _ _ 0 0 (A + 1) (by norm_num) le_rfl (by linarith) (hdF (H.c1 θ hθ).1) (fun η => by
      rw [pow_zero, mul_one, wEnv_zero_56a, mul_one, abs_of_pos (hF η)]
      nlinarith [hF η]) (fun η => by
      rw [pow_zero, mul_one, wEnv_zero_56a, one_mul]
      refine (norm_fderiv_le_sqrt_mul_gradNorm ((H.c1 θ hθ).1.differentiable one_ne_zero η)).trans ?_
      refine (mul_le_mul_of_nonneg_left (H.b2 θ hθ η) hsd).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hF η).le
      exact mul_le_mul (by linarith) (hle1 η) (hw _ _) (by linarith))
    refine ⟨D, hD, hDb.trans (le_of_eq ?_)⟩
    rw [pow_zero, mul_one, mEnv_zero_56a]
    ring

end MLEJets.Bridge
