import MLEJets.Bridge.NuisFold_58a

/-!
# `lem:pc-nuis`: differentiation of `(u,η) ↦ f_{u,η,h}(ω)` at one stage (58a)

* `first_58a`: on `S × H'` (both open) the folded density is differentiable in `(u,η)`, termwise;
* `slice_58a`: for a fixed `η`, the partial gradients `∂_uf_h`, `∂_ηf_h` are differentiable in `u`, termwise;
* `second_58a`: for `K ⊆ H` convex (any), `f_h` is `C²` in `(u,η)` within `S × K`, termwise.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {q r d : ℕ}

/-- Power decay of order `> d`. -/
def Dec_58a (F : (Fin d → ℝ) → ℝ) : Prop := ∃ C b : ℝ, (d : ℝ) < b ∧ ∀ ξ, F ξ ≤ C * (1 + ‖ξ‖) ^ (-b)

theorem dec_of_near_58a {f₀ F : (Fin d → ℝ) → ℝ} {c C s C₀ K h ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hN : NearBase_56a f₀ F c C s C₀ K h ε)
    (hε : ε ≤ (s - d) / 2) (hs : (d : ℝ) < s) : Dec_58a F := by
  obtain ⟨B, hB, hdom⟩ := lam_dom_56a (d := d) (s := s) (ε := 1) (e := ε) hN.h_pos hN.h_le one_pos hN.e_nonneg 0
  refine ⟨C * Real.exp C₀ * B, s - ε, by linarith, fun ξ => ?_⟩
  have hf : 0 < f₀ ξ := lt_of_lt_of_le (by positivity) (hN.lo ξ)
  have h1 := (le_abs_self _).trans (hN.ratio ξ)
  rw [Real.log_le_iff_le_exp (div_pos (hN.pos ξ) hf), div_le_iff₀ hf, Real.exp_add] at h1
  have h2 := hdom ξ
  rw [pow_zero, one_mul, show s - ((0 : ℕ) * (1 : ℝ) + ε) = s - ε by push_cast; ring] at h2
  calc F ξ ≤ Real.exp C₀ * Real.exp (ε * lamH h ξ) * f₀ ξ := h1
    _ ≤ Real.exp C₀ * Real.exp (ε * lamH h ξ) * (C * (1 + ‖ξ‖) ^ (-s)) := mul_le_mul_of_nonneg_left (hN.hi ξ) (by positivity)
    _ = C * Real.exp C₀ * (Real.exp (ε * lamH h ξ) * (1 + ‖ξ‖) ^ (-s)) := by ring
    _ ≤ C * Real.exp C₀ * (B * (1 + ‖ξ‖) ^ (-(s - ε))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

variable {ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : Set (Fin q → ℝ)} {H H' : Set (P3Vec r)}
  {η₀ : P3Vec r} {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : Fin q → ℝ} {A h : ℝ}

/-- The folded density as a function of `(u,η)`. -/
abbrev Fz_58a (ℓ : (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (h : ℝ) (ω : Fin d → ℝ) : (Fin q → ℝ) × P3Vec r → ℝ :=
  fun z => foldSum h (fun ξ => Real.exp (ℓ z.1 z.2 ξ)) ω

theorem NuisStage_58a.first_58a (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) {u₀ : Fin q → ℝ} (hu₀ : u₀ ∈ S) {e₀ : P3Vec r} (he₀ : e₀ ∈ H')
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u₀ e₀ ξ))) (ω : Fin d → ℝ) :
    ∃ ρ > 0, Metric.ball ((u₀, e₀) : (Fin q → ℝ) × P3Vec r) ρ ⊆ S ×ˢ H' ∧ ∀ z ∈ Metric.ball ((u₀, e₀) : (Fin q → ℝ) × P3Vec r) ρ,
      Summable (fun i => fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z) ∧ HasFDerivAt (Fz_58a ℓ h ω) (∑' q, fderiv ℝ (fz_58a ℓ (al_58a h ω q)) z) z := by
  obtain ⟨C, b, hb, hC⟩ := hdec
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 T.O_open (u₀, e₀) ⟨hu₀, he₀⟩
  have hA := T.A_nonneg
  have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => T.δ_nonneg a
  set D₀ := ‖e₀ - η₀‖ + ρ
  have hD₀ : 0 ≤ D₀ := by positivity
  have hD : ∀ z ∈ Metric.ball ((u₀, e₀) : (Fin q → ℝ) × P3Vec r) ρ, ‖z.2 - η₀‖ ≤ D₀ := fun z hz => by
    have h1 : ‖z.2 - e₀‖ ≤ ‖z - (u₀, e₀)‖ := norm_snd_le (z - (u₀, e₀))
    have h2 := mem_ball_iff_norm.1 hz
    have h3 : z.2 - η₀ = (z.2 - e₀) + (e₀ - η₀) := by abel
    rw [h3]; refine (norm_add_le _ _).trans ?_; simp only [D₀]; linarith
  obtain ⟨ρ', hρ', hF⟩ := fold_exp_first_58a (V := (Fin q → ℝ) × P3Vec r) (convex_ball (u₀, e₀) ρ) (ℓ := fun z ξ => ℓ z.1 z.2 ξ)
    (A := A * (1 + D₀) * (∑ a, δ a) + A) T.h_pos T.h_le (by positivity) hb (Metric.mem_ball_self hρ) hC
    (fun z hz ξ => T.diff (hsub hz).1 (hsub hz).2 ξ) (fun z hz ξ => T.norm1 (hsub hz).1 (hsub hz).2 hD₀ (hD z hz) ξ) ω
  have hss : Metric.ball ((u₀, e₀) : (Fin q → ℝ) × P3Vec r) (min ρ ρ') ⊆ Metric.ball (u₀, e₀) ρ ∩ Metric.ball (u₀, e₀) ρ' := fun z hz =>
    ⟨Metric.ball_subset_ball (min_le_left _ _) hz, Metric.ball_subset_ball (min_le_right _ _) hz⟩
  refine ⟨min ρ ρ', lt_min hρ hρ', fun z hz => hsub (hss hz).1, fun z hz => ?_⟩
  exact ⟨(hF z (hss hz)).1, (hF z (hss hz)).2.hasFDerivAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hss)⟩

/-- Restriction along `j`. -/
def resJ_58a {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (j : Y →L[ℝ] (Fin q → ℝ) × P3Vec r) :
    (((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ Y ((Fin q → ℝ) × P3Vec r) ℝ).flip j

@[simp] lemma resJ_apply_58a {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (j : Y →L[ℝ] (Fin q → ℝ) × P3Vec r)
    (D : ((Fin q → ℝ) × P3Vec r) →L[ℝ] ℝ) (y : Y) : resJ_58a j D y = D (j y) := rfl

lemma tsum_at_58a {ι X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s : Set X} (hs : Convex ℝ s) {x₀ : X} (hx₀ : x₀ ∈ s) (hn : s ∈ 𝓝 x₀) {G : ι → X → W} {G' : ι → X → X →L[ℝ] W} {u : ι → ℝ}
    (hu : Summable u) (hd : ∀ i, ∀ t ∈ s, HasFDerivAt (G i) (G' i t) t) (h0 : ∀ i, ∀ t ∈ s, ‖G i t‖ ≤ u i)
    (h1 : ∀ i, ∀ t ∈ s, ‖G' i t‖ ≤ u i) :
    ∃ L' : X →L[ℝ] W, HasFDerivAt (fun t => ∑' i, G i t) L' x₀ ∧ ∀ v, Summable (fun i => G' i x₀ v) ∧ L' v = ∑' i, G' i x₀ v :=
  ⟨_, (hasFDerivWithinAt_tsum_57a hs hu (fun i t ht => (hd i t ht).hasFDerivWithinAt) h0 h1 hx₀).hasFDerivAt hn, fun v =>
    ⟨(ContinuousLinearMap.apply ℝ W v).summable (Summable.of_norm_bounded hu fun i => h1 i x₀ hx₀),
      ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ W v) (Summable.of_norm_bounded hu fun i => h1 i x₀ hx₀)⟩⟩

set_option maxHeartbeats 1600000 in
theorem NuisStage_58a.slice_58a (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : Y →L[ℝ] (Fin q → ℝ) × P3Vec r) (hj : ∀ y, ‖j y‖ ≤ ‖y‖) {u₀ : Fin q → ℝ} (hu₀ : u₀ ∈ S) {e₀ : P3Vec r} (he₀ : e₀ ∈ H')
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u₀ e₀ ξ))) {B : ℝ} (hB : 0 ≤ B)
    (hjb : ∀ t ∈ S, ∀ ξ a y, |fderiv ℝ (fderiv ℝ (lz_58a ℓ ξ)) (t, e₀) (eA_58a r a) (j y)| ≤ B * lamH h ξ ^ 2 * ‖y‖) (ω : Fin d → ℝ) :
    ∃ L' : (Fin q → ℝ) →L[ℝ] Y →L[ℝ] ℝ,
      HasFDerivAt (fun t => ∑' q, resJ_58a j (fderiv ℝ (fz_58a ℓ (al_58a h ω q)) (t, e₀))) L' u₀ ∧
      ∀ a, Summable (fun i => resJ_58a j (fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u₀, e₀) (eA_58a r a))) ∧
        L' (Pi.single a 1) = ∑' q, resJ_58a j (fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω q))) (u₀, e₀) (eA_58a r a)) := by
  obtain ⟨C, b, hb, hC⟩ := hdec
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 T.S_open u₀ hu₀
  have hA := T.A_nonneg
  have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => T.δ_nonneg a
  set B1 := A * (1 + ‖e₀ - η₀‖) * (∑ a, δ a) + A
  have hB1 : 0 ≤ B1 := by positivity
  have hinl : ∀ t : Fin q → ℝ, HasFDerivAt (fun t : Fin q → ℝ => ((t, e₀) : (Fin q → ℝ) × P3Vec r)) (ContinuousLinearMap.inl ℝ _ _) t :=
    fun t => (hasFDerivAt_id t).prodMk (hasFDerivAt_const e₀ t)
  have hn1 : ∀ t ∈ S, ∀ ξ, ‖fderiv ℝ (lz_58a ℓ ξ) (t, e₀)‖ ≤ B1 * lamH h ξ := fun t ht ξ =>
    T.norm1 ht he₀ (norm_nonneg _) le_rfl ξ
  have hd1 : ∀ t ∈ S, ∀ ξ, HasFDerivAt (fun t => ℓ t e₀ ξ) ((fderiv ℝ (lz_58a ℓ ξ) (t, e₀)).comp (ContinuousLinearMap.inl ℝ _ _)) t :=
    fun t ht ξ => HasFDerivAt.comp (g := lz_58a ℓ ξ) t (T.diff ht he₀ ξ).hasFDerivAt (hinl t)
  have hball : Metric.ball u₀ ρ ⊆ S := hsub
  obtain ⟨ρ', hρ', v, hv, hdom⟩ := fold_exp_dom_58a (convex_ball u₀ ρ) (ℓ := fun t ξ => ℓ t e₀ ξ) (A := B1) T.h_pos T.h_le hB1 hb
    (Metric.mem_ball_self hρ) hC (fun t ht ξ => (hd1 t (hball ht) ξ).differentiableAt) (fun t ht ξ => by
      rw [(hd1 t (hball ht) ξ).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB1 (by linarith [one_le_lamH h ξ])) fun w => ?_
      have hw : ‖((w, 0) : (Fin q → ℝ) × P3Vec r)‖ ≤ ‖w‖ := by simp [Prod.norm_def]
      exact ((fderiv ℝ (lz_58a ℓ ξ) (t, e₀)).le_opNorm (w, 0)).trans (mul_le_mul (hn1 t (hball ht) ξ) hw (norm_nonneg _)
        (mul_nonneg hB1 (by linarith [one_le_lamH h ξ])))) ω
  set s := Metric.ball u₀ ρ ∩ Metric.ball u₀ ρ'
  have hz₀ : u₀ ∈ s := ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ'⟩
  set G : (Fin d → ℤ) → (Fin q → ℝ) → Y →L[ℝ] ℝ := fun q t => resJ_58a j (fderiv ℝ (fz_58a ℓ (al_58a h ω q)) (t, e₀))
  set G' : (Fin d → ℤ) → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] Y →L[ℝ] ℝ := fun q t =>
    (resJ_58a j).comp ((fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω q))) (t, e₀)).comp (ContinuousLinearMap.inl ℝ _ _))
  have hfd : ∀ t ∈ S, ∀ ξ, DifferentiableAt ℝ (fderiv ℝ (fz_58a ℓ ξ)) (t, e₀) := fun t ht ξ =>
    ((((T.c2 ξ).exp).contDiffAt (T.O_open.mem_nhds ⟨ht, he₀⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hGd : ∀ q, ∀ t ∈ s, HasFDerivAt (G q) (G' q t) t := fun q t ht =>
    (resJ_58a j).hasFDerivAt.comp t ((hfd t (hball ht.1) _).hasFDerivAt.comp t (hinl t))
  have hΛ := fun ξ : Fin d → ℝ => one_le_lamH h ξ
  have hval : ∀ q, ∀ t ∈ s, ∀ x : ℝ, 0 ≤ x → x * lamH h (al_58a h ω q) ^ 2 * Real.exp (ℓ t e₀ (al_58a h ω q)) ≤ x * v q := fun q t ht x hx => by
    have := mul_le_mul_of_nonneg_left (hdom q t ht) hx
    calc _ = x * (Real.exp (ℓ t e₀ (al_58a h ω q)) * lamH h (al_58a h ω q) ^ 2) := by ring
      _ ≤ _ := this
  have hv0 : ∀ q, 0 ≤ v q := fun q => le_trans (by have := hΛ (al_58a h ω q); positivity) (hdom q u₀ hz₀)
  have hG0 : ∀ i, ∀ t ∈ s, ‖G i t‖ ≤ B1 * v i := fun i t ht => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB1 (hv0 i)) fun y => ?_
    show ‖fderiv ℝ (fz_58a ℓ (al_58a h ω i)) (t, e₀) (j y)‖ ≤ _
    rw [exp_first_58a (T.diff (hball ht.1) he₀ _), Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := (fderiv ℝ (lz_58a ℓ (al_58a h ω i)) (t, e₀)).le_opNorm (j y)
    have h2 := h1.trans (mul_le_mul (hn1 t (hball ht.1) _) (hj y) (norm_nonneg _) (mul_nonneg hB1 (by linarith [hΛ (al_58a h ω i)])))
    have h3 : B1 * lamH h (al_58a h ω i) * ‖y‖ ≤ B1 * lamH h (al_58a h ω i) ^ 2 * ‖y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [hΛ (al_58a h ω i)]) hB1) (norm_nonneg _)
    calc _ ≤ Real.exp (ℓ t e₀ (al_58a h ω i)) * (B1 * lamH h (al_58a h ω i) ^ 2 * ‖y‖) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
      _ = (B1 * lamH h (al_58a h ω i) ^ 2 * Real.exp (ℓ t e₀ (al_58a h ω i))) * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hval i t ht B1 hB1) (norm_nonneg _)
  have hG1 : ∀ i, ∀ t ∈ s, ‖G' i t‖ ≤ (∑ _a : Fin q, (B + B1 * B1)) * v i := fun i t ht => by
    refine (clm_norm_le_sum_58a _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (hv0 i)) fun y => ?_
    show ‖fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (t, e₀) (eA_58a r a) (j y)‖ ≤ _
    rw [exp_second_58a T.O_open (T.c2 _) ⟨hball ht.1, he₀⟩, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hl := hΛ (al_58a h ω i)
    have h0 : 0 ≤ B1 * lamH h (al_58a h ω i) := mul_nonneg hB1 (by linarith)
    have hea : ‖eA_58a r a‖ ≤ 1 := by
      have h1 : ‖(Pi.single a (1 : ℝ) : Fin q → ℝ)‖ ≤ 1 := by rw [Pi.norm_single]; simp
      simpa [Prod.norm_def, eA_58a] using h1
    have h1 := ((fderiv ℝ (lz_58a ℓ (al_58a h ω i)) (t, e₀)).le_opNorm (j y)).trans
      (mul_le_mul (hn1 t (hball ht.1) _) (hj y) (norm_nonneg _) h0)
    have h2 := ((fderiv ℝ (lz_58a ℓ (al_58a h ω i)) (t, e₀)).le_opNorm (eA_58a r a)).trans
      (mul_le_mul (hn1 t (hball ht.1) _) hea (norm_nonneg _) h0)
    rw [Real.norm_eq_abs] at h1 h2
    have h3 := mul_le_mul h2 h1 (abs_nonneg _) (by linarith)
    rw [← abs_mul] at h3
    have h4 := (abs_add_le _ _).trans (add_le_add (hjb t (hball ht.1) (al_58a h ω i) a y) h3)
    calc _ ≤ Real.exp (ℓ t e₀ (al_58a h ω i)) * _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = ((B + B1 * B1) * lamH h (al_58a h ω i) ^ 2 * Real.exp (ℓ t e₀ (al_58a h ω i))) * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hval i t ht (B + B1 * B1) (by positivity)) (norm_nonneg _)
  set Q := B1 + ∑ _a : Fin q, (B + B1 * B1)
  have hs0 : 0 ≤ ∑ _a : Fin q, (B + B1 * B1) := by positivity
  have hQ1 : ∀ i, ∀ t ∈ s, ‖G' i t‖ ≤ Q * v i := fun i t ht =>
    (hG1 i t ht).trans (mul_le_mul_of_nonneg_right (by simp only [Q]; linarith) (hv0 i))
  obtain ⟨L', hL', hval'⟩ := tsum_at_58a (W := Y →L[ℝ] ℝ) (G := G) (G' := G') ((convex_ball u₀ ρ).inter (convex_ball u₀ ρ')) hz₀
    (Filter.inter_mem (Metric.ball_mem_nhds _ hρ) (Metric.ball_mem_nhds _ hρ')) (hv.mul_left Q) hGd
    (fun i t ht => (hG0 i t ht).trans (mul_le_mul_of_nonneg_right (by simp only [Q]; linarith) (hv0 i))) hQ1
  exact ⟨L', hL', fun a => hval' _⟩

set_option maxHeartbeats 1600000 in
/-- `C²` in `(u,η)` within `S × K`, `K ⊆ H` any convex set, and the derivative of the gradient. -/
theorem NuisStage_58a.second_58a (T : NuisStage_58a ℓ S H H' η₀ g k γ' δ A h) (h5 : NuisSecond_58a ℓ S H' γ' A) {K : Set (P3Vec r)}
    (hK : Convex ℝ K) (hKH : K ⊆ H) {u₀ : Fin q → ℝ} (hu₀ : u₀ ∈ S) {e₀ : P3Vec r} (he₀ : e₀ ∈ K)
    (hdec : Dec_58a (fun ξ => Real.exp (ℓ u₀ e₀ ξ))) (ω : Fin d → ℝ) :
    ContDiffWithinAt ℝ 2 (Fz_58a ℓ h ω) (S ×ˢ K) (u₀, e₀) ∧
    HasFDerivWithinAt (fun z => ∑' i, fderiv ℝ (fz_58a ℓ (al_58a h ω i)) z)
      (∑' i, fderiv ℝ (fderiv ℝ (fz_58a ℓ (al_58a h ω i))) (u₀, e₀)) (S ×ˢ K) (u₀, e₀) := by
  have heH' := T.H_sub (hKH he₀)
  obtain ⟨ρ₁, hρ₁, hsub, hF1⟩ := T.first_58a hu₀ heH' hdec ω
  obtain ⟨C, b, hb, hC⟩ := hdec
  have hA := T.A_nonneg
  have hsd : 0 ≤ ∑ a, δ a := Finset.sum_nonneg fun a _ => T.δ_nonneg a
  set D₀ := ‖e₀ - η₀‖ + ρ₁
  have hD₀ : 0 ≤ D₀ := by positivity
  set s : Set ((Fin q → ℝ) × P3Vec r) := (Set.univ ×ˢ K) ∩ Metric.ball (u₀, e₀) ρ₁
  have hs : Convex ℝ s := (convex_univ.prod hK).inter (convex_ball _ _)
  have hz₀ : (u₀, e₀) ∈ s := ⟨⟨Set.mem_univ _, he₀⟩, Metric.mem_ball_self hρ₁⟩
  have hsO : s ⊆ S ×ˢ H' := fun z hz => hsub hz.2
  have hD : ∀ z ∈ s, ‖z.2 - η₀‖ ≤ D₀ := fun z hz => by
    have h1 : ‖z.2 - e₀‖ ≤ ‖z - (u₀, e₀)‖ := norm_snd_le (z - (u₀, e₀))
    have h2 := mem_ball_iff_norm.1 hz.2
    have h3 : z.2 - η₀ = (z.2 - e₀) + (e₀ - η₀) := by abel
    rw [h3]; refine (norm_add_le _ _).trans ?_; simp only [D₀]; linarith
  set B1 := A * (1 + D₀) * (∑ a, δ a) + A
  set B2 := A * ((∑ a, δ a) * (∑ a, δ a) + 2 * (∑ a, δ a) + 1)
  have hB1 : 0 ≤ B1 := by positivity
  have hB2 : 0 ≤ B2 := by positivity
  obtain ⟨ρ₂, hρ₂, hF2, hc⟩ := fold_exp_fields_58a (V := (Fin q → ℝ) × P3Vec r) hs T.O_open hsO (ℓ := fun z ξ => ℓ z.1 z.2 ξ)
    (A := B1 + B2) (fun ξ => T.c2 ξ) T.h_pos T.h_le (by positivity) hb hz₀ hC
    (fun z hz ξ => (T.norm1 (hsO hz).1 (hsO hz).2 hD₀ (hD z hz) ξ).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith [one_le_lamH h ξ])))
    (fun z hz ξ => (T.norm2 h5 (hsO hz).1 (hKH hz.1.2) ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) ω
  set s' := s ∩ Metric.ball (u₀, e₀) ρ₂
  have hz₀' : (u₀, e₀) ∈ s' := ⟨hz₀, Metric.mem_ball_self hρ₂⟩
  have hnhds : s' ∈ 𝓝[S ×ˢ K] (u₀, e₀) := by
    refine inter_mem (inter_mem ?_ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ₁)))
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ₂))
    exact Filter.mem_of_superset self_mem_nhdsWithin fun z hz => ⟨Set.mem_univ _, hz.2⟩
  refine ⟨?_, (hF2 _ hz₀').mono_of_mem_nhdsWithin hnhds⟩
  exact (contDiffWithinAt_two_58a hz₀' (fun z hz => (hF1 z hz.1.2).2.hasFDerivWithinAt) hF2 hc).mono_of_mem_nhdsWithin hnhds

end MLEJets.Bridge
