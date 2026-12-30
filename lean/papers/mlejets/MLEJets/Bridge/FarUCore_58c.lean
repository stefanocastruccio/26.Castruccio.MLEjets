import MLEJets.Bridge.BvmFarMean_58c
import MLEJets.Bridge.FarUGeom_58c
import MLEJets.Bridge.CorFar_57c
import MLEJets.Bridge.CorLkNear_57e
import MLEJets.Bridge.FarURemlL2_51u

/-!
# `thm:far-U`: the conclusions, and their proof from a far bound with growth

`FarUConcl_58c`: clauses (a)–(d) of `thm:far-U` for given coordinates, scale `L`, constant `C_min`, rate `κ`.
`farU_core_58c`: these clauses from (U1) (`LkFull_57e` on the near region), the bound of `cor:far` for the data and all contrasts, and
the growth `κ_n/log m_n → ∞`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Far56c MLEJets.MeanE
open scoped ENNReal

namespace MLEJets.FarU58c

variable {q r d : ℕ}

/-- `𝒫 = Θ × H` as a set of parameters `p = (ϑ, η) ∈ ℝ^{q+r}`. -/
def prodSet_58c (Θ : Set (Fin q → ℝ)) (H : Set (Fin r → ℝ)) : Set (Fin (q + r) → ℝ) :=
  {p | ∃ ϑ ∈ Θ, ∃ η ∈ H, p = Fin.append ϑ η}

lemma continuous_append : Continuous fun z : (Fin q → ℝ) × (Fin r → ℝ) => (Fin.append z.1 z.2 : Fin (q + r) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

lemma compact_prodSet {Θ : Set (Fin q → ℝ)} {H : Set (Fin r → ℝ)} (hΘ : IsCompact Θ) (hH : IsCompact H) :
    IsCompact (prodSet_58c Θ H) := by
  convert (hΘ.prod hH).image continuous_append using 1
  ext p
  constructor
  · rintro ⟨ϑ, h1, η, h2, rfl⟩; exact ⟨(ϑ, η), ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨ϑ, η⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨ϑ, h1, η, h2, rfl⟩

/-- **The conclusions (a)–(d) of `thm:far-U`**, `E = C.toExper` the Gaussian experiment, `U_n` the image of `Θ` (`img_58c`),
`U_n^near` that of `Θ_near = Θ ∩ {|β - β₀| < C₀/𝓛_n}` (`near_58c`), `P₀ = P_{ϑ₀,η₀}`:
* (a) with probability tending to one `L_n ≤ -cκ_n` on `{|β-β₀| ≥ C_min/𝓛_n} × H`, and every maximiser over `Θ × H₁` lies in
  `Θ_near × H₁`;
* (b) every maximiser over `Θ × H₁` is `Γ_n⁻¹Z_n + o_P(1)`;
* (c) if the eigenvalues of `Σ_p`, `p ∈ Θ × H`, lie in `[m_n^{-C}, m_n^C]` (`m_n` the number of data), then for data `M_nξ + Y`, `M_n` of
  rank `r₀`, and every `ξ`, every maximiser over `Θ × H₁` of the restricted (`D.LA`) and of the profile (`D.Lpr`) likelihood is
  `Γ_n⁻¹Z_n + o_P(1)`, `Z_n` the score at the noise;
* (d) if `Δ_{n,ββ}𝓛_n → 0` and `Δ_{n,aa} ≥ m_n^{-C}`, then for a prior `π(ϑ)dϑ π_H(dη)` on `Θ × H₁` in raw coordinates, `π` bounded,
  continuous and positive at `ϑ₀`, the posterior of `u` is asymptotically `N(Γ_n⁻¹Z_n, Γ_n⁻¹)` in total variation, and its mean is
  `Γ_n⁻¹Z_n + o_P(1)`. -/
def FarUConcl_58c {m : ℕ → ℕ} (C : CovData m q (Fin r → ℝ)) (K : Coord_58c q) (noise : Option (Fin (q + r)))
    (f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (Fin q → ℝ)) (H H₁ : Set (Fin r → ℝ)) (L : ℕ → ℝ) (Cmin C₀ : ℝ) (κ : ℕ → ℝ) : Prop :=
  let E := C.toExper
  let U := img_58c K Θ
  -- (a)
  ((∃ c > (0 : ℝ), Tendsto (fun n => Pb E E.η₀ n {ω | ¬ ∀ u ∈ U n, Cmin / L n ≤ |phi_58c K n u K.iβ - K.ϑ0 K.iβ| →
      ∀ η ∈ H, E.L n u η ω ≤ -(c * κ n)}) atTop (𝓝 0)) ∧
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (Fin r → ℝ), MaxSel E.L (Pb E E.η₀) U H₁ S →
      Tendsto (fun n => Pb E E.η₀ n {ω | ¬ (S n ω ∈ near_58c K Θ (fun n => C₀ / L n) n ×ˢ H₁)}) atTop (𝓝 0)) ∧
  -- (b)
  (∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (Fin r → ℝ), MaxSel E.L (Pb E E.η₀) U H₁ S →
    ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
  -- (c)
  ((∃ Ce : ℝ, ∀ᶠ n in atTop, ∀ ϑ ∈ Θ, ∀ η ∈ H, ∀ y : Fin (m n) → ℝ,
      (m n : ℝ) ^ (-Ce) * (y ⬝ᵥ y) ≤ y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ∧
      y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ≤ (m n : ℝ) ^ Ce * (y ⬝ᵥ y)) →
    ∀ (r₀ : ℕ) (D : MeanData m q (Fin r → ℝ) r₀), D.C = C → ∀ ξ : Fin r₀ → ℝ,
    ∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → (Fin r → ℝ) → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (Fin r → ℝ), MaxSel G (fun n => D.Pξ n ξ) U H₁ S →
      ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ (y - D.meanVec n ξ)‖)) ∧
  -- (d)
  (Tendsto (fun n => K.Δ n K.iβ * L n) atTop (𝓝 0) → (∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ a, (m n : ℝ) ^ (-Cd) ≤ K.Δ n a) →
    ∀ π : (Fin q → ℝ) → ℝ, Measurable π → (∃ Bπ : ℝ, ∀ ϑ, 0 ≤ π ϑ ∧ π ϑ ≤ Bπ) → (∀ ϑ ∉ Θ, π ϑ = 0) →
    ContinuousAt π K.ϑ0 → 0 < π K.ϑ0 → ∀ πH : Measure (Fin r → ℝ), IsProbabilityMeasure πH → πH H₁ᶜ = 0 →
      AsymptoticStats.BvMTV (Pb E E.η₀) (margPost E.L (fun n u => π (phi_58c K n u)) πH) (fun n => E.Z n E.η₀)
        (fun n => E.Γ n E.η₀) ∧
      AsymptoticStats.BvMMean (Pb E E.η₀) (margPost E.L (fun n u => π (phi_58c K n u)) πH) (fun n => E.Z n E.η₀)
        (fun n => E.Γ n E.η₀))

/-! ### Growth -/

lemma growth_sub {κ l : ℕ → ℝ} (hl : Tendsto l atTop atTop) (hκ : Tendsto (fun n => κ n / l n) atTop atTop) {c : ℝ} (hc : 0 < c)
    (A : ℝ) : Tendsto (fun n => c * κ n - A * l n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [hκ.eventually_ge_atTop ((A + 1) / c), hl.eventually_gt_atTop 0] with n h1 h2
  rw [le_div_iff₀ h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 : c * ((A + 1) / c * l n) = (A + 1) * l n := by field_simp
  rw [h4] at h3; linarith

/-- An affine function is dominated by the exponential. -/
lemma affine_le_exp (a b : ℝ) : ∀ᶠ y : ℝ in atTop, a + b * y ≤ Real.exp y := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).eventually_ge_atTop (|a| + |b|)
  filter_upwards [h, eventually_ge_atTop 1] with y h1 h2
  have hy : 0 < y := by linarith
  rw [pow_one, le_div_iff₀ hy] at h1
  have := le_abs_self a
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self b) hy.le
  nlinarith [abs_nonneg a, abs_nonneg b]

/-! ### The far bound for the experiment and its contrasts -/

section Transfer
variable {m : ℕ → ℕ} {C : CovData m q (Fin r → ℝ)} {K : Coord_58c q} {noise : Option (Fin (q + r))}
  {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
  {Θ : Set (Fin q → ℝ)} {H : Set (Fin r → ℝ)}

/-- The far region in the coordinates `(u,η)`. -/
def farSet_58c (K : Coord_58c q) (Θ : Set (Fin q → ℝ)) (H : Set (Fin r → ℝ)) (b : ℝ) (n : ℕ) :
    Set ((Fin q → ℝ) × (Fin r → ℝ)) :=
  {z | phi_58c K n z.1 ∈ Θ ∧ b ≤ |phi_58c K n z.1 K.iβ - K.ϑ0 K.iβ| ∧ z.2 ∈ H}

lemma sup_le_far {n k : ℕ} {b Cm L : ℝ} (hb : b = Cm / L) (W : Matrix (Fin k) (Fin (m n)) ℝ)
    (hlink : ∀ u, phi_58c K n u ∈ Θ → ∀ η ∈ H, C.Sig n u η = SigP noise f (x n) (Fin.append (phi_58c K n u) η))
    (y : Fin k → ℝ) :
    (⨆ θ ∈ farSet_58c K Θ H b n, ENNReal.ofReal (gaussDens (W * C.Sig n θ.1 θ.2 * Wᵀ) y)) ≤
      ⨆ p ∈ Pfar (Fin.castAdd r K.iβ) (prodSet_58c Θ H) (Fin.append K.ϑ0 C.η₀) Cm L,
        ENNReal.ofReal (gaussDens (W * SigP noise f (x n) p * Wᵀ) y) := by
  refine iSup₂_le fun θ hθ => ?_
  rw [hlink θ.1 hθ.1 θ.2 hθ.2.2]
  refine le_iSup₂_of_le (Fin.append (phi_58c K n θ.1) θ.2) ⟨⟨_, hθ.1, _, hθ.2.2, rfl⟩, ?_⟩ le_rfl
  rw [Fin.append_left, Fin.append_left, ← hb]; exact hθ.2.1

/-- The far bound of the data. -/
lemma farDens_data {n : ℕ} {Cm L t : ℝ} (h0 : K.ϑ0 ∈ Θ) (hη : C.η₀ ∈ H)
    (hlink : ∀ u, phi_58c K n u ∈ Θ → ∀ η ∈ H, C.Sig n u η = SigP noise f (x n) (Fin.append (phi_58c K n u) η)) :
    farDensProb C n (farSet_58c K Θ H (Cm / L) n) t ≤
      pC (SigP noise f (x n)) (Fin.append K.ϑ0 C.η₀) (Pfar (Fin.castAdd r K.iβ) (prodSet_58c Θ H) (Fin.append K.ϑ0 C.η₀) Cm L) t := by
  have e0 : C.Sig n 0 C.η₀ = SigP noise f (x n) (Fin.append K.ϑ0 C.η₀) := by
    have := hlink 0 (by rw [phi_zero]; exact h0) C.η₀ hη
    rwa [phi_zero] at this
  have hinj : Function.Injective (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ).vecMul := fun a b h => by simpa using h
  refine le_trans ?_ (le_iSup_of_le (m n) (le_iSup_of_le 1 (le_iSup_of_le hinj le_rfl)))
  have e1 : ∀ S : Matrix (Fin (m n)) (Fin (m n)) ℝ, (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) * S * (1 : Matrix _ _ ℝ)ᵀ = S := fun S => by simp
  rw [farDensProb, e0, e1]
  refine measure_mono fun y hy => ?_
  simp only [mem_ofPred_eq, Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero] at hy ⊢
  refine hy.trans ?_
  have := sup_le_far (C := C) (K := K) (Θ := Θ) (H := H) (noise := noise) (f := f) (x := x) (Cm := Cm) (L := L) rfl
    (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) hlink y
  simpa only [e1] using this

/-- The far bound of the contrasts. -/
lemma farDens_contr {r₀ : ℕ} (D : MeanData m q (Fin r → ℝ) r₀) {n : ℕ} {Cm L t : ℝ} (h0 : K.ϑ0 ∈ Θ) (hη : D.C.η₀ ∈ H)
    (hlink : ∀ u, phi_58c K n u ∈ Θ → ∀ η ∈ H, D.C.Sig n u η = SigP noise f (x n) (Fin.append (phi_58c K n u) η)) :
    farDensProb D.contrastCov n (farSet_58c K Θ H (Cm / L) n) t ≤
      pC (SigP noise f (x n)) (Fin.append K.ϑ0 D.C.η₀)
        (Pfar (Fin.castAdd r K.iβ) (prodSet_58c Θ H) (Fin.append K.ϑ0 D.C.η₀) Cm L) (t + 10 * r₀) := by
  have e0 : D.C.Sig n 0 D.C.η₀ = SigP noise f (x n) (Fin.append K.ϑ0 D.C.η₀) := by
    have := hlink 0 (by rw [phi_zero]; exact h0) D.C.η₀ hη
    rwa [phi_zero] at this
  have hinj : Function.Injective ((D.A n)ᵀ).vecMul := fun a b h => D.A_inj n (by simpa [Matrix.vecMul_transpose] using h)
  refine le_trans ?_ (le_iSup_of_le (D.k n) (le_iSup_of_le (D.A n)ᵀ (le_iSup_of_le hinj le_rfl)))
  have hs : ∀ u η, D.contrastCov.Sig n u η = (D.A n)ᵀ * D.C.Sig n u η * ((D.A n)ᵀ)ᵀ := fun u η => by
    rw [transpose_transpose]; rfl
  have hcard : ((m n - D.k n : ℕ) : ℝ) = r₀ := by
    have := D.card n
    rw [← this]; simp
  rw [farDensProb, hs, show D.contrastCov.η₀ = D.C.η₀ from rfl, e0]
  refine measure_mono fun y hy => ?_
  simp only [mem_ofPred_eq, hcard, add_sub_cancel_right, hs] at hy ⊢
  exact hy.trans (sup_le_far (C := D.C) (K := K) (Θ := Θ) (H := H) (noise := noise) (f := f) (x := x) (Cm := Cm) (L := L) rfl
    (D.A n)ᵀ hlink y)

end Transfer

/-! ### Continuity of `p ↦ Σ_p` -/

lemma continuousOn_SigP {Q n : ℕ} {iβ : Fin Q} {noise : Option (Fin Q)} {P' : Set (Fin Q → ℝ)}
    {f : (Fin Q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (t : Fin n → EuclideanSpace ℝ (Fin d)) : ContinuousOn (SigP noise f t) P' := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hn : ContinuousAt (fun p => nvar noise p • (1 : Matrix (Fin n) (Fin n) ℝ)) p := by
    cases noise with
    | none => exact continuousAt_const
    | some a =>
      have : Continuous fun p : Fin Q → ℝ => p a • (1 : Matrix (Fin n) (Fin n) ℝ) := by fun_prop
      exact this.continuousAt
  refine ContinuousAt.add ?_ hn
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have hβ := S.βlo_gt
  have hC4 := C4_pos iβ hC
  set a := min 1 ((2 * βlo - d) / 2) with ha
  have ha0 : 0 < a := lt_min one_pos (by linarith)
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha2 : a < 2 * βlo - d := (min_le_right _ _).trans_lt (by linarith)
  have hρ : C4 Q C * (a / C4 Q C) = a := by field_simp
  have hnb : ∀ᶠ p' in 𝓝 p, p' ∈ P' ∧ ‖p' - p‖ ≤ (a / C4 Q C) / 2 := by
    refine (S.isOpen.eventually_mem hp).and ?_
    have : Metric.closedBall p ((a / C4 Q C) / 2) ∈ 𝓝 p := Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [this] with p' h
    rwa [← dist_eq_norm]
  have hint := S.br_integrable hc hC hp (a := a) (by rw [abs_of_pos ha0]; exact ha1) ha2
  show ContinuousAt (fun p' => ∫ ω, Real.cos (inner ℝ ω (t i - t j)) * f p' ω) p
  refine continuousAt_of_dominated (bound := br f p a) ?_ ?_ hint (Eventually.of_forall fun ω => ?_)
  · filter_upwards [hnb] with p' h
    exact ((by fun_prop : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos (inner ℝ ω (t i - t j))).mul
      (S.cont p' h.1)).aestronglyMeasurable
  · filter_upwards [hnb] with p' h
    refine Eventually.of_forall fun ω => ?_
    have h1 := (S.br_le hc hC hp h.1 h.2 ω).2
    rw [hρ] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (S.pos hc h.1 ω)]
    calc _ ≤ 1 * f p' ω := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (S.pos hc h.1 ω).le
      _ ≤ _ := by rw [one_mul]; exact h1
  · refine continuousAt_const.mul ?_
    have h1 : ContinuousAt (fun p' => Real.exp (Real.log (f p' ω))) p := (S.diff ω p hp).continuousAt.rexp
    refine h1.congr ?_
    filter_upwards [S.isOpen.mem_nhds hp] with p' h
    exact Real.exp_log (S.pos hc h ω)

/-! ### The link and the far bound with growth -/

/-- The covariances of the experiment are `Σ_p` at `p = (ϑ₀ + A_nΔ_nu, η)`, for large `n`. -/
def Link_58c {m : ℕ → ℕ} (C : CovData m q (Fin r → ℝ)) (K : Coord_58c q) (noise : Option (Fin (q + r)))
    (f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (Fin q → ℝ)) (H : Set (Fin r → ℝ)) : Prop :=
  ∀ᶠ n in atTop, ∀ u, phi_58c K n u ∈ Θ → ∀ η ∈ H, C.Sig n u η = SigP noise f (x n) (Fin.append (phi_58c K n u) η)

/-- What the three settings give: the far bound and the growth of `κ_n`. -/
structure FarBd_58c {m : ℕ → ℕ} (C : CovData m q (Fin r → ℝ)) (K : Coord_58c q) (noise : Option (Fin (q + r)))
    (f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (Fin q → ℝ)) (H : Set (Fin r → ℝ)) (L : ℕ → ℝ) (Cm : ℝ) (κ : ℕ → ℝ) : Prop where
  lT : Tendsto (fun n => Real.log (m n)) atTop atTop
  Lpos : ∀ᶠ n in atTop, 0 < L n
  LB : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, L n ≤ B * Real.log (m n)
  κT : Tendsto (fun n => κ n / Real.log (m n)) atTop atTop
  far : ∃ cκ > (0 : ℝ), ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
    pC (SigP noise f (x n)) (Fin.append K.ϑ0 C.η₀) (Pfar (Fin.castAdd r K.iβ) (prodSet_58c Θ H) (Fin.append K.ϑ0 C.η₀) Cm (L n)) t ≤
      ENNReal.ofReal (Real.exp (B * Real.log (m n) + t / 2 - cκ * κ n))

end MLEJets.FarU58c
