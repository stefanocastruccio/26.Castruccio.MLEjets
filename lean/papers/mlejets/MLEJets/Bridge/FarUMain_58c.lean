import MLEJets.Bridge.FarUCore_58c

/-!
# `thm:far-U` from a far bound with growth

`farU_ab`, `farU_c`, `farU_d`: the clauses; `farU_core_58c`: all of them (`FarUConcl_58c`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Far56c MLEJets.MeanE
open scoped ENNReal
open AsymptoticStats (UnifQuadApproxOn)

namespace MLEJets.FarU58c

variable {q r d : ℕ} {m : ℕ → ℕ} {C : CovData m q (Fin r → ℝ)} {K : Coord_58c q} {noise : Option (Fin (q + r))}
  {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
  {Θ : Set (Fin q → ℝ)} {H H₁ : Set (Fin r → ℝ)} {L κ : ℕ → ℝ} {Cm C₀ : ℝ}

lemma FarBd_58c.zero (h : FarBd_58c C K noise f x Θ H L Cm κ) :
    ∃ c > (0 : ℝ), ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => pC (SigP noise f (x n)) (Fin.append K.ϑ0 C.η₀)
      (Pfar (Fin.castAdd r K.iβ) (prodSet_58c Θ H) (Fin.append K.ϑ0 C.η₀) Cm (L n)) (c * κ n + s)) atTop (𝓝 0) := by
  obtain ⟨cκ, hcκ, B, hB⟩ := h.far
  refine ⟨cκ, hcκ, fun s hs => ?_⟩
  have h1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-((cκ / 2 * κ n - B * Real.log (m n)) + -(s / 2))))) atTop (𝓝 0) := by
    have h2 := tendsto_atTop_add_const_right atTop (-(s / 2)) (growth_sub h.lT h.κT (half_pos hcκ) B)
    have h3 := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2)
    rwa [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hB, h.κT.eventually_ge_atTop 0, h.lT.eventually_gt_atTop 0] with n h2 h3 h4
  have hκ0 : 0 ≤ κ n := by
    have := mul_nonneg h3 h4.le
    rwa [div_mul_cancel₀ _ h4.ne'] at this
  refine (h2 (cκ * κ n + s) (by positivity)).trans (le_of_eq ?_)
  congr 2; ring

variable {X : Type*} [MeasurableSpace X] {R : L2Rep q (Fin r → ℝ) m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {𝒰 : ℕ → Set (Fin q → ℝ)}

lemma far_sub (hCm : Cm ≤ C₀) {n : ℕ} (hL : 0 < L n) (hH₁ : H₁ ⊆ H) {u : Fin q → ℝ} {η : Fin r → ℝ}
    (hu : u ∈ img_58c K Θ n \ near_58c K Θ (fun n => C₀ / L n) n) (hη : η ∈ H₁) : (u, η) ∈ farSet_58c K Θ H (Cm / L n) n := by
  refine ⟨hu.1, ?_, hH₁ hη⟩
  have : ¬ |phi_58c K n u K.iβ - K.ϑ0 K.iβ| < C₀ / L n := fun h => hu.2 ⟨hu.1, h⟩
  exact (div_le_div_of_nonneg_right hCm hL.le).trans (not_lt.1 this)

/-- From the far set to the region `U_n ∖ U_n^near`, at any lower level. -/
lemma far_level {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {G : ∀ n, (Fin q → ℝ) → (Fin r → ℝ) → Ω n → ℝ} (hCm : Cm ≤ C₀) (hL : ∀ᶠ n in atTop, 0 < L n) (hH₁ : H₁ ⊆ H) {t s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, s n ≤ t n)
    (hz : Tendsto (fun n => P n {ω | ∃ θ ∈ farSet_58c K Θ H (Cm / L n) n, -t n ≤ G n θ.1 θ.2 ω}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | ∃ u ∈ img_58c K Θ n \ near_58c K Θ (fun n => C₀ / L n) n, ∃ η ∈ H₁, -s n ≤ G n u η ω})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hL, hs] with n h1 h2
  refine measure_mono ?_
  rintro ω ⟨u, hu, η, hη, h3⟩
  exact ⟨(u, η), far_sub hCm h1 hH₁ hu hη, by simp only; linarith⟩

/-- `P₀(∃ far, L_n ≥ -cκ_n) → 0`. -/
lemma far_data (hb : FarBd_58c C K noise f x Θ H L Cm κ) (hlink : Link_58c C K noise f x Θ H) (h0 : K.ϑ0 ∈ Θ) (hη : C.η₀ ∈ H) :
    ∃ c > (0 : ℝ), Tendsto (fun n => Pb C.toExper C.toExper.η₀ n {ω | ∃ θ ∈ farSet_58c K Θ H (Cm / L n) n,
      -(c * κ n) ≤ C.toExper.L n θ.1 θ.2 ω}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hz⟩ := hb.zero
  refine ⟨c, hc, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz 0 le_rfl) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hlink] with n hn
  rw [add_zero]
  exact (pb_far_le_farDensProb C.isCovExper_toExper n _ _).trans (farDens_data h0 hη hn)

lemma κ_ge (hb : FarBd_58c C K noise f x Θ H L Cm κ) {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    ∀ᶠ n in atTop, A + B * Real.log (m n) ≤ c * κ n := by
  filter_upwards [(growth_sub hb.lT hb.κT hc B).eventually_ge_atTop A] with n hn
  linarith

lemma m_pos {k : ℕ} (h : 0 < Real.log (k : ℝ)) : (0 : ℝ) < k := by
  rcases Nat.eq_zero_or_pos k with h' | h'
  · rw [h'] at h; norm_num at h
  · exact_mod_cast h'

/-- (a), (b). -/
theorem farU_ab (hU1 : LkFull_57e C R V (near_58c K Θ fun n => C₀ / L n) 𝒰 H H₁) (hCm : Cm ≤ C₀)
    (hb : FarBd_58c C K noise f x Θ H L Cm κ) (hlink : Link_58c C K noise f x Θ H) (h0 : K.ϑ0 ∈ Θ) :
    let E := C.toExper
    let U := img_58c K Θ
    ((∃ c > (0 : ℝ), Tendsto (fun n => Pb E E.η₀ n {ω | ¬ ∀ u ∈ U n, Cm / L n ≤ |phi_58c K n u K.iβ - K.ϑ0 K.iβ| →
        ∀ η ∈ H, E.L n u η ω ≤ -(c * κ n)}) atTop (𝓝 0)) ∧
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (Fin r → ℝ), MaxSel E.L (Pb E E.η₀) U H₁ S →
        Tendsto (fun n => Pb E E.η₀ n {ω | ¬ (S n ω ∈ near_58c K Θ (fun n => C₀ / L n) n ×ˢ H₁)}) atTop (𝓝 0)) ∧
    (∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (Fin r → ℝ), MaxSel E.L (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) := by
  intro E U
  have hs := hU1.all.sets
  have hH₁ : H₁ ⊆ H := hs.2.2.2.2.2.2.2.2.1
  obtain ⟨c, hc, hz⟩ := far_data hb hlink h0 hs.2.2.2.2.2.2.1
  have key := (cor_lk_near_full_57e hU1 (U' := U) (near_subset Θ _)).2.2 (fun M =>
    far_level (s := fun _ => M) hCm hb.Lpos hH₁ ((κ_ge hb hc M 0).mono fun n hn => by simpa using hn) hz)
  refine ⟨⟨⟨c, hc, ?_⟩, fun S hS => ?_⟩, fun S hS => (key S hS).2⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    push Not at hω
    obtain ⟨u, hu, h1, η, hη, h2⟩ := hω
    exact ⟨(u, η), ⟨hu, h1, hη⟩, h2.le⟩
  · have h1 := (key S hS).1
    have h2 := h1.add hS
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    exact hω ⟨hcon.1, hcon.2.2.1⟩

/-- `|Dpr| ≤ C log m_n` on `Θ × H`, from the eigenvalue bounds. -/
lemma dpr_bound {r₀ : ℕ} (D : MeanData m q (Fin r → ℝ) r₀) (hη₀ : D.C.η₀ ∈ H)
    (hb : FarBd_58c D.C K noise f x Θ H L Cm κ) (hlink : Link_58c D.C K noise f x Θ H) (h0 : K.ϑ0 ∈ Θ) {Ce : ℝ}
    (heig : ∀ᶠ n in atTop, ∀ ϑ ∈ Θ, ∀ η ∈ H, ∀ y : Fin (m n) → ℝ,
      (m n : ℝ) ^ (-Ce) * (y ⬝ᵥ y) ≤ y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ∧
      y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ≤ (m n : ℝ) ^ Ce * (y ⬝ᵥ y)) :
    ∀ᶠ n in atTop, ∀ u, phi_58c K n u ∈ Θ → ∀ η ∈ H, |D.Dpr n u η| ≤ r₀ * |Ce| * Real.log (m n) := by
  filter_upwards [heig, hlink, hb.lT.eventually_ge_atTop 1] with n h1 h2 h3 u hu η hη
  have hm0 : (0 : ℝ) < m n := m_pos (by linarith)
  have hm1 : (1 : ℝ) ≤ m n := by
    have : 1 ≤ m n := by exact_mod_cast hm0
    exact_mod_cast this
  have hle : (m n : ℝ) ^ (-|Ce|) ≤ (m n : ℝ) ^ |Ce| :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [abs_nonneg Ce])
  have hyy : ∀ y : Fin (m n) → ℝ, 0 ≤ y ⬝ᵥ y := fun y => by
    simpa [dotProduct, ← sq] using Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have hE : ∀ ϑ ∈ Θ, ∀ η ∈ H, ∀ y : Fin (m n) → ℝ,
      (m n : ℝ) ^ (-|Ce|) * (y ⬝ᵥ y) ≤ y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ∧
      y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ≤ (m n : ℝ) ^ |Ce| * (y ⬝ᵥ y) := fun ϑ hϑ η hη y =>
    ⟨(mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_neg (le_abs_self Ce))) (hyy y)).trans (h1 ϑ hϑ η hη y).1,
      (h1 ϑ hϑ η hη y).2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hm1 (le_abs_self Ce)) (hyy y))⟩
  have h00 : phi_58c K n 0 ∈ Θ := by rw [phi_zero]; exact h0
  have h4 := D.abs_Dpr_le_of_eig n u η (Real.rpow_pos_of_pos hm0 _) hle
    (fun y => by rw [h2 u hu η hη]; exact hE _ hu η hη y) (fun y => by rw [h2 0 h00 _ hη₀]; exact hE _ h00 _ hη₀ y)
  refine h4.trans (le_of_eq ?_)
  rw [Real.log_div (Real.rpow_pos_of_pos hm0 _).ne' (Real.rpow_pos_of_pos hm0 _).ne', Real.log_rpow hm0, Real.log_rpow hm0]
  ring

/-- (c). -/
theorem farU_c {r₀ : ℕ} (D : MeanData m q (Fin r → ℝ) r₀)
    (hU1 : LkFull_57e D.C R V (near_58c K Θ fun n => C₀ / L n) 𝒰 H H₁) (hCm : Cm ≤ C₀)
    (hb : FarBd_58c D.C K noise f x Θ H L Cm κ) (hlink : Link_58c D.C K noise f x Θ H) (h0 : K.ϑ0 ∈ Θ)
    (heig : ∃ Ce : ℝ, ∀ᶠ n in atTop, ∀ ϑ ∈ Θ, ∀ η ∈ H, ∀ y : Fin (m n) → ℝ,
      (m n : ℝ) ^ (-Ce) * (y ⬝ᵥ y) ≤ y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ∧
      y ⬝ᵥ SigP noise f (x n) (Fin.append ϑ η) *ᵥ y ≤ (m n : ℝ) ^ Ce * (y ⬝ᵥ y)) (ξ : Fin r₀ → ℝ)
    (G : ∀ n, (Fin q → ℝ) → (Fin r → ℝ) → EuclideanSpace ℝ (Fin (m n)) → ℝ)
    (hG : G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → (Fin r → ℝ) → EuclideanSpace ℝ (Fin (m n)) → ℝ)))
    (S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (Fin r → ℝ)) (hS : MaxSel G (fun n => D.Pξ n ξ) (img_58c K Θ) H₁ S) :
    ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
      D.C.toExper.Z n D.C.toExper.η₀ (y - D.meanVec n ξ)‖) := by
  have hs := hU1.all.sets
  have hH₁ : H₁ ⊆ H := hs.2.2.2.2.2.2.2.2.1
  have hη₀ : D.C.η₀ ∈ H := hs.2.2.2.2.2.2.1
  obtain ⟨η₁, hη₁⟩ := hs.2.2.2.2.2.2.2.2.2.2
  obtain ⟨c, hc, hz⟩ := hb.zero
  have hzA : Tendsto (fun n => D.Pξ n ξ {y | ∃ θ ∈ farSet_58c K Θ H (Cm / L n) n, -(c * κ n) ≤ D.LA n θ.1 θ.2 y}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz (10 * r₀) (by positivity))
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hlink] with n hn
    exact (D.pξ_far_LA_le n ξ _ _).trans (farDens_contr D h0 hη₀ hn)
  obtain ⟨Ce, heig⟩ := heig
  have hDb := dpr_bound D hη₀ hb hlink h0 heig
  have hzP : Tendsto (fun n => D.Pξ n ξ {y | ∃ θ ∈ farSet_58c K Θ H (Cm / L n) n,
      -(c * κ n - r₀ * |Ce| * Real.log (m n)) ≤ D.Lpr n θ.1 θ.2 y}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzA (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hDb] with n hn
    refine measure_mono ?_
    rintro y ⟨θ, hθ, h1⟩
    refine ⟨θ, hθ, ?_⟩
    have h2 := (abs_le.1 (hn θ.1 hθ.1 θ.2 hθ.2.2)).2
    rw [D.Lpr_eq] at h1
    linarith
  have hfarA : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ img_58c K Θ n \ near_58c K Θ (fun n => C₀ / L n) n,
      ∃ η ∈ H₁, -M ≤ D.LA n u η y}) atTop (𝓝 0) := fun M =>
    far_level (s := fun _ => M) hCm hb.Lpos hH₁ ((κ_ge hb hc M 0).mono fun n hn => by simpa using hn) hzA
  have hfarP : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ img_58c K Θ n \ near_58c K Θ (fun n => C₀ / L n) n,
      ∃ η ∈ H₁, -M ≤ D.Lpr n u η y}) atTop (𝓝 0) := fun M =>
    far_level (s := fun _ => M) hCm hb.Lpos hH₁ ((κ_ge hb hc M (r₀ * |Ce|)).mono fun n hn => by linarith) hzP
  -- a feasible point
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ near_58c K Θ (fun n => C₀ / L n) n := by
    filter_upwards [hs.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hmain := thm_lk_main_paper_57e hU1.all.loc
  have hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀) :=
    (hmain.2.2.1 η₁ ((hmain.2.2.2.2 _ 𝒰 H H₁ hU1).1 η₁ (hH₁ hη₁))).2.2.1.1.2
  have hfeasA := D.bddBelowP_LA_of_contig ξ hcf
  have hfeasP : BddBelowP (fun n => D.Pξ n ξ) (fun n y => D.Lpr n 0 η₁ y) := by
    obtain ⟨D', hD', hev⟩ := hU1.dpr D
    obtain ⟨CD, hCD⟩ := hD'.1
    intro ε hε
    obtain ⟨M, hM⟩ := hfeasA ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM, hx₀, hev] with n hn hn0 hn'
    refine le_trans (measure_mono fun y hy => ?_) hn
    simp only [mem_ofPred_eq] at hy ⊢
    rw [D.Lpr_eq] at hy
    have hb := (abs_le.1 (hCD n 0 hn0 η₁ (hH₁ hη₁))).1
    rw [hn'] at hb
    linarith
  have hsub := near_subset (K := K) Θ (fun n => C₀ / L n)
  have hin : Tendsto (fun n => D.Pξ n ξ {ω | (S n ω).1 ∉ near_58c K Θ (fun n => C₀ / L n) n}) atTop (𝓝 0) := by
    rcases hG with rfl | hG
    · exact localize ((0 : Fin q → ℝ), η₁) hx₀ hη₁ hsub hfarA hfeasA hS
    · rw [mem_singleton_iff] at hG
      subst hG
      exact localize ((0 : Fin q → ℝ), η₁) hx₀ hη₁ hsub hfarP hfeasP hS
  exact ((cor_lk_near_full_57e hU1 (U' := img_58c K Θ) hsub).1.2.2.2.2 r₀ D rfl ξ).1 G hG S (hS.restrict hsub hin)

/-- Radius of `U_n`. -/
lemma radius_bd (hb : FarBd_58c C K noise f x Θ H L Cm κ) (hΘ : IsCompact Θ) {Cs : ℝ} (hsh : ∀ᶠ n in atTop, |K.sh n| ≤ Cs * L n)
    {Cd : ℝ} (hΔ : ∀ᶠ n in atTop, ∀ a, (m n : ℝ) ^ (-Cd) ≤ K.Δ n a) :
    ∀ᶠ n in atTop, ∀ u ∈ img_58c K Θ n, ‖u‖ ≤ Real.exp ((Cd + 1) * Real.log (m n)) := by
  obtain ⟨Dm, hDm0, hDm⟩ := exists_D hΘ K
  obtain ⟨BL, hBL, hLB⟩ := hb.LB
  filter_upwards [hΔ, hsh, hLB, hb.lT.eventually_gt_atTop 0, hb.lT.eventually (affine_le_exp Dm (Dm * (|Cs| * BL))), hb.Lpos]
    with n h1 h2 h3 h4 h5 h6 u hu
  have hm0 : (0 : ℝ) < m n := m_pos h4
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun a => ?_
  rw [Real.norm_eq_abs]
  have h7 := bound_u hDm hu a
  have h8 : |K.sh n| ≤ |Cs| * BL * Real.log (m n) := by
    calc _ ≤ Cs * L n := h2
      _ ≤ |Cs| * L n := mul_le_mul_of_nonneg_right (le_abs_self _) h6.le
      _ ≤ |Cs| * (BL * Real.log (m n)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring
  have h9 : Dm * (1 + |K.sh n|) ≤ Real.exp (Real.log (m n)) := by
    refine le_trans ?_ h5
    have := mul_le_mul_of_nonneg_left h8 hDm0
    linarith
  have h10 := mul_le_mul_of_nonneg_right (h1 a) (abs_nonneg (u a))
  have h11 : (m n : ℝ) ^ (-Cd) * |u a| ≤ Real.exp (Real.log (m n)) := h10.trans (h7.trans h9)
  rw [Real.rpow_def_of_pos hm0] at h11
  have h12 := mul_le_mul_of_nonneg_left h11 (Real.exp_pos (Cd * Real.log (m n))).le
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, show Cd * Real.log (m n) + Real.log (m n) * -Cd = 0 by ring, Real.exp_zero, one_mul] at h12
  refine h12.trans (le_of_eq ?_)
  congr 1; ring

/-- `log det Δ_n ≥ -qC log m_n`. -/
lemma logdet_ge (hb : FarBd_58c C K noise f x Θ H L Cm κ) {Cd : ℝ} (hΔ : ∀ᶠ n in atTop, ∀ a, (m n : ℝ) ^ (-Cd) ≤ K.Δ n a) :
    ∀ᶠ n in atTop, -(q * Cd * Real.log (m n)) ≤ Real.log (∏ a, K.Δ n a) := by
  filter_upwards [hΔ, hb.lT.eventually_gt_atTop 0] with n h1 h2
  have hm0 : (0 : ℝ) < m n := m_pos h2
  rw [Real.log_prod (fun a _ => (K.Δ_pos n a).ne')]
  have h3 : ∀ a ∈ Finset.univ, -(Cd * Real.log (m n)) ≤ Real.log (K.Δ n a) := fun a _ => by
    have := Real.log_le_log (Real.rpow_pos_of_pos hm0 _) (h1 a)
    rw [Real.log_rpow hm0] at this; linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h3)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- (d). -/
theorem farU_d (hU1 : LkFull_57e C R V (near_58c K Θ fun n => C₀ / L n) 𝒰 H H₁) (hCm : Cm ≤ C₀)
    (hb : FarBd_58c C K noise f x Θ H L Cm κ) (hlink : Link_58c C K noise f x Θ H) (hΘ : IsCompact Θ) (h0 : K.ϑ0 ∈ Θ)
    (hcS : ∀ n, ContinuousOn (SigP noise f (x n)) (prodSet_58c Θ H)) (hsh : ∃ Cs : ℝ, ∀ᶠ n in atTop, |K.sh n| ≤ Cs * L n)
    (hΔL : Tendsto (fun n => K.Δ n K.iβ * L n) atTop (𝓝 0)) (hΔ : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ a, (m n : ℝ) ^ (-Cd) ≤ K.Δ n a)
    {π : (Fin q → ℝ) → ℝ} (hπm : Measurable π) {B : ℝ}
    (hπB : ∀ ϑ, 0 ≤ π ϑ ∧ π ϑ ≤ B) (hπ0 : ∀ ϑ ∉ Θ, π ϑ = 0) (hπc : ContinuousAt π K.ϑ0) (hπp : 0 < π K.ϑ0)
    {πH : Measure (Fin r → ℝ)} (hH : IsProbabilityMeasure πH) (hH1 : πH H₁ᶜ = 0) :
    let E := C.toExper
    AsymptoticStats.BvMTV (Pb E E.η₀) (margPost E.L (fun n u => π (phi_58c K n u)) πH) (fun n => E.Z n E.η₀)
        (fun n => E.Γ n E.η₀) ∧
      AsymptoticStats.BvMMean (Pb E E.η₀) (margPost E.L (fun n u => π (phi_58c K n u)) πH) (fun n => E.Z n E.η₀)
        (fun n => E.Γ n E.η₀) := by
  intro E
  have hX : IsCovExper E C := C.isCovExper_toExper
  have hs := hU1.all.sets
  have hH₁ : H₁ ⊆ H := hs.2.2.2.2.2.2.2.2.1
  have hHc : IsCompact H := hs.2.2.2.2.1
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ img_58c K Θ n := fun T =>
    (hs.2.2.1 T).mono fun n hn => hn.trans (near_subset Θ _ n)
  obtain ⟨c, hc, hz⟩ := far_data hb hlink h0 hs.2.2.2.2.2.2.1
  obtain ⟨Cs, hsh⟩ := hsh
  obtain ⟨Cd, hΔ⟩ := hΔ
  -- the prior
  have hshΔ : Tendsto (fun n => K.sh n * K.Δ n K.iβ) atTop (𝓝 0) := by
    have h1 := hΔL.const_mul |Cs|
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hsh, hb.Lpos] with n h2 h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K.Δ_pos n _)]
    calc _ ≤ (Cs * L n) * K.Δ n K.iβ := mul_le_mul_of_nonneg_right h2 (K.Δ_pos n _).le
      _ ≤ (|Cs| * L n) * K.Δ n K.iβ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) h3.le) (K.Δ_pos n _).le
      _ = _ := by ring
  have hprior := prior_raw (K := K) (H₁ := H₁) hΘ hball hshΔ hπm hπB hπ0 hπc hπp hH hH1
  have hld_ge := logdet_ge hb hΔ
  have hr := radius_bd hb hΘ hsh hΔ
  set ld : ℕ → ℝ := fun n => Real.log (∏ a, K.Δ n a) with hld
  have hvol : ∃ Cv : ℝ, ∀ᶠ n in atTop, volume (img_58c K Θ n) ≤ ENNReal.ofReal (Cv * Real.exp (-ld n)) := by
    refine ⟨(volume Θ).toReal, Eventually.of_forall fun n => le_of_eq ?_⟩
    rw [vol_img, hld]; simp only
    rw [Real.exp_neg, Real.exp_log (prod_pos K n), mul_comm (volume Θ).toReal, ENNReal.ofReal_mul (inv_nonneg.2 (prod_pos K n).le),
      ENNReal.ofReal_toReal hΘ.measure_lt_top.ne]
  have ht0 : Tendsto (fun n => c * κ n + ld n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (growth_sub hb.lT hb.κT hc (q * Cd))
    filter_upwards [hld_ge] with n hn; linarith
  have ht1 : Tendsto (fun n => c * κ n - (Cd + 1) * Real.log (m n) + ld n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (growth_sub hb.lT hb.κT hc (q * Cd + (Cd + 1)))
    filter_upwards [hld_ge] with n hn; linarith
  -- the near region
  obtain ⟨-, d2, ⟨d3, -, nu⟩, -, -⟩ := (cor_lk_near_full_57e hU1 (U' := img_58c K Θ) (near_subset Θ _)).1
  have hd3 : UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω) (fun n => E.Z n E.η₀)
      (fun n => E.Γ n E.η₀) H₁ := fun T ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (d3 T ε hε) (fun _ => zero_le) fun n => measure_mono fun ω hω => by
      obtain ⟨u, hu, η, hη, hle⟩ := hω
      exact ⟨u, hu, η, hH₁ hη, hle⟩
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n
      {ω | ¬ ∀ u ∈ near_58c K Θ (fun n => C₀ / L n) n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, E.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    obtain ⟨c', hc', h2⟩ := d2
    refine ⟨c', hc', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := h2 ε hε
    refine ⟨T₀, hT.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    simp only [mem_ofPred_eq] at hω ⊢
    exact fun hall => hω fun u hu hT η hη => hall u hu hT η (hH₁ hη)
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ η ∈ H₁, M < |E.L n 0 η ω|} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := nu ε hε
    refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    obtain ⟨η, hη, h'⟩ := hω
    exact ⟨η, hH₁ hη, h'⟩
  have hEig : EigBdd (fun n => E.Γ n E.η₀) := hU1.all.loc.eig
  obtain ⟨c1, K1, hc1, hev⟩ := id hEig
  have hZ := bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (E.Γ n E.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show E.Γ n E.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  have hfar := far_level (s := fun n => c * κ n) hCm hb.Lpos hH₁ (Eventually.of_forall fun _ => le_rfl) hz
  have hlik := bvmLik_far_58c (P := Pb E E.η₀) (L := E.L) (meas_img (K := K) hΘ.measurableSet)
    (meas_near (K := K) hΘ.measurableSet (fun n => C₀ / L n)) hd3 hd2 hnuis hr hfar ht0 ht1 hvol hc1 hsymm hev hZ
  refine bvmLik'_of_bvmLik_ev hlik hHc hH₁ ?_ _ πH hprior
  filter_upwards [hlink] with n hn
  refine ⟨img_58c K Θ n, compact_img hΘ n, subset_rfl, fun ω => C.continuousOn_logLik (n := n) ?_ ω⟩
  have h1 : ContinuousOn (fun z : (Fin q → ℝ) × (Fin r → ℝ) => SigP noise f (x n) (Fin.append (phi_58c K n z.1) z.2))
      (img_58c K Θ n ×ˢ H) := by
    refine (hcS n).comp (continuous_append.comp (((continuous_phi (K := K) n).comp continuous_fst).prodMk continuous_snd)).continuousOn ?_
    rintro ⟨u, η⟩ ⟨hu, hη⟩
    exact ⟨_, hu, _, hη, rfl⟩
  exact h1.congr fun z hz => hn z.1 hz.1 z.2 hz.2

/-- **`thm:far-U` from the far bound with growth.** -/
theorem farU_core_58c (hU1 : LkFull_57e C R V (near_58c K Θ fun n => C₀ / L n) 𝒰 H H₁) (hCm : Cm ≤ C₀)
    (hb : FarBd_58c C K noise f x Θ H L Cm κ) (hlink : Link_58c C K noise f x Θ H) (hΘ : IsCompact Θ) (h0 : K.ϑ0 ∈ Θ)
    (hcS : ∀ n, ContinuousOn (SigP noise f (x n)) (prodSet_58c Θ H)) (hsh : ∃ Cs : ℝ, ∀ᶠ n in atTop, |K.sh n| ≤ Cs * L n) :
    FarUConcl_58c C K noise f x Θ H H₁ L Cm C₀ κ := by
  obtain ⟨ha, hb'⟩ := farU_ab hU1 hCm hb hlink h0
  refine ⟨ha, hb', fun heig r₀ D hD ξ G hG S hS => ?_, fun hΔL hΔ π hπm hπB hπ0 hπc hπp πH hH hH1 => ?_⟩
  · subst hD
    exact farU_c D hU1 hCm hb hlink h0 heig ξ G hG S hS
  · obtain ⟨B, hB⟩ := hπB
    exact farU_d hU1 hCm hb hlink hΘ h0 hcS hsh hΔL hΔ hπm hB hπ0 hπc hπp hH hH1

end MLEJets.FarU58c
