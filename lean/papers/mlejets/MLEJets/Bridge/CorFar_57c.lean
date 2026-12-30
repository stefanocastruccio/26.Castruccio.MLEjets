import MLEJets.Bridge.FarBC_57c
import MLEJets.Bridge.CorFarA_56c

/-!
# `cor:far`, the three settings, for the data and for all contrasts

`cor_far_a_57c`, `cor_far_b_57c`, `cor_far_c_57c`: the bounds of `CorFarA_56c`, `CorFarBC_56c` with `pC` (all contrasts) for the probability.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid Metric Filter Topology MLEJets.FarBlocks
open scoped Matrix.Norms.L2Operator ENNReal

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`cor:far`(b): quasi-uniform designs without noise.** -/
theorem cor_far_b_57c (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ none P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) (hband : BandK iβ P f p₀)
    {C₀ : ℝ} (hC₀ : 2 ≤ C₀) {D : Set (EuclideanSpace ℝ (Fin d))} {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
    (hdes : QuasiDesign D ∅ x) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ),
      let L : ℕ → ℝ := fun n => 1 / d * Real.log n
      let κ : ℕ → ℝ := fun n => n * L n ^ (-((kap1 d βlo + 2) * d) - 2)
      (∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
        pC (SigP none f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t ≤
          ENNReal.ofReal (CN * L n ^ (kap3 d βlo * q) * exp (t / 2 - cκ * κ n))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hβ := S.βlo_gt
  have hlh : βlo ≤ βhi := (S.range p₀ (hPP hp₀)).1.trans (S.range p₀ (hPP hp₀)).2
  have hbm : 0 < bMin d βlo := by unfold bMin; linarith
  obtain ⟨⟨K₂, hK₂, hK₂D, hK₂i, -, Cf, hfill⟩, cs, hcs, hsep⟩ := hdes
  obtain ⟨c₀, r, hr, hball, χ, hχ, hne, hsupp, hχK⟩ := exists_ball_taper isOpen_interior hK₂i
  have hdes' : QuasiDesign D (closedBall c₀ r) x := ⟨⟨K₂, hK₂, hK₂D, hK₂i, hball, Cf, hfill⟩, cs, hcs, hsep⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 := ⟨e0 (by omega), by simp [e0]⟩
  have hκ₁ : 0 < kap1 d βlo := by unfold kap1; positivity
  have hκ₃ : 0 < kap3 d βlo := by unfold kap3; positivity
  have hκb : kap1 d βlo * bMin d βlo = 2 := by unfold kap1; field_simp
  have hκ₃e : kap3 d βlo = (kap1 d βlo + 2) * d + 4 := rfl
  generalize kap3 d βlo = κ₃ at *
  generalize kap1 d βlo = κ₁ at *
  subst hκ₃e
  set c1 := c * exp (-1)
  set C1 := C * exp 1 + (C + 1)
  have hc1 : 0 < c1 := by positivity
  have hC1 : 0 < C1 := by positivity
  have hlogt : Tendsto (fun n : ℕ => Real.log n / d) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hd0
  have hnt : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- separation
  have hsep2 : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → (n : ℝ) ^ (-(2 / (d : ℝ))) ≤ dist (x n i) (x n j) := by
    have h1 := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hnt).eventually (ge_mem_nhds hcs)
    filter_upwards [hsep, h1, eventually_ge_atTop 1] with n h2 h3 h4 i j hij
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
    refine le_trans ?_ (h2 i j hij)
    have e : (n : ℝ) ^ (-(2 / (d : ℝ))) = (n : ℝ) ^ (-(1 / (d : ℝ))) * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
      rw [← Real.rpow_add hn0]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hpd : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, (SigP none f (x n) p).PosDef := by
    filter_upwards [hsep2, eventually_ge_atTop 1] with n h1 h2 p hp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
    have hinj : Function.Injective (x n) := fun i j hij => by
      by_contra hne
      have := h1 i j hne
      rw [hij, dist_self] at this
      exact absurd this (not_le.2 (by positivity))
    have := specCov_posDef hinj (S.integrable hc hC (hPP hp)) (S.pos hc (hPP hp))
    unfold SigP; simpa [nvar] using this
  -- (FR1)
  obtain ⟨ρ₀, hρ₀, Hs⟩ := far_brackets_iii_sep_56c (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨Cl, n₀, Hs⟩ := Hs (2 / d)
  obtain ⟨CB, hCB, H1⟩ := fr1_bc (P := P) S hc hC (ℓ := d) le_rfl hκ₃ x (σlo := 1) one_pos (fun a h => by simp at h) hρ₀
    (Cl := Cl) (by
      filter_upwards [hsep2, eventually_ge_atTop n₀] with n h1 h2 pQ hpQ ρ hρ hρ' hcube
      exact Hs P' f S pQ ρ hρ hρ' hcube n h2 (x n) h1)
  -- (FR2)
  obtain ⟨m, hm⟩ := exists_nat_ge (βhi + d + 1)
  obtain ⟨CW, κ₀, Ch, hCh, CE, hCE, H2⟩ := lem_nlsparse_b_paper_56c hd hc1 hC1 hβ hlh hχ hne _ (by linarith : 0 < 2 * r) hsupp hv
    (isCompact_closedBall _ _) hχK m hm hdes' hκ₁ (d + 1)
  have H2' : ∀ Smax : ℝ, 0 ≤ Smax → ∃ CE' ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      StatOK (q := q) none βlo βhi c1 C1 χ (2 * r) v (f p₀) Smax (x n) (Real.log n / d)
        (((Real.log n / d) ^ κ₁)⁻¹ * exp (Real.log n / d)) (CE' * (Real.log n / d) ^ (-(3 / 2) : ℝ)) := by
    intro Smax _
    refine ⟨3 * CE, by positivity, ?_⟩
    filter_upwards [H2, hlogt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n ⟨⟨k, e, u, h, κ, hA⟩, h2⟩ hL1 hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h3 := h2 k e u h κ hA
    have eL : 1 / (d : ℝ) * Real.log n = Real.log n / d := by ring
    have eK : (n : ℝ) ^ (1 / (d : ℝ)) * (1 / (d : ℝ) * Real.log n) ^ (-κ₁) =
        ((1 / (d : ℝ) * Real.log n) ^ κ₁)⁻¹ * exp (1 / (d : ℝ) * Real.log n) := by
      rw [← eL] at hL1
      rw [Real.rpow_neg (by linarith), Real.rpow_def_of_pos hn0, mul_comm]; congr 2; ring
    rw [← eL] at hL1 ⊢
    rw [eK] at h3
    set L := 1 / (d : ℝ) * Real.log n
    have hL0 : 0 < L := by linarith
    refine ⟨statX χ (2 * r) ⌈L ^ 2⌉₊ (KR (2 * r) ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v) u * selM e, fun g hg => ?_,
      fun s2 h0 h1 hno => ?_⟩
    · rw [nrmW_selM, specCov_submatrix]
      refine (h3 g hg).trans ?_
      have e1 := hκb
      have e2 : -(2 * ((d : ℝ) + 1)) + 2 * d = -2 := by ring
      rw [e1, e2]
      have h5 : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
        have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have h6 : L ^ (-2 : ℝ) ≤ L ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h7 : L ^ (-2 : ℝ) * L ^ (1 / 2 : ℝ) = L ^ (-(3 / 2) : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
      have h8 : L ^ (-2 : ℝ) * Real.log L ≤ 2 * L ^ (-(3 / 2) : ℝ) := by
        calc _ ≤ L ^ (-2 : ℝ) * (2 * L ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = 2 * (L ^ (-2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [h7]
      calc _ ≤ CE * (2 * L ^ (-(3 / 2) : ℝ) + L ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left (add_le_add h8 h6) hCE
        _ = _ := by ring
    · rw [hno rfl, zero_mul]; positivity
  obtain ⟨cκ, hcκ, CN, hCN, Hmain⟩ := far_bc_57c hd S hc hC hP hPP hp₀ hband (ℓ := d) le_rfl hκ₁ hC₀ x hχ hne
    (by linarith : 0 < 2 * r) hv hpd (fun a h => by simp at h) hCB H1 H2'
  refine ⟨cκ, hcκ, CN ^ q, by positivity, ?_⟩
  intro L κ
  have eLn : ∀ n : ℕ, L n = Real.log n / d := fun n => by simp only [L]; ring
  have hexp : ∀ n : ℕ, 1 ≤ n → exp (d * L n) = n := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [eLn, mul_div_cancel₀ _ hd0.ne', Real.exp_log hn0]
  have hLt : Tendsto L atTop atTop := hlogt.congr fun n => (eLn n).symm
  have hκe : ∀ n, κ n = n * L n ^ (-((κ₁ + 2) * d + 2)) := fun n => by simp only [κ]; congr 2; ring
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      pC (SigP none f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t ≤
        ENNReal.ofReal (CN ^ q * L n ^ (((κ₁ + 2) * d + 4) * q) * exp (t / 2 - cκ * κ n)) := by
    filter_upwards [Hmain, hLt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h1 h2 h3 t ht
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
    have hL0 : 0 < L n := by linarith
    have h4 := h1 t ht
    rw [← eLn n, hexp n h3, div_self hn0.ne', one_mul] at h4
    refine h4.trans (le_of_eq ?_)
    rw [hκe, div_pow, ← Real.rpow_natCast (L n ^ (-((κ₁ + 2) * d + 4))) q, ← Real.rpow_mul hL0.le, neg_mul, Real.rpow_neg hL0.le, div_inv_eq_mul]
  exact hbound

/-- **`cor:far`(c): measurement error.** The noise variance is the coordinate `a` of `p`; `β₀ = p₀ iβ`, `N_n = n^{1/(2β₀)}`,
`L = log N_n`. The design satisfies the fill-distance hypothesis of `prop:nlorders`, or `ass:nlregular` with a degree `m` such that
`2m+2+d > 2(β₊+1)`. -/
theorem cor_far_c_57c (hd : 1 ≤ d) {q : ℕ} {iβ a : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ (some a) P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') (hσ : ∀ p ∈ P, 0 < p a) {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P)
    (hband : BandK iβ P f p₀)
    {C₀ : ℝ} (hC₀ : 2 ≤ C₀) {D : Set (EuclideanSpace ℝ (Fin d))} {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
    (hdes : FillDesign D ∅ x ∨ ∃ (K₁ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ), IsCompact K₁ ∧
      2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d ∧ NlRegDesign D K₁ (p₀ iβ) m x) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ),
      let N : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / (2 * p₀ iβ))
      let L : ℕ → ℝ := fun n => Real.log (N n)
      let κ : ℕ → ℝ := fun n => N n ^ d * L n ^ (-((kap1 d βlo + 2) * d) - 2)
      (∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
        pC (SigP (some a) f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t ≤
          ENNReal.ofReal ((n : ℝ) ^ CN * exp (t / 2 - cκ * κ n))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hβ := S.βlo_gt
  have hr1 := (S.range p₀ (hPP hp₀)).1
  have hr2 := (S.range p₀ (hPP hp₀)).2
  have hbm : 0 < bMin d βlo := by unfold bMin; linarith
  have hbm2 : bMin d βlo ≤ 2 * p₀ iβ := by unfold bMin; linarith
  have hκ₁ : 0 < kap1 d βlo := by unfold kap1; positivity
  have hκb : kap1 d βlo * bMin d βlo = 2 := by unfold kap1; field_simp
  generalize kap1 d βlo = κ₁ at *
  have hκ₃ : 0 < (κ₁ + 2) * d + 4 := by positivity
  have hSg0 := S.classGb hc hC (hPP hp₀)
  have hβ₀ : 0 < p₀ iβ := by linarith
  have hℓ : (d : ℝ) ≤ 2 * p₀ iβ := by linarith
  have hℓ0 : 0 < 2 * p₀ iβ := by linarith
  have hdℓ : (d : ℝ) < 2 * p₀ iβ := by linarith
  -- design
  obtain ⟨K₁, m, hK₁, hm2, hdes', U, hU, hUne, hUK⟩ : ∃ (K₁ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ), IsCompact K₁ ∧
      2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d ∧
      ((FillDesign D K₁ x ∧ (d : ℝ) / (2 * p₀ iβ) < (m + 1) * (1 / d - 1 / (2 * p₀ iβ))) ∨ NlRegDesign D K₁ (p₀ iβ) m x) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ U.Nonempty ∧ U ⊆ K₁ := by
    rcases hdes with ⟨K₂, hK₂, hK₂D, hK₂i, -, Cf, hfill⟩ | ⟨K₁, m, hK₁, hm2, h⟩
    · obtain ⟨c₀, r, hr, hball, -⟩ := exists_ball_taper isOpen_interior hK₂i
      have hgap : 0 < 1 / (d : ℝ) - 1 / (2 * p₀ iβ) := sub_pos.2 (one_div_lt_one_div_of_lt hd0 hdℓ)
      obtain ⟨m, hm⟩ := exists_nat_ge (max (βhi + 1) ((d : ℝ) / (2 * p₀ iβ) / (1 / (d : ℝ) - 1 / (2 * p₀ iβ))))
      refine ⟨closedBall c₀ r, m, isCompact_closedBall _ _, ?_, Or.inl ⟨⟨K₂, hK₂, hK₂D, hK₂i, hball, Cf, hfill⟩, ?_⟩,
        ball c₀ r, isOpen_ball, ⟨c₀, mem_ball_self hr⟩, ball_subset_closedBall⟩
      · have := (le_max_left _ _).trans hm; linarith
      · have := (le_max_right _ _).trans hm
        rw [div_le_iff₀ hgap] at this
        linarith
    · exact ⟨K₁, m, hK₁, hm2, Or.inr h, interior K₁, isOpen_interior, h.2.2.2.2.1, interior_subset⟩
  obtain ⟨c₀, r, hr, hball, χ, hχ, hne, hsupp, hχ0⟩ := exists_ball_taper hU hUne
  have hχK : ∀ y, y ∉ K₁ → χ y = 0 := fun y hy => hχ0 y fun h => hy (hUK (hball h))
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 := ⟨e0 (by omega), by simp [e0]⟩
  -- noise
  obtain ⟨σlo, hσlo, hσle⟩ : ∃ σlo > (0 : ℝ), ∀ p ∈ P, σlo ≤ p a := by
    obtain ⟨p, hp, hmin⟩ := hP.exists_isMinOn ⟨p₀, hp₀⟩ (continuous_apply a).continuousOn
    exact ⟨p a, hσ p hp, fun p' hp' => hmin hp'⟩
  have hpd : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, (SigP (some a) f (x n) p).PosDef := by
    refine Eventually.of_forall fun n p hp => ?_
    unfold SigP
    exact PosDef.posSemidef_add (specCov_posSemidef (x n) (fun ω => (S.pos hc (hPP hp) ω).le) (S.integrable hc hC (hPP hp)))
      (PosDef.one.smul (hσ p hp))
  have hc1 : 0 < c * exp (-1) := by positivity
  have hC1 : 0 < C * exp 1 + (C + 1) := by positivity
  -- (FR1)
  obtain ⟨ρ₀, hρ₀, Hs⟩ := far_brackets_iii_noise_56c (d := d) (βhi := βhi) iβ hc hC hβ hσlo
  obtain ⟨n₀, Hs⟩ := Hs 1 one_pos
  have hno : ∀ b, some a = some b → ∀ p ∈ P, σlo ≤ p b := by
    intro b hb p hp; cases hb; exact hσle p hp
  obtain ⟨CB, hCB, H1⟩ := fr1_bc (P := P) S hc hC (ℓ := 2 * p₀ iβ) hℓ hκ₃ x (σlo := σlo) hσlo hno hρ₀
    (Cl := 1) (by
      filter_upwards [eventually_ge_atTop n₀] with n h2 pQ hpQ ρ hρ hρ' hcube
      exact Hs (some a) P' f S pQ ρ hρ hρ' hcube ⟨a, rfl, hσle pQ hpQ⟩ n h2 (x n))
  have hlogt : Tendsto (fun n : ℕ => Real.log n / (2 * p₀ iβ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hℓ0
  have eLog : ∀ n : ℕ, 1 ≤ n → Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ))) = Real.log n / (2 * p₀ iβ) := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.log_rpow hn0]; ring
  -- (FR2)
  have H2' : ∀ Smax : ℝ, 0 ≤ Smax → ∃ CE' ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      StatOK (some a) βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) χ (2 * r) v (f p₀) Smax (x n) (Real.log n / (2 * p₀ iβ))
        (((Real.log n / (2 * p₀ iβ)) ^ κ₁)⁻¹ * exp (Real.log n / (2 * p₀ iβ)))
        (CE' * (Real.log n / (2 * p₀ iβ)) ^ (-(3 / 2) : ℝ)) := by
    intro Smax hSm
    obtain ⟨CW, κ₀, δ, hδ, CE, hCE, H2⟩ := lem_nlsparse_a_paper_56c hd hc1 hC1 hβ hr1 hr2 hχ hne _
      (by linarith : 0 < 2 * r) hsupp hv hK₁ hχK m hm2 hdes' κ₁ (κ₂ := 2) two_pos Smax hSm
    refine ⟨CE, hCE, ?_⟩
    filter_upwards [H2, hlogt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n ⟨⟨k, e, u, h, κ, hA⟩, h2⟩ hL1 hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨h3, -, h4⟩ := h2 k e u h κ hA
    have h4 := h4 (f p₀) hSg0
    have eK : (n : ℝ) ^ (1 / (2 * p₀ iβ)) / Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ))) ^ κ₁ =
        (Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ))) ^ κ₁)⁻¹ * exp (Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ)))) := by
      rw [Real.exp_log (by positivity)]; ring
    rw [← eLog n hn1] at hL1 ⊢
    rw [eK] at h3 h4
    set L := Real.log ((n : ℝ) ^ (1 / (2 * p₀ iβ)))
    have hL0 : 0 < L := by linarith
    refine ⟨statX χ (2 * r) ⌈L ^ 2⌉₊ (KR (2 * r) ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v) u * selM e, fun g hg => ?_,
      fun s2 h0 h1 _ => ?_⟩
    · rw [nrmW_selM, specCov_submatrix]
      exact (h3 g hg).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) hCE)
    · rw [nrmW_selM, Matrix.submatrix_one e hA.inj]
      refine (h4 s2 h0 h1).trans (mul_le_mul_of_nonneg_left ?_ hCE)
      rw [← Real.rpow_mul hL0.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have := mul_le_mul_of_nonneg_left hbm2 hκ₁.le
      linarith
  obtain ⟨cκ, hcκ, CN, hCN, Hmain⟩ := far_bc_57c hd S hc hC hP hPP hp₀ hband (ℓ := 2 * p₀ iβ) hℓ hκ₁ hC₀ x hχ hne
    (by linarith : 0 < 2 * r) hv hpd (fun b h p hp => by cases h; exact (hσ p hp).le) hCB H1 H2'
  refine ⟨cκ, hcκ, 3 * q + 1, by positivity, ?_⟩
  intro N L κ
  have eLn : ∀ n : ℕ, 1 ≤ n → L n = Real.log n / (2 * p₀ iβ) := eLog
  have hN0 : ∀ n : ℕ, 1 ≤ n → 0 < N n := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact Real.rpow_pos_of_pos hn0 _
  have hexp : ∀ n : ℕ, 1 ≤ n → exp (d * L n) = N n ^ d := fun n hn => by
    rw [Real.exp_natCast_mul]; congr 1; exact Real.exp_log (hN0 n hn)
  have hLt : Tendsto L atTop atTop :=
    hlogt.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn using (eLn n hn).symm)
  have hκe : ∀ n, κ n = N n ^ d * L n ^ (-((κ₁ + 2) * d + 2)) := fun n => by simp only [κ]; congr 2; ring
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      pC (SigP (some a) f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t ≤
        ENNReal.ofReal ((n : ℝ) ^ (3 * (q : ℝ) + 1) * exp (t / 2 - cκ * κ n)) := by
    filter_upwards [Hmain, hLt.eventually_ge_atTop 1, eventually_ge_atTop 1, eventually_ge_atTop ⌈CN⌉₊,
      hLt.eventually (ev_rpow_exp ((κ₁ + 2) * d + 4) (ε := 1) one_pos)] with n h1 h2 h3 h5 h6 t ht
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
    have hn0 : (0 : ℝ) < n := by linarith
    have hL0 : 0 < L n := by linarith
    have hCNn : CN ≤ n := Nat.ceil_le.1 h5
    have h4 := h1 t ht
    rw [← eLn n h3, hκe, ← hexp n h3] at *
    refine h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le))
    have hexL : exp (L n) ≤ exp (d * L n) := exp_le_exp.2 (by nlinarith)
    have h7 : L n ^ ((κ₁ + 2) * d + 4) ≤ exp (d * L n) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h6
      exact h6.trans hexL
    have h8 : CN / (exp (d * L n) / n * L n ^ (-((κ₁ + 2) * d + 4))) ≤ (n : ℝ) ^ 3 := by
      have hx := exp_pos (d * L n)
      have hp : 0 < L n ^ ((κ₁ + 2) * d + 4) := by positivity
      rw [Real.rpow_neg hL0.le, div_le_iff₀ (by positivity)]
      have e1 : (n : ℝ) ^ 3 * (exp (d * L n) / n * (L n ^ ((κ₁ + 2) * d + 4))⁻¹) =
          (n : ℝ) ^ 2 * (exp (d * L n) / L n ^ ((κ₁ + 2) * d + 4)) := by field_simp
      rw [e1]
      have h9 : 1 ≤ exp (d * L n) / L n ^ ((κ₁ + 2) * d + 4) := (one_le_div hp).2 h7
      nlinarith [mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
    have hx := exp_pos (d * L n)
    calc _ ≤ ((n : ℝ) ^ 3) ^ q := pow_le_pow_left₀ (by positivity) h8 q
      _ = (n : ℝ) ^ (3 * (q : ℝ)) := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact hbound

/-- `prop:far` on the grid at one `h`. -/
lemma far_a_one_57c {q : ℕ} {iβ : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ none P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective t) {A : Set (Fin q → ℝ)} (hA : A ⊆ P) (s : Finset (Fin q → ℝ)) (hs1 : ∀ Q ∈ s, Q ∈ A) {ρ : ℝ}
    (hs2 : A ⊆ ⋃ Q ∈ s, cube Q ρ) {h δ ε c₀ L : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (hI : ∀ Q ∈ s, ∀ p ∈ cube Q ρ, (SigP none f t p - SigBr none f t Q (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
      (SigBr none f t Q (C4 q C * ρ) ρ - SigP none f t p).PosSemidef)
    (hII1 : ∀ Q ∈ s, ∀ ω, |Real.log (foldEu h (br f Q (C4 q C * ρ)) ω) - Real.log (foldEu h (f Q) ω)| ≤ δ)
    (hII2 : ∀ Q ∈ s, (exp δ • SigBr none f t Q (-(C4 q C * ρ)) (-ρ) - SigBr none f t Q (C4 q C * ρ) ρ).PosSemidef ∧
      (SigBr none f t Q (-(C4 q C * ρ)) (-ρ)).PosDef ∧ (SigBr none f t Q (C4 q C * ρ) ρ).PosDef)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < kapG χ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (W : Matrix (K ⊕ K) (Fin n) ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    (hbr : ∀ Q ∈ s, ∀ ω, 0 < foldEu h (br f Q (C4 q C * ρ)) ω)
    (hN₀ : ‖nrmW (nomOn (fun k => kapG χ * foldEu h (f p₀) k) K) W (specCov volume t (f p₀)) - 1‖ ≤ ε)
    (hN : ∀ Q ∈ s, ‖nrmW (nomOn (fun k => kapG χ * foldEu h (br f Q (C4 q C * ρ)) k) K) W
      (specCov volume t (br f Q (C4 q C * ρ))) - 1‖ ≤ ε)
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (Real.log (foldEu h (f Q) k / foldEu h (f p₀) k) ^ 2) 1) (u : ℝ) :
    pC (SigP none f t) p₀ A u ≤ ENNReal.ofReal (s.card * exp (u / 2 + n * δ / 4 +
      cA * (2 * K.card) * δ + CA * (2 * K.card) * (ε + 0) ^ 2 - cA * c₀ * (2 * K.card) / L ^ 2)) := by
  have hβl := S.βlo_gt
  have hc2 : 0 < c * exp (-1) := by positivity
  have hC2 : 0 < C * exp 1 + (C + 1) := by positivity
  have hFp : ∀ p ∈ P, ∀ ω, 0 < foldEu h (f p) ω := fun p hp ω =>
    (S.classGb hc hC (hPP hp)).foldEu_pos hc2 hC2 (by linarith [(S.range p (hPP hp)).1]) hh ω
  have hpd : ∀ p ∈ P, (SigP none f t p).PosDef := fun p hp => by
    have := specCov_posDef hinj (S.integrable hc hC (hPP hp)) (S.pos hc (hPP hp))
    unfold SigP; simpa [nvar] using this
  exact far_main_one_57c (Sig := SigP none f t) (p₀ := p₀) (P := P) (A := A) hA hp₀ hpd s (fun Q => cube Q ρ) hs2
    (Sm := fun Q => SigBr none f t Q (-(C4 q C * ρ)) (-ρ)) (Ssig := fun Q => specCov volume t (br f Q (C4 q C * ρ)))
    (sQ := fun Q => sBr none Q ρ) (S₀sig := specCov volume t (f p₀)) (s₀ := nvar none p₀) rfl le_rfl
    (fun Q hQ => le_rfl) (fun Q hQ => by
      show (_)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, specCov_symm]) (fun Q hQ => (hII2 Q hQ).2.1)
    (δ := δ) (δ' := δ) (ε := ε) (ε' := 0) (c₀ := c₀) (L := L) hδ hε0 le_rfl (by linarith)
    (fun Q hQ p hp _ => (hI Q hQ p hp).1) (fun Q hQ p hp _ => (hI Q hQ p hp).2) (fun Q hQ => (hII2 Q hQ).1)
    (fun Q hQ => (hII2 Q hQ).2.2) K W (D₀ := fun k => kapG χ * foldEu h (f p₀) k)
    (DQ := fun Q k => kapG χ * foldEu h (br f Q (C4 q C * ρ)) k)
    (fun k => mul_pos hκ (hFp p₀ hp₀ k)) (fun Q hQ k => mul_pos hκ (hbr Q hQ k)) hN₀ hN
    (le_of_eq (zero_mul _)) (fun Q hQ => le_of_eq (zero_mul _))
    (fun Q k => Real.log (foldEu h (f Q) k / foldEu h (f p₀) k)) (fun Q hQ k hk => by
      have p1 := hFp Q (hA (hs1 Q hQ)) k
      have p2 := hFp p₀ hp₀ k
      have p3 := hbr Q hQ k
      rw [mul_div_mul_left _ _ hκ.ne', Real.log_div p3.ne' p2.ne', Real.log_div p1.ne' p2.ne', sub_sub_sub_cancel_right]
      exact hII1 Q hQ k) hsep u

set_option maxHeartbeats 1000000 in
/-- **`cor:far`(a): grids** `G_h = hℤ^d ∩ D`, `D` bounded with nonempty interior, no noise, `L = log(1/h)`. -/
theorem cor_far_a_57c (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ none P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) (hband : BandGrid iβ P f p₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    {n : ℝ → ℕ} {t : ∀ h, Fin (n h) → EuclideanSpace ℝ (Fin d)} (ht : ∀ᶠ h in 𝓝[>] 0, IsGrid D h (t h)) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ),
      let L : ℝ → ℝ := fun h => Real.log (1 / h)
      let κ : ℝ → ℝ := fun h => n h / L h ^ (2 * d + 2)
      (∀ᶠ h in 𝓝[>] 0, ∀ u : ℝ, 0 ≤ u →
        pC (SigP none f (t h)) p₀ (Pfar iβ P p₀ C₀ (L h)) u ≤
          ENNReal.ofReal (CN * L h ^ ((2 * d + 3) * q) * exp (u / 2 - cκ * κ h))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hβ := S.βlo_gt
  have hr0 := S.range p₀ (hPP hp₀)
  have hlh : βlo ≤ βhi := hr0.1.trans hr0.2
  have hbml : (d : ℝ) / 2 < bMin d βlo := by unfold bMin; linarith
  obtain ⟨c₀, r, hr, hball, χ, hχ, hne, hsupp, hχ0⟩ := exists_ball_taper isOpen_interior hDi
  have hχD : tsupport χ ⊆ interior D := by
    refine subset_trans (closure_minimal (fun y hy => ?_) isClosed_closedBall) hball
    by_contra h; exact hy (hχ0 y h)
  have hLχ : (0 : ℝ) < 1 := one_pos
  have hκG : 0 < kapG χ := by
    have h1 : twoKappa χ / 2 = kapG χ := rfl
    have := twoKappa_pos hχ hne
    rw [← h1]; positivity
  -- constants
  obtain ⟨cn, hcn, hn1, hhn1, Hn1⟩ := grid_card_lower hDi
  obtain ⟨Cn, hCn, Hn2⟩ := grid_card_upper hDb
  obtain ⟨m₀, hm₀, cs0, hcs0, Hsep⟩ := grid_sep hd S hc hC hPP hp₀ hband hC₀ hLχ
  obtain ⟨ρa, hρa, _, _, _, _, HI⟩ := far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨ρb, hρb, C', hC', HII⟩ := far_brackets_ii_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨ρm, hρm, c₁, hc₁, C₁, hC₁, Hm⟩ := RevM_mem (d := d) (βhi := βhi) iβ hc hC hβ
  obtain ⟨ρv, hρv, Rb, hRb, Hcov⟩ := far_cover_56c hP S.isOpen hPP
  have hc2 : 0 < min c c₁ := lt_min hc hc₁
  have hC2 : 0 < max C C₁ := lt_max_of_lt_left hC
  obtain ⟨Ce, hCe, HN⟩ := grid_fr2 hd hc2 hC2 hβ hlh hχ hne hχD hLχ
  have hcA : 0 < cA := cA_pos
  obtain ⟨cs, hcsd⟩ : ∃ cs, cs = cA * cs0 * m₀ / (2 * Cn * C') := ⟨_, rfl⟩
  have hcs : 0 < cs := by rw [hcsd]; positivity
  refine ⟨cA * cs0 * m₀ / (2 * Cn), by positivity, (4 * Rb / cs + 2) ^ q, by positivity, ?_⟩
  intro L κ
  have hLt : Tendsto L (𝓝[>] 0) atTop := tendsto_logInv
  have hinj : ∀ h, 0 < h → IsGrid D h (t h) → Function.Injective (t h) := by
    rintro h hh ⟨m, hm, hte, -⟩ i j e
    rw [hte, hte] at e
    have e2 := smul_right_injective _ hh.ne' e
    refine hm (funext fun l => ?_)
    have := congrFun (congrArg WithLp.ofLp e2) l
    simpa [zE] using this
  have hbound : ∀ᶠ h in 𝓝[>] 0, ∀ u : ℝ, 0 ≤ u →
      pC (SigP none f (t h)) p₀ (Pfar iβ P p₀ C₀ (L h)) u ≤
        ENNReal.ofReal ((4 * Rb / cs + 2) ^ q * L h ^ ((2 * d + 3) * q) * exp (u / 2 - cA * cs0 * m₀ / (2 * Cn) * κ h)) := by
    filter_upwards [self_mem_nhdsWithin, ht, Hsep, HN, (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iic_mem_nhds one_pos),
      hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop (cs / min (min ρa ρb) (min ρm ρv)),
      hLt.eventually_ge_atTop (8 * C' * cs / cs0), hLt.eventually_ge_atTop (8 * CA * Ce ^ 2 / (cA * cs0)),
      hLt.eventually_ge_atTop (20 * Ce)] with h hh hg hsep hN hh1 hL1 e0 e1 e2 e3 u _
    have hh0 : 0 < h := hh
    have hh1 : h ≤ 1 := hh1
    have hLd : Real.log (1 / h) = L h := rfl
    simp only [hLd] at hsep
    rw [hLd] at hN
    obtain ⟨hsep1, hsep2⟩ := hsep
    have hκh : κ h = n h / L h ^ (2 * d + 2) := rfl
    rw [hκh]
    have hn2 := Hn2 h hh0 hh1 (n h) (t h) hg
    have hti := hinj h hh0 hg
    have hlat : ∀ i, ∃ m : Fin d → ℤ, t h i = WithLp.toLp 2 (h • intVec m) := by
      obtain ⟨m, -, hte, -⟩ := hg
      exact fun i => ⟨m i, hte i⟩
    have hN := hN (n h) (t h) hg
    generalize L h = Λ at *
    have hΛ0 : 0 < Λ := by linarith
    obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = cs / Λ ^ (2 * d + 3) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by rw [hρd]; positivity
    have hρle : ρ ≤ min (min ρa ρb) (min ρm ρv) := by
      have hmn : 0 < min (min ρa ρb) (min ρm ρv) := lt_min (lt_min hρa hρb) (lt_min hρm hρv)
      rw [div_le_iff₀ hmn] at e0
      rw [hρd, div_le_iff₀ (by positivity), mul_comm]
      refine e0.trans (mul_le_mul_of_nonneg_right ?_ hmn.le)
      exact le_self_pow₀ hL1 (by omega)
    have r1 := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have r2 := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have r3 := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have r4 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hAP : Pfar iβ P p₀ C₀ Λ ⊆ P := fun p hp => hp.1
    obtain ⟨s, hs1, hs2, hs3⟩ := Hcov _ hAP ρ hρ0 r4
    have hε : Ce / Λ ^ 2 ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hfcl : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c' C'', min c c₁ ≤ c' → C'' ≤ max C C₁ → ClassGh d βlo βhi c' C'' g →
        ClassGh d βlo βhi (min c c₁) (max C C₁) g := fun g c' C'' h1 h2 ⟨b, h3, h4, h5⟩ => ⟨b, h3, h4, h5.mono h1 h2⟩
    have hbrG : ∀ Q ∈ s, ClassGh d βlo βhi (min c c₁) (max C C₁) (br f Q (C4 q C * ρ)) := fun Q hQ =>
      hfcl _ _ _ (min_le_right _ _) (le_max_right _ _) ((Hm none P' f S).2 Q ρ hρ0 r3 (hs1 Q hQ).2)
    have hf0G : ClassGh d βlo βhi (min c c₁) (max C C₁) (f p₀) :=
      hfcl _ _ _ (min_le_left _ _) (le_max_left _ _) ((Hm none P' f S).1 p₀ (hPP hp₀))
    have hII := fun Q (hQ : Q ∈ s) => HII P' f S Q ρ hρ0 r2 (hs1 Q hQ).2 h hh0 (hLd ▸ hL1)
    rw [hLd] at hII
    have hmain := far_a_one_57c S hc hC hPP hp₀ hti hAP s (fun Q hQ => (hs1 Q hQ).1) hs2 hh0
      (δ := C' * ρ * Λ) (ε := Ce / Λ ^ 2) (c₀ := cs0) (L := Λ) (by positivity)
      (fun Q hQ => (HI none P' f S Q ρ hρ0 r1 (hs1 Q hQ).2).2.1 (n h) (t h)) (fun Q hQ => (hII Q hQ).2.1)
      (fun Q hQ => by
        obtain ⟨g1, -, g3, g4⟩ := (hII Q hQ).2.2 (n h) (t h) hti hlat
        exact ⟨g1, g3, g4⟩) hκG (KG d 1 ⌈Λ ^ 2⌉₊ h) (statG χ h (KG d 1 ⌈Λ ^ 2⌉₊ h) (t h)) (by positivity) hε
      (fun Q hQ ω => by
        obtain ⟨b, h3, h4, h5⟩ := hbrG Q hQ
        exact h5.foldEu_pos hc2 hC2 (by linarith) hh0 ω)
      (hN _ hf0G) (fun Q hQ => hN _ (hbrG Q hQ)) (fun Q hQ => hsep2 Q (hs1 Q hQ).1.1 (hs1 Q hQ).1.2) u
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨b1, b2⟩ := grid_final hd (nn := (n h : ℝ)) (X := (1 / h) ^ d) (ε := Ce / Λ ^ 2) (Ce := Ce) hm₀ hcs0 hCn hC' hcsd hL1
      (by positivity) (Nat.cast_nonneg _) hn2 hsep1 hρd (by positivity) le_rfl e1 e2
    refine (exp_budget (Nat.cast_nonneg _) b1 b2).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rw [pow_mul, ← mul_pow]
    refine hs3.trans (pow_le_pow_left₀ (by positivity) ?_ q)
    have h1 : (1 : ℝ) ≤ Λ ^ (2 * d + 3) := one_le_pow₀ hL1
    have e : 4 * Rb / ρ = 4 * Rb / cs * Λ ^ (2 * d + 3) := by rw [hρd]; field_simp
    rw [e, add_mul]; linarith
  exact hbound

end MLEJets.Far56c
