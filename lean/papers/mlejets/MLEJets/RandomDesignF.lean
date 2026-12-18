import MLEJets.RandomDesignInfo
import MLEJets.GdhsPaper
import GaussianLean.Traces.DesignInfoRate
import AsymptoticStats.DistinctPoints

/-!
# `prop:random` (Random designs), fully (round 26b)

On `ℝ^d` (`Freq d`, `d ≥ 1`), `D` bounded, `f` with `ass:tr-density`(i) (positive, even, measurable, integrable,
ratio bound `f(ω) ≤ C_F(1+|ζ|)^M f(ω-ζ)`), score `s` measurable with `|s| ≤ B(1+|ω|)^{-γ}`, `0 ≤ 2γ < d`,
`α = 1 - 2γ/d`. `U_0, U_1, …` i.i.d. with values in `D` and atomless law (e.g. uniform in `D`), `T_n = {U_i : i < n}`,
`a_n = n^{-α}Z(T_n)`, `b_n = n^{-α}Z^eff(T_n)` (`Z = infoSet`, `Z^eff = effSet`, `τ` the only nuisance).

* `design_bounds`: `lem:gdhs`(a),(d) for the concrete design measure: `|∫s dμ_T| ≤ KBk^{1-γ/d}c₁`,
  `Φ(T) = ∫s²dμ_T ≤ KB²k^{1-2γ/d}c₂` (from `gdhs_d_paper`, `abs_integral_mul_gramDens_le`);
* `phiSet_le_card`: `Φ(T) ≤ C_Φ|T|^α` (the bound `hΦle`);
* `rate_arith`, `effSet_rate`: `ΔZ^eff ≤ 2ΔΦ + 2C'n^{α-1}` on distinct points (`|c'| ≤ C(n-1)^{-γ/d}`,
  library `effSet_sub_rate`);
* `prop_random_F`: **`prop:random`** (a)–(d), with the in-probability statement of (c) for other designs.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.RandomDesignF

open MeasureTheory Filter Topology ProbabilityTheory GaussianLean AsymptoticStats MLEJets.RandomDesigns
  MLEJets.RandomDesignInfo Metric Module
open scoped ENNReal

variable {d : ℕ} [Nontrivial (Freq d)]

lemma sq_bound {s : Freq d → ℝ} {B γ : ℝ} (hs : ∀ ω, |s ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) (ω : Freq d) :
    |s ω ^ 2| ≤ B ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ)) := by
  rw [abs_of_nonneg (sq_nonneg _), show (1 + ‖ω‖) ^ (-(2 * γ)) = ((1 + ‖ω‖) ^ (-γ)) ^ 2 by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf]
  calc s ω ^ 2 = |s ω| ^ 2 := (sq_abs _).symm
    _ ≤ (B * (1 + ‖ω‖) ^ (-γ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hs ω) 2
    _ = _ := by ring

lemma s_bound {s : Freq d → ℝ} {B γ : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hs : ∀ ω, |s ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) (ω : Freq d) : |s ω| ≤ B :=
  (hs ω).trans (mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
    (by linarith)))

/-- **`lem:gdhs`(a),(d) for the concrete design measure.** -/
theorem design_bounds {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF Mr : ℝ) (hCF : 0 ≤ CF) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ Mr * f (ω - ζ)) →
      ∀ {s : Freq d → ℝ} {γ B : ℝ}, Measurable s → 0 ≤ γ → 2 * γ < finrank ℝ (Freq d) → 0 ≤ B →
      (∀ ω, |s ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
      ∀ {k : ℕ} (x : Fin k → Freq d), Function.Injective x → (∀ j, x j ∈ D) → 1 ≤ k →
      |traceFin volume f s x| ≤
          K * (B * ((k : ℝ) ^ (1 - γ / finrank ℝ (Freq d)) * Taper.ballRpowConst (Freq d) (-γ))) ∧
        phiFin volume f s x ≤
          K * (B ^ 2 * ((k : ℝ) ^ (1 - 2 * γ / finrank ℝ (Freq d)) *
            Taper.ballRpowConst (Freq d) (-(2 * γ)))) := by
  obtain ⟨C₀, hC₀, h⟩ := MLEJets.Gdhs.gdhs_d_paper hD CF Mr hCF
  set Kc := max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹
  have hKc : Kc ≠ ∞ := max_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (measure_ball_pos volume (0 : Freq d) one_pos).ne')
  refine ⟨Kc.toReal, ENNReal.toReal_nonneg, fun f hpos hfe hfm hfi hr s γ B hsm hγ hγd hB hs k x hx hxD hk => ?_⟩
  have H := designHyp_freq hpos hfi hsm (s_bound hγ hB hs)
  have hh := h f hpos hfe hfm hfi hr x hx hxD hk
  have hKe : Kc = ENNReal.ofReal Kc.toReal := (ENNReal.ofReal_toReal hKc).symm
  have hc1 : 0 ≤ Taper.ballRpowConst (Freq d) (-γ) := ENNReal.toReal_nonneg
  have hc2 : 0 ≤ Taper.ballRpowConst (Freq d) (-(2 * γ)) := ENNReal.toReal_nonneg
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hpos ω).le
  constructor
  · have a := abs_integral_mul_gramDens_le x hf0 hfi hfm hsm
    have b := hh.2.1 s hγ (by linarith) hB hs
    rw [← traceFin_eq_integral H] at a
    have c := a.trans b
    rw [hKe, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at c
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 c
  · have a := abs_integral_mul_gramDens_le x hf0 hfi hfm (hsm.pow_const 2)
    have b := hh.2.1 (fun ω => s ω ^ 2) (by linarith) hγd (sq_nonneg B) (sq_bound hs)
    rw [← phiFin_eq_integral H] at a
    have c := a.trans b
    rw [hKe, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at c
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 c)

/-- The arithmetic of the rate: `|t| ≤ Ak^{1-e}`, `k ≥ 1`, `n = k + 1`, `0 ≤ 2e ≤ 1` give
`(t/k)² ≤ 2A²n^{-2e}`. -/
lemma rate_arith {k n A e t : ℝ} (hk : 1 ≤ k) (hn : n = k + 1) (hA : 0 ≤ A) (he0 : 0 ≤ e) (he1 : 2 * e ≤ 1)
    (ht : |t| ≤ A * k ^ (1 - e)) : (t / k) ^ 2 ≤ 2 * A ^ 2 * n ^ (-(2 * e)) := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : |t / k| ≤ A * k ^ (-e) := by
    rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0, mul_assoc, ← Real.rpow_add_one hk0.ne']
    simpa [sub_eq_neg_add] using ht
  have h2 : (t / k) ^ 2 ≤ A ^ 2 * k ^ (-(2 * e)) := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast hk0.le]; ring_nf
  have h3 : k ^ (-(2 * e)) ≤ (n / 2) ^ (-(2 * e)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hn]; linarith) (by linarith)
  have h4 : (n / 2) ^ (-(2 * e)) = n ^ (-(2 * e)) * 2 ^ (2 * e) := by
    rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have h5 : (2 : ℝ) ^ (2 * e) ≤ 2 := by
    calc (2 : ℝ) ^ (2 * e) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
      _ = 2 := Real.rpow_one 2
  have hnp : 0 ≤ n ^ (-(2 * e)) := Real.rpow_nonneg hn0.le _
  calc (t / k) ^ 2 ≤ A ^ 2 * k ^ (-(2 * e)) := h2
    _ ≤ A ^ 2 * (n ^ (-(2 * e)) * 2 ^ (2 * e)) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg A)
    _ ≤ A ^ 2 * (n ^ (-(2 * e)) * 2) := by gcongr
    _ = 2 * A ^ 2 * n ^ (-(2 * e)) := by ring

/-- Image of the first `m` points of `u`. -/
abbrev img (u : ℕ → Freq d) (m : ℕ) : Finset (Freq d) := Finset.univ.image fun i : Fin m => u i

lemma img_mem {u : ℕ → Freq d} {D : Set (Freq d)} (hu : ∀ i, u i ∈ D) (m : ℕ) : ∀ p ∈ img u m, p ∈ D := by
  intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp; exact hu i

lemma img_card_le (u : ℕ → Freq d) (m : ℕ) : (img u m).card ≤ m :=
  Finset.card_image_le.trans (by simp)

lemma img_card_inj {u : ℕ → Freq d} (hu : Function.Injective u) (m : ℕ) : (img u m).card = m := by
  simp only [img]
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin m => u i) from
    hu.comp Fin.val_injective)]
  simp

lemma img_sub (u : ℕ → Freq d) {m n : ℕ} (h : m ≤ n) : img u m ⊆ img u n := by
  intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
  exact Finset.mem_image.2 ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩

/-- **`prop:random`** (Random designs), all parts. There is `M` depending only on `B`, `γ`, `d`, `D` and the
constants `C_F`, `M` of `ass:tr-density`(i) such that, for every such `f`, `s` and every sequence of i.i.d. points
of `D` with an atomless law (e.g. uniform in `D`), with `a_n = n^{-α}F(T_n)`, `b_n = n^{-α}F^eff(T_n)`:
(a) `0 ≤ b_n ≤ a_n ≤ M` for every `n` and every realisation;
(b) a.s. `limsup a_n = limsup Ea_n`, `liminf a_n = liminf Ea_n`, and the same for `b_n`;
(c) `a_n → L` a.s. iff `Ea_n → L` (same for `b_n`), and then for every family `W_n` of `n` points with the law of
`(U_0,…,U_{n-1})` (jointly distributed in any way), the corresponding quantity converges to `L` in probability;
(d) for every functional `0 ≤ G ≤ F` of the design (the efficient information for any nuisance set), `limsup` and
`liminf` of `n^{-α}G(T_n)` are a.s. constants in `[0,M]`. -/
theorem prop_random_F {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF Mr : ℝ) (hCF : 0 ≤ CF) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hγd : 2 * γ < finrank ℝ (Freq d)) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f s : Freq d → ℝ), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ Mr * f (ω - ζ)) → Measurable s →
      (∀ ω, |s ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → Freq d),
      (∀ i, Measurable (U i)) → iIndepFun U P → (∀ i, IdentDistrib (U i) (U 0) P P) →
      (∀ i ω, U i ω ∈ D) → (∀ x, P (U 0 ⁻¹' {x}) = 0) →
      let α := 1 - 2 * γ / finrank ℝ (Freq d)
      let F := ofFinset (infoSet volume f s)
      let Fe := ofFinset (effSet volume f s)
      -- (a)
      (∀ n ω, 0 ≤ Fe (Tn U n ω) / (n : ℝ) ^ α ∧ Fe (Tn U n ω) / (n : ℝ) ^ α ≤ F (Tn U n ω) / (n : ℝ) ^ α ∧
        F (Tn U n ω) / (n : ℝ) ^ α ≤ M) ∧
      -- (b)
      (∀ᵐ ω ∂P, limsup (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
          limsup (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
        liminf (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
          liminf (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
      (∀ᵐ ω ∂P, limsup (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
          limsup (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
        liminf (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
          liminf (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
      -- (c)
      (∀ L, Tendsto (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
        ∀ᵐ ω ∂P, Tendsto (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
      (∀ L, Tendsto (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
        ∀ᵐ ω ∂P, Tendsto (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
      (∀ L, (∀ᵐ ω ∂P, Tendsto (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (W : ∀ n : ℕ, Ω' → Fin n → Freq d),
        (∀ n, Measurable (W n)) → (∀ n, P'.map (W n) = P.map fun ω (i : Fin n) => U i ω) →
        ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => P' {ω' | η ≤
          |infoSet volume f s (Finset.univ.image (W n ω')) / (n : ℝ) ^ α - L|}) atTop (𝓝 0)) ∧
      (∀ L, (∀ᵐ ω ∂P, Tendsto (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (W : ∀ n : ℕ, Ω' → Fin n → Freq d),
        (∀ n, Measurable (W n)) → (∀ n, P'.map (W n) = P.map fun ω (i : Fin n) => U i ω) →
        ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => P' {ω' | η ≤
          |effSet volume f s (Finset.univ.image (W n ω')) / (n : ℝ) ^ α - L|}) atTop (𝓝 0)) ∧
      -- (d)
      (∀ G : Set (Freq d) → ℝ, (∀ n, Measurable fun u : ℕ → Freq d => G (ptSet u n)) →
        (∀ S, 0 ≤ G S ∧ G S ≤ F S) →
        (∃ L, 0 ≤ L ∧ L ≤ M ∧ ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
        (∃ L, 0 ≤ L ∧ L ≤ M ∧ ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L)) := by
  obtain ⟨K, hK, hbd⟩ := design_bounds hD CF Mr hCF
  set d' : ℝ := (finrank ℝ (Freq d) : ℝ)
  set c1 := Taper.ballRpowConst (Freq d) (-γ)
  set c2 := Taper.ballRpowConst (Freq d) (-(2 * γ))
  have hc1 : 0 ≤ c1 := ENNReal.toReal_nonneg
  have hc2 : 0 ≤ c2 := ENNReal.toReal_nonneg
  have hd' : 0 < d' := by linarith
  set CΦ := K * B ^ 2 * c2
  set C' := 2 * (K * B * c1) ^ 2
  refine ⟨CΦ / 2, by positivity, fun f s hpos hfe hfm hfi hr hsm hs Ω _ P _ U hUm hind hid hUD hat => ?_⟩
  intro α F Fe
  have H := designHyp_freq hpos hfi hsm (s_bound hγ hB hs)
  have hα : 0 < α := by
    simp only [α]; have : 2 * γ / d' < 1 := (div_lt_one hd').2 hγd
    linarith
  have hα1 : α ≤ 1 := by simp only [α]; have : 0 ≤ 2 * γ / d' := by positivity
                         linarith
  -- `Φ(T) ≤ C_Φ|T|^α` on subsets of `D`
  have hphi : ∀ S : Finset (Freq d), (∀ p ∈ S, p ∈ D) → phiSet volume f s S ≤ CΦ * (S.card : ℝ) ^ α := by
    intro S hS
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [Finset.card_eq_zero.1 h0, phiSet_empty]; simp [Real.zero_rpow hα.ne']
    · have := (hbd f hpos hfe hfm hfi hr hsm hγ hγd hB hs (enumF S) (enumF_injective S)
        (fun j => hS _ (enumF_mem S j)) h0).2
      simp only [phiSet]
      refine this.trans (le_of_eq ?_)
      simp only [CΦ, α, d']; ring
  have hΦle : ∀ n ω, ofFinset (phiSet volume f s) (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α := by
    intro n ω
    rw [ofFinset_ptSet]
    refine (hphi _ (img_mem (hUD · ω) n)).trans ?_
    gcongr
    exact_mod_cast img_card_le (fun i => U i ω) n
  -- the increments
  have incF := ofFinset_insert (infoSet volume f s) (phiSet volume f s) (B ^ 2) (sq_nonneg B)
    (fun S T h => let a := infoSet_mono_sub H h
      ⟨a.1, by nlinarith [a.2.1, a.2.2.2, a.2.2.1], a.2.1⟩)
  have incΦ := ofFinset_insert (phiSet volume f s) (phiSet volume f s) (B ^ 2) (sq_nonneg B)
    (fun S T h => let a := infoSet_mono_sub H h; ⟨a.2.2.1, a.2.2.2, le_refl _⟩)
  have incE := ofFinset_insert (effSet volume f s) (effSet volume f s) (4 * B ^ 2) (by positivity)
    (fun S T h => let a := effSet_mono_sub H h; ⟨a.1, a.2, le_refl _⟩)
  -- the rate of the efficient increments, on distinct points
  have hrate : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤
      2 * (ofFinset (phiSet volume f s) (Tn U n ω) - ofFinset (phiSet volume f s) (Tn U (n - 1) ω)) +
        2 * C' * (n : ℝ) ^ (α - 1) := by
    intro n hn
    filter_upwards [ae_injective_of_iIndep P U hUm hind hid hat] with ω hinj
    simp only [Fe, ofFinset_ptSet]
    set u : ℕ → Freq d := fun i => U i ω
    have hsub := img_sub u (Nat.sub_le n 1)
    have h := effSet_sub_rate H hsub
    have hcT : ((img u n).card : ℝ) = n := by rw [img_card_inj hinj]
    have hcS : ((img u (n - 1)).card : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [img_card_inj hinj]
    rw [hcT, hcS] at h
    have hcast : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hn]; ring
    rw [hcast, mul_one] at h
    refine h.trans (add_le_add_right ?_ _)
    have hpow : 0 ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n - 1 = 0 := by omega
      rw [this]; simp only [Nat.cast_zero, div_zero]
      have : 0 ≤ 2 * C' * (n : ℝ) ^ (α - 1) := by simp only [C']; positivity
      nlinarith
    · have hk : 1 ≤ n - 1 := by omega
      have hS := img_card_inj hinj (n - 1)
      have b := (hbd f hpos hfe hfm hfi hr hsm hγ hγd hB hs (enumF (img u (n - 1))) (enumF_injective _)
        (fun j => img_mem (hUD · ω) _ _ (enumF_mem _ j)) (by rw [hS]; exact hk)).1
      rw [hcS] at b
      have hk' : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have r := rate_arith (k := ((n - 1 : ℕ) : ℝ)) (n := n) (A := K * B * c1) (e := γ / d') hk'
        (by rw [Nat.cast_sub hn]; ring) (by positivity) (by positivity)
        (by rw [mul_div_assoc'] ; exact (div_le_one hd').2 (by linarith))
        (t := traceFin volume f s (enumF (img u (n - 1)))) (by refine b.trans (le_of_eq ?_); ring)
      have he : α - 1 = -(2 * (γ / d')) := by simp only [α]; ring
      rw [he]
      simp only [C']; nlinarith [r]
  have hmain := prop_random_ae P U hUm hind hid (efronSteinSymm_holds P U) (hewittSavage_holds P U) F Fe
    (ofFinset (phiSet volume f s))
    (measurable_ofFinset_ptSet _ (measurable_infoSet_image H))
    (measurable_ofFinset_ptSet _ (measurable_effSet_image H))
    (measurable_ofFinset_ptSet _ (measurable_phiSet_image H)) (B := B) (Le := 4 * B ^ 2) (C' := C') hα
    (fun S => by
      simp only [F, Fe, ofFinset]; split_ifs
      · exact ⟨effSet_nonneg H _, effSet_le_infoSet H _⟩
      · simp)
    (fun S => by
      simp only [F, ofFinset]; split_ifs
      · exact infoSet_le_half_phiSet H _
      · simp)
    hΦle (fun S t => ⟨(incF S t).1, by linarith [(incF S t).2.2, (incΦ S t).1]⟩)
    (fun S t => ⟨(incΦ S t).1, (incΦ S t).2.1⟩) (by positivity) (by positivity)
    (fun n hn ω => by rw [Tn_pred U hn ω]; exact ⟨(incE _ _).1, (incE _ _).2.1⟩) hrate
  obtain ⟨ha, hbF, hbFe, hcF, hcFe, hd⟩ := hmain
  have hgm : ∀ (Q : Finset (Freq d) → ℝ), (∀ n, Measurable fun x : Fin n → Freq d => Q (Finset.univ.image x)) →
      ∀ n, Measurable fun x : Fin n → Freq d => Q (Finset.univ.image x) / (n : ℝ) ^ α :=
    fun Q hQ n => (hQ n).div_const _
  refine ⟨ha, hbF, hbFe, hcF, hcFe, fun L hL Ω' _ P' W hWm hlaw η hη => ?_, fun L hL Ω' _ P' W hWm hlaw η hη => ?_,
    fun G hGm hG => ?_⟩
  · refine tendsto_measure_of_sameLaw_pts P U hUm _ (hgm _ (measurable_infoSet_image H)) ?_ P' W hWm hlaw η hη
    simpa only [F, ofFinset_ptSet] using hL
  · refine tendsto_measure_of_sameLaw_pts P U hUm _ (hgm _ (measurable_effSet_image H)) ?_ P' W hWm hlaw η hη
    simpa only [Fe, ofFinset_ptSet] using hL
  · obtain ⟨⟨L1, h1⟩, ⟨L2, h2⟩⟩ := hd G hGm
    have hx : ∀ ω n, 0 ≤ G (Tn U n ω) / (n : ℝ) ^ α ∧ G (Tn U n ω) / (n : ℝ) ^ α ≤ CΦ / 2 := fun ω n => by
      have hp : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact ⟨div_nonneg (hG _).1 hp, (div_le_div_of_nonneg_right (hG _).2 hp).trans (ha n ω).2.2⟩
    obtain ⟨ω1, hω1⟩ := h1.exists
    obtain ⟨ω2, hω2⟩ := h2.exists
    have r1 := limsup_liminf_mem_Icc (hx ω1)
    have r2 := limsup_liminf_mem_Icc (hx ω2)
    exact ⟨⟨L1, hω1 ▸ r1.1.1, hω1 ▸ r1.1.2, h1⟩, ⟨L2, hω2 ▸ r2.2.1, hω2 ▸ r2.2.2, h2⟩⟩

end MLEJets.RandomDesignF
