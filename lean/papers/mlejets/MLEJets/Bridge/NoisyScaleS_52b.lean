import MLEJets.Bridge.NoisyRemlStar51u

/-!
# the noisy representation on a wider noise-variance range

The noisy chain works on `noisyU = {u : ϑ₀ + Δₙu ∈ U, |Δₙₑuₑ| ≤ σ₀²}`, i.e. with the noise variance
`σ_ε² = σ₀²exp(Δₙₑuₑ/σ₀²)` confined to `σ₀²[e^{-1}, e]`. The paper (supp/part2.tex l.168, l.538) lets `σ_ε²` range
over any compact `S ⊂ (0,∞)` with `σ₀²` in its interior. Here the inputs are given on
`noisyUκ κ = {u : ϑ₀ + Δₙu ∈ U, |Δₙₑuₑ| ≤ κ}` for an arbitrary radius `κ ≥ 0`:

* `L2Rep.scaleM`: the same `L²` representation with the envelopes multiplied by a constant `l`. All conditions that do
  not mention the envelopes are unchanged (definitionally); (F4), `Reg`, `RegEnv` survive for `l ≥ 0`, and (E),
  mixed (N) for `l ≥ 1`.
* `noisyRepS κ = (noisyRepM).scaleM (exp(κ/σ₀²))`: on `noisyUκ κ` the noise-part derivatives are bounded by
  `exp(κ/σ₀²)` times the old envelopes. (F1), bounded symbols, (E), (N), mixed (N), joint `C¹`, measurable
  derivative fields and convexity are proved on `noisyUκ κ`, with spectral range
  `[min(e^{-K_r}, e^{-κ/σ₀²}), max(e^{K_r}, e^{κ/σ₀²})]`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **Scaled envelopes**: the same representation with `Mₐ` replaced by `l·Mₐ`. -/
def scaleM (l : ℝ) : L2Rep q N m X where
  ν := R.ν
  φ := R.φ
  ortho := R.ortho
  η₀ := R.η₀
  r := R.r
  r_zero := R.r_zero
  Dr := R.Dr
  D2r := R.D2r
  M n a x := l * R.M n a x
  ρ := R.ρ

variable {R}

lemma hF4_scaleM {l : ℝ} (hl : 0 ≤ l) (h : R.HF4) : (R.scaleM l).HF4 := by
  obtain ⟨h0, ⟨C, hC⟩, h4, hsup⟩ := h
  refine ⟨fun n a x => mul_nonneg hl (h0 n a x), ⟨l ^ 2 * C, hC.mono fun n hn a => ?_⟩, fun a => ?_,
    fun a A ε hε => ?_⟩
  · show ∫ x, (l * R.M n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ l ^ 2 * C
    have e : (fun x => (l * R.M n a x) ^ 2 * chrW (R.φ n) x) =
        fun x => l ^ 2 * (R.M n a x ^ 2 * chrW (R.φ n) x) := by funext x; ring
    rw [e, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hn a) (sq_nonneg l)
  · show Tendsto (fun n => ∫ x, (l * R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) atTop (𝓝 0)
    have e : (fun n => ∫ x, (l * R.M n a x) ^ 4 * chrW (R.φ n) x ∂R.ν n) =
        fun n => l ^ 4 * ∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n := by
      funext n
      rw [← integral_const_mul]
      congr 1; funext x; ring
    rw [e]
    simpa using (h4 a).const_mul (l ^ 4)
  · have hl1 : 0 < l + 1 := by linarith
    filter_upwards [hsup a A (ε / (l + 1)) (div_pos hε hl1)] with n hn x hx
    show l * R.M n a x ≤ ε
    have h1 := hn x hx
    have h2 : l * R.M n a x ≤ l * (ε / (l + 1)) := mul_le_mul_of_nonneg_left h1 hl
    have h3 : l * (ε / (l + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hl1]; nlinarith
    linarith

lemma ept_scaleM {l : ℝ} (hl : 1 ≤ l) {n : ℕ} {u : Fin q → ℝ} {η : N} (h : R.Ept n u η) :
    (R.scaleM l).Ept n u η := fun x => by
  obtain ⟨h1, h2, h3, h4⟩ := h x
  refine ⟨h1, h2, fun a => ?_, fun a b => ?_⟩
  · show |R.Dr n u η x (Pi.single a 1)| ≤ l * R.M n a x
    have h0 : 0 ≤ R.M n a x := (abs_nonneg _).trans (h3 a)
    nlinarith [h3 a]
  · show |R.D2r n a u η x (Pi.single b 1)| ≤ l * R.M n a x * (l * R.M n b x)
    have ha : 0 ≤ R.M n a x := (abs_nonneg _).trans (h3 a)
    have hb : 0 ≤ R.M n b x := (abs_nonneg _).trans (h3 b)
    have hab : 0 ≤ R.M n a x * R.M n b x := mul_nonneg ha hb
    have hl2 : 1 ≤ l * l := by nlinarith
    have e : l * R.M n a x * (l * R.M n b x) = (l * l) * (R.M n a x * R.M n b x) := by ring
    rw [e]
    nlinarith [h4 a b]

lemma hE_scaleM {l : ℝ} (hl : 1 ≤ l) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (h : R.HE 𝒰 H) :
    (R.scaleM l).HE 𝒰 H :=
  h.mono fun n hn u hu η hη => ept_scaleM hl (hn u hu η hη)

lemma localM_scaleM {l : ℝ} (hl : 1 ≤ l) (h : R.LocalM) : (R.scaleM l).LocalM :=
  ⟨h.1, hF4_scaleM (zero_le_one.trans hl) h.2.1, fun T => hE_scaleM hl (h.2.2 T)⟩

lemma reg_scaleM {l : ℝ} (hl : 0 ≤ l) (h : R.Reg) : (R.scaleM l).Reg := by
  refine ⟨h.1, h.2.1, h.2.2.mono fun n hn a => ?_⟩
  obtain ⟨⟨B, hB⟩, h2, h4⟩ := hn a
  refine ⟨⟨l * B, fun x => mul_le_mul_of_nonneg_left (hB x) hl⟩, ?_, ?_⟩
  · have e : (fun x => (R.scaleM l).M n a x ^ 2 * chrW ((R.scaleM l).φ n) x) =
        fun x => l ^ 2 * (R.M n a x ^ 2 * chrW (R.φ n) x) := by
      funext x; show (l * R.M n a x) ^ 2 * chrW (R.φ n) x = _; ring
    rw [e]; exact h2.const_mul _
  · have e : (fun x => (R.scaleM l).M n a x ^ 4 * chrW ((R.scaleM l).φ n) x) =
        fun x => l ^ 4 * (R.M n a x ^ 4 * chrW (R.φ n) x) := by
      funext x; show (l * R.M n a x) ^ 4 * chrW (R.φ n) x = _; ring
    rw [e]; exact h4.const_mul _

end L2Rep

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] {R : L2Rep q N m X}

lemma regEnv_scaleM {l : ℝ} (hl : 0 ≤ l) {w : ℝ → ℝ} (h : R.RegEnv w) : (R.scaleM l).RegEnv w :=
  ⟨h.1, h.2.1, fun n a => (h.2.2.1 n a).const_mul l, h.2.2.2.mono fun n hn a => by
    obtain ⟨B, hB⟩ := hn a
    exact ⟨l * B, fun x => mul_le_mul_of_nonneg_left (hB x) hl⟩⟩

lemma hNmixOn_scaleM {l : ℝ} (hl : 1 ≤ l) {w : ℝ → ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (h : R.HNmixOn w 𝒰 H Lη) : (R.scaleM l).HNmixOn w 𝒰 H Lη :=
  h.mono fun n hn u hu η hη x => by
    obtain ⟨h1, Lm, h2, h3⟩ := hn u hu η hη x
    refine ⟨h1, Lm, h2, fun a => ?_⟩
    show ‖Lm (Pi.single a 1)‖ ≤ l * R.M n a x * w (R.ρ n x)
    have h0 : 0 ≤ R.M n a x * w (R.ρ n x) := (norm_nonneg _).trans (h3 a)
    have e : l * R.M n a x * w (R.ρ n x) = l * (R.M n a x * w (R.ρ n x)) := by ring
    rw [e]; nlinarith [h3 a]

end L2Rep

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The local parameter sets with noise radius `κ`: `{u : ϑ₀ + Δₙu ∈ U, |Δₙₑuₑ| ≤ κ}` (`noisyU` is `κ = σ₀²`). -/
def noisyUκ (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ P.U ∧ |Δ n (Fin.last q) * u (Fin.last q)| ≤ κ}

/-- The noisy representation with envelopes scaled by `exp(κ/σ₀²)`. -/
abbrev noisyRepS : L2Rep (q + 1) (P2Vec r) K ((E × Fin 2) ⊕ ℕ) :=
  (P.noisyRepM K x Δ hΔ σ0sq hσ).scaleM (Real.exp (κ / σ0sq))

/-- Lower end of the spectral range on `noisyUκ`. -/
def cκ : ℝ := min (Real.exp (-P.Kr)) (Real.exp (-(κ / σ0sq)))

/-- Upper end of the spectral range on `noisyUκ`. -/
def Cκ : ℝ := max (Real.exp P.Kr) (Real.exp (κ / σ0sq))

lemma cκ_pos : 0 < P.cκ σ0sq κ := lt_min (Real.exp_pos _) (Real.exp_pos _)

include hσ in
lemma cκ_le_Cκ (hκ : 0 ≤ κ) : P.cκ σ0sq κ ≤ P.Cκ σ0sq κ :=
  (min_le_right _ _).trans ((Real.exp_le_exp.2 (by
    have := div_nonneg hκ hσ.le; linarith)).trans (le_max_right _ _))


include hσ in
lemma one_le_expκ (hκ : 0 ≤ κ) : 1 ≤ Real.exp (κ / σ0sq) :=
  Real.one_le_exp (div_nonneg hκ hσ.le)

include hσ in
lemma exp_nc_le_κ (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) :
    Real.exp (nc Δ σ0sq n * u (Fin.last q)) ≤ Real.exp (κ / σ0sq) := by
  refine Real.exp_le_exp.2 ?_
  rw [nc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans hu.2) hσ.le

/-- **The range of the noisy symbol on `noisyUκ × H'`**. -/
lemma noisyRepS_range (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    P.cκ σ0sq κ ≤ 1 + (P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η z ∧
      1 + (P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η z ≤ P.Cκ σ0sq κ := by
  cases z with
  | inl p =>
    have h := P.ratio_bd hu.1 hη p.1
    show _ ≤ 1 + (Real.exp _ / Real.exp _ - 1) ∧ 1 + (Real.exp _ / Real.exp _ - 1) ≤ _
    rw [add_sub_cancel]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  | inr j =>
    show _ ≤ 1 + (σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq - 1) ∧
      1 + (σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq - 1) ≤ _
    have e : σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq =
        Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by field_simp
    rw [add_sub_cancel, e]
    have h2 := abs_le.1 hu.2
    have hl : -(κ / σ0sq) ≤ Δ n (Fin.last q) * u (Fin.last q) / σ0sq := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h2.1 hσ.le
    have hr : Δ n (Fin.last q) * u (Fin.last q) / σ0sq ≤ κ / σ0sq :=
      div_le_div_of_nonneg_right h2.2 hσ.le
    exact ⟨(min_le_right _ _).trans (Real.exp_le_exp.2 hl), (Real.exp_le_exp.2 hr).trans (le_max_right _ _)⟩

variable {H : Set (P2Vec r)}

lemma noisyRepS_specOn (hκ : 0 ≤ κ) (hH : H ⊆ P.H') :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).SpecOn (P.noisyUκ Δ κ) H (P.cκ σ0sq κ) (P.Cκ σ0sq κ) :=
  ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).specOn_of_range (P.cκ_le_Cκ σ0sq hσ κ hκ)
    (fun n u η => (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n u η).aestronglyMeasurable)
    (Eventually.of_forall fun n u hu η hη z => P.noisyRepS_range K x Δ hΔ σ0sq hσ κ n hu (hH hη) z)).1

lemma noisyRepS_bddOn (hH : H ⊆ P.H') : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).BddOn (P.noisyUκ Δ κ) H :=
  Eventually.of_forall fun n u hu η hη => by
    refine ⟨P.Cκ σ0sq κ + 1,
      (P.noisyRepM_r_meas K x Δ hΔ σ0sq hσ n u η).aestronglyMeasurable, ae_of_all _ fun z => ?_⟩
    obtain ⟨h1, h2⟩ := P.noisyRepS_range K x Δ hΔ σ0sq hσ κ n hu (hH hη) z
    have h0 : 0 ≤ P.cκ σ0sq κ := (P.cκ_pos σ0sq κ).le
    rw [abs_le]; constructor <;> linarith

include hΔ in
lemma symb_at_κ (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r} (hη : η ∈ P.H') :
    (∀ a ω, |P.DrE (jetΔ Δ) n (jetRest q u) η ω (Pi.single a 1)| ≤ P.Cb * (jetΔ Δ n a * P.m a ω)) ∧
    ∀ a b ω, |P.D2rE (jetΔ Δ) n a (jetRest q u) η ω (Pi.single b 1)| ≤
      P.Cb * ((jetΔ Δ n a * P.m a ω) * (jetΔ Δ n b * P.m b ω)) :=
  P.symb_bd (jetΔ Δ) (jetΔ_nonneg hΔ) (𝒰 := fun n => {w | p3Loc P.θ0 (jetΔ Δ n) w ∈ P.U})
    (fun _ _ hw => hw) (H := P.H') subset_rfl n (jetRest q u) hu.1 η hη

lemma noisy_bd1_κ (hκ : 0 ≤ κ) (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) (a : Fin (q + 1)) :
    |(P.noisyRep K x Δ hΔ σ0sq hσ).Dr n u η z (Pi.single a 1)| ≤
      (Real.exp (κ / σ0sq) * P.nCb) * (Δ n a * P.noisyEnv σ0sq n a z) := by
  have hl := one_le_expκ σ0sq hσ κ hκ
  have hCb1 : 1 ≤ P.nCb := (Real.one_le_exp zero_le_one).trans P.exp1_le_nCb
  have hCb : P.nCb ≤ Real.exp (κ / σ0sq) * P.nCb := le_mul_of_one_le_left (by linarith) hl
  show |P.noisyDr Δ σ0sq n u η z (Pi.single a 1)| ≤ _
  cases z with
  | inl p =>
    rw [P.noisyDr_inl]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
    · simp only [h, dite_false, noisyEnv, Sum.elim_inl]
      have hb := (P.symb_at_κ Δ hΔ κ n hu hη).1 (a.castPred h) p.1
      have e : jetΔ Δ n (a.castPred h) = Δ n a := by simp [jetΔ]
      rw [e] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (P.Cb_le_nCb.trans hCb)
        (mul_nonneg (hΔ n a).le (P.m_bd _ _).1))
  | inr j =>
    rw [P.noisyDr_inr]
    by_cases h : a = Fin.last q
    · subst h
      simp only [ite_true, noisyEnv, Sum.elim_inr]
      have hc := nc_nonneg Δ hΔ σ0sq hσ n
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hc)]
      have e : Δ n (Fin.last q) * σ0sq⁻¹ = nc Δ σ0sq n := by rw [nc, div_eq_mul_inv]
      rw [e]
      refine mul_le_mul ((P.exp_nc_le_κ Δ σ0sq hσ κ n hu).trans (le_mul_of_one_le_right (by positivity) hCb1))
        le_rfl hc (by positivity)
    · simp only [h, ite_false, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))

lemma noisy_bd2_κ (hκ : 0 ≤ κ) (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) (a b : Fin (q + 1)) :
    |(P.noisyRep K x Δ hΔ σ0sq hσ).D2r n a u η z (Pi.single b 1)| ≤
      (Real.exp (κ / σ0sq) * P.nCb) * ((Δ n a * P.noisyEnv σ0sq n a z) * (Δ n b * P.noisyEnv σ0sq n b z)) := by
  have hl := one_le_expκ σ0sq hσ κ hκ
  have hCb1 : 1 ≤ P.nCb := (Real.one_le_exp zero_le_one).trans P.exp1_le_nCb
  have hCb : P.nCb ≤ Real.exp (κ / σ0sq) * P.nCb := le_mul_of_one_le_left (by linarith) hl
  have hCb0 : 0 ≤ Real.exp (κ / σ0sq) * P.nCb := by positivity
  show |P.noisyD2r Δ σ0sq n a u η z (Pi.single b 1)| ≤ _
  cases z with
  | inl p =>
    rw [P.noisyD2r_inl]
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, abs_zero]
      exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
        (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))
    · by_cases h' : b = Fin.last q
      · simp only [h, h', dite_true, dite_false, abs_zero]
        exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
          (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))
      · simp only [h, h', dite_false, noisyEnv, Sum.elim_inl]
        have hb := (P.symb_at_κ Δ hΔ κ n hu hη).2 (a.castPred h) (b.castPred h') p.1
        have e : ∀ c (hc : c ≠ Fin.last q), jetΔ Δ n (c.castPred hc) = Δ n c := fun c hc => by simp [jetΔ]
        rw [e a h, e b h'] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (P.Cb_le_nCb.trans hCb)
          (mul_nonneg (mul_nonneg (hΔ n a).le (P.m_bd _ _).1) (mul_nonneg (hΔ n b).le (P.m_bd _ _).1)))
  | inr j =>
    rw [P.noisyD2r_inr]
    by_cases h : a = Fin.last q ∧ b = Fin.last q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true, noisyEnv, Sum.elim_inr]
      have hc := nc_nonneg Δ hΔ σ0sq hσ n
      have e : Δ n (Fin.last q) * σ0sq⁻¹ = nc Δ σ0sq n := by rw [nc, div_eq_mul_inv]
      rw [e, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul ((P.exp_nc_le_κ Δ σ0sq hσ κ n hu).trans (le_mul_of_one_le_right (by positivity) hCb1))
        le_rfl (by positivity) hCb0
    · rw [ite_eq_right h, abs_zero]
      exact mul_nonneg hCb0 (mul_nonneg (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _))
        (mul_nonneg (hΔ n _).le (P.noisyEnv_nonneg hσ n _ _)))

/-- **(E) on `noisyUκ × H`** for the scaled representation. -/
lemma noisyRepS_hE (hκ : 0 ≤ κ) (hH : H ⊆ P.H') :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HE (P.noisyUκ Δ κ) H := by
  have hl := one_le_expκ σ0sq hσ κ hκ
  have hCs1 : 1 ≤ P.nCs := le_max_right _ _
  refine (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hE_of_bounds (Δ := Δ) (mₑ := P.noisyEnv σ0sq)
    (Cb := Real.exp (κ / σ0sq) * P.nCb) (Cs := Real.exp (κ / σ0sq) * P.nCs)
    (max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (one_le_mul_of_one_le_of_one_le hl hCs1))
    (fun n a z => by show Real.exp (κ / σ0sq) * (P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) = _; ring)
    (fun n a z => mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))
    (Eventually.of_forall fun n u hu η hη z =>
      ⟨P.noisy_r_hasFDerivAt_eta K x Δ hΔ σ0sq hσ n u η z,
        fun a => P.noisy_Dr_hasFDerivAt_eta K x Δ hΔ σ0sq hσ n u η z a,
        fun a => P.noisy_bd1_κ K x Δ hΔ σ0sq hσ κ hκ n hu (hH hη) z a,
        fun a b => P.noisy_bd2_κ K x Δ hΔ σ0sq hσ κ hκ n hu (hH hη) z a b⟩)

lemma noisyUκ_convex (n : ℕ) : Convex ℝ (P.noisyUκ Δ κ n) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · have h := P.locSet_convex (jetΔ Δ) P.U_convex n hu.1 hv.1 ha hb hab
    have e : jetRest q (a • u + b • v) = a • jetRest q u + b • jetRest q v := by
      rw [map_add, map_smul, map_smul]
    show p3Loc P.θ0 (jetΔ Δ n) (jetRest q (a • u + b • v)) ∈ P.U
    rw [e]; exact h
  · show |Δ n (Fin.last q) * (a • u + b • v) (Fin.last q)| ≤ κ
    have e : Δ n (Fin.last q) * (a • u + b • v) (Fin.last q) =
        a * (Δ n (Fin.last q) * u (Fin.last q)) + b * (Δ n (Fin.last q) * v (Fin.last q)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    calc _ ≤ |a * (Δ n (Fin.last q) * u (Fin.last q))| + |b * (Δ n (Fin.last q) * v (Fin.last q))| :=
          abs_add_le _ _
      _ = a * |Δ n (Fin.last q) * u (Fin.last q)| + b * |Δ n (Fin.last q) * v (Fin.last q)| := by
          rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * κ + b * κ := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = κ := by rw [← add_mul, hab, one_mul]

lemma noisyRepS_regDer :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).RegDer (P.noisyUκ Δ κ) {P.η0} (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun n u _ η _ => ⟨P.noisyRepM_Dr_meas K x Δ hΔ σ0sq hσ n u η, aestronglyMeasurable_const⟩

/-- `‖∂_uR_{u,η}‖ ≤ (q+1)e^{κ/σ₀²}C_b(∑Δₙₐ)max(1,σ₀⁻²)` on `noisyUκ × H'`. -/
lemma norm_noisyDr_le_κ (hκ : 0 ≤ κ) (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    ‖(P.noisyRepS K x Δ hΔ σ0sq hσ κ).Dr n u η z‖ ≤
      (q + 1 : ℕ) * ((Real.exp (κ / σ0sq) * P.nCb) * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)) := by
  have hCb : 0 ≤ Real.exp (κ / σ0sq) * P.nCb :=
    mul_nonneg (Real.exp_pos _).le ((Real.exp_pos 1).le.trans P.exp1_le_nCb)
  have hsum : ∀ a, Δ n a ≤ ∑ b, Δ n b := fun a =>
    Finset.single_le_sum (f := fun b => Δ n b) (fun b _ => (hΔ n b).le) (Finset.mem_univ a)
  exact norm_clm_le_of_single fun a => (P.noisy_bd1_κ K x Δ hΔ σ0sq hσ κ hκ n hu hη z a).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hsum a) (P.noisyEnv_le σ0sq n a z)
      (P.noisyEnv_nonneg hσ n a z) (Finset.sum_nonneg fun b _ => (hΔ n b).le)) hCb)

/-- **Joint `C¹` of the noisy symbol on `noisyUκ × {η₀}`**. -/
lemma noisyRepS_hC1on (hκ : 0 ≤ κ) : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HC1on (P.noisyUκ Δ κ) {P.η0} := by
  refine Eventually.of_forall fun n => ?_
  set R := P.noisyRepS K x Δ hΔ σ0sq hσ κ
  set F := ContinuousLinearMap.fst ℝ (Fin (q + 1) → ℝ) (P2Vec r)
  have hCb : 0 ≤ Real.exp (κ / σ0sq) * P.nCb :=
    mul_nonneg (Real.exp_pos _).le ((Real.exp_pos 1).le.trans P.exp1_le_nCb)
  refine ⟨fun w z => (R.Dr n w.1 P.η0 z).comp F,
    (q + 1) * ((Real.exp (κ / σ0sq) * P.nCb) * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)), fun z w hw => ?_, fun z => ?_,
    fun w hw => ?_, fun z w hw => ?_⟩
  · have h := (P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n w.1 z).comp w (hasFDerivAt_fst (p := w))
    refine h.hasFDerivWithinAt.congr (fun v hv => ?_) ?_
    · show R.r n v.1 v.2 z = R.r n v.1 P.η0 z; rw [mem_singleton_iff.1 hv.2]
    · show R.r n w.1 w.2 z = R.r n w.1 P.η0 z; rw [mem_singleton_iff.1 hw.2]
  · have hc : Continuous fun u => R.Dr n u P.η0 z := by
      have e : (fun u => R.Dr n u P.η0 z) = fun u => ∑ a, R.Dr n u P.η0 z (Pi.single a 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) a :=
        funext fun u => clm_eq_sum_single _
      rw [e]
      exact continuous_finsetSum _ fun a _ => (continuous_iff_continuousAt.2 fun u =>
        (P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u z a).continuousAt).smul continuous_const
    exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℝ) ℝ).flip
      F).continuous.comp_continuousOn (hc.comp continuous_fst).continuousOn
  · exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℝ) ℝ).flip
      F).continuous.comp_aestronglyMeasurable (P.noisyRepM_Dr_meas K x Δ hΔ σ0sq hσ n w.1 P.η0)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
    have hD := P.norm_noisyDr_le_κ K x Δ hΔ σ0sq hσ κ hκ n hw.1 P.η0_mem z
    have h0 : 0 ≤ ((q + 1 : ℕ) : ℝ) * ((Real.exp (κ / σ0sq) * P.nCb) * ((∑ a, Δ n a) * max 1 σ0sq⁻¹)) := by
      have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => (hΔ n b).le
      have : 0 ≤ max 1 σ0sq⁻¹ := zero_le_one.trans (le_max_left _ _)
      positivity
    calc ‖R.Dr n w.1 P.η0 z‖ * ‖F‖ ≤ ((q + 1 : ℕ) : ℝ) * ((Real.exp (κ / σ0sq) * P.nCb) *
          ((∑ a, Δ n a) * max 1 σ0sq⁻¹)) * 1 := mul_le_mul hD hF (norm_nonneg _) h0
      _ = _ := by push_cast; ring

/-! ### The nuisance conditions on `noisyUκ × H` -/

lemma noisyLη_hasFDerivAt_κ (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    HasFDerivAt (fun e => (P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u e z) (P.noisyLη Δ n u η z) η := by
  cases z with
  | inl p =>
    have hθ : p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ P.U := hu.1
    have h := (((P.dη _ hθ η hη p.1).exp).mul_const (Real.exp (P.ℓ P.θ0 P.η0 p.1))⁻¹).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
    · show _ = P.LηP (jetΔ Δ) n (jetRest q u) η p
      rw [LηP, smul_smul, mul_comm]
    · show Real.exp _ / Real.exp _ - 1 = _
      rw [div_eq_mul_inv]; rfl
  | inr j =>
    show HasFDerivAt (fun _ => (P.noisyRepM K x Δ hΔ σ0sq hσ).r n u P.η0 (Sum.inr j)) (0 : P2Vec r →L[ℝ] ℝ) η
    exact hasFDerivAt_const _ _

lemma norm_noisyLη_le_κ (n : ℕ) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyUκ Δ κ n) {η : P2Vec r}
    (hη : η ∈ P.H') (z : (E × Fin 2) ⊕ ℕ) :
    ‖P.noisyLη Δ n u η z‖ ≤ Real.exp P.Kr * P.Cℓ * wN P.γ' ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ρ n z) := by
  have hC := P.Cℓ_nonneg
  cases z with
  | inl p =>
    have hθ : p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ P.U := hu.1
    show ‖(Real.exp (P.ℓ _ η p.1) * (Real.exp (P.ℓ P.θ0 P.η0 p.1))⁻¹) • P.Dηℓ _ η p.1‖ ≤ _ * wN P.γ' ‖p.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_mul_inv]
    have hr := (P.ratio_bd hθ hη p.1).2
    have hb := P.bη _ hθ η hη p.1
    calc _ ≤ Real.exp P.Kr * (P.Cℓ * wN P.γ' ‖p.1‖) := mul_le_mul hr hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  | inr j =>
    show ‖(0 : P2Vec r →L[ℝ] ℝ)‖ ≤ _
    rw [norm_zero]; exact mul_nonneg (by positivity) (wN_nonneg _ _)

/-- **(N) first order on `noisyUκ × H`** with `w = w_{γ'}`. -/
lemma noisyRepS_hN1on (hH : H ⊆ P.H') :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HN1on (wN P.γ') (P.noisyUκ Δ κ) H :=
  ⟨Real.exp P.Kr * P.Cℓ, Eventually.of_forall fun n u hu z => ⟨fun η => P.noisyLη Δ n u η z, fun _ hη =>
    ⟨(P.noisyLη_hasFDerivAt_κ K x Δ hΔ σ0sq hσ κ n hu (hH hη) z).hasFDerivWithinAt,
      P.norm_noisyLη_le_κ K x Δ hΔ σ0sq hσ κ n hu (hH hη) z⟩⟩⟩

lemma noisyRepS_regDer_H (hH : H ⊆ P.H') :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).RegDer (P.noisyUκ Δ κ) H (P.noisyLη Δ) := by
  have h0 := P.rep_RegDer (fun _ => 0) emptyX (jetΔ Δ) (P.emptyWh (jetΔ Δ))
    (𝒰 := P.locSet (jetΔ Δ) P.U) (Eventually.of_forall fun n u hu => hu) hH
  filter_upwards [h0] with n hn u hu η hη
  refine ⟨P.noisyRepM_Dr_meas K x Δ hΔ σ0sq hσ n u η, ?_⟩
  have h1 : AEStronglyMeasurable (P.LηP (jetΔ Δ) n (jetRest q u) η) (csMeas volume) := (hn _ hu.1 η hη).2
  have h2 : AEStronglyMeasurable (P.noisyLη Δ n u η ∘ Sum.inr) (natMeas (K n)) := aestronglyMeasurable_const
  exact ((measEmb_inl (Y := ℕ)).aestronglyMeasurable_map_iff.2 (show AEStronglyMeasurable
    (P.noisyLη Δ n u η ∘ Sum.inl) (csMeas volume) from h1)).add_measure
    ((measEmb_inr (X := E × Fin 2)).aestronglyMeasurable_map_iff.2 h2)

/-- **Mixed (N) on `noisyUκ × H`** for the unscaled representation (the field part only uses `ϑ₀ + Δₙu ∈ U`). -/
lemma noisyRepM_hNmixOn_κ (hJ : P.JointC2) (hH : H ⊆ P.H') :
    (P.noisyRepM K x Δ hΔ σ0sq hσ).HNmixOn (wN P.γ') (P.noisyUκ Δ κ) H (P.noisyLη Δ) := by
  have h0 := P.rep_HNmixOn (fun _ => 0) emptyX (jetΔ Δ) (P.emptyWh (jetΔ Δ))
    (𝒰 := P.locSet (jetΔ Δ) P.U) (Eventually.of_forall fun n u hu => hu) hH hJ (jetΔ_nonneg hΔ)
  have hCs0 : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
  filter_upwards [h0] with n hn u hu η hη z
  refine ⟨(P.noisyLη_hasFDerivAt_κ K x Δ hΔ σ0sq hσ κ n hu (hH hη) z).hasFDerivWithinAt, ?_⟩
  have hM0 : ∀ a, 0 ≤ (P.noisyRepM K x Δ hΔ σ0sq hσ).M n a z * wN P.γ' ((P.noisyRepM K x Δ hΔ σ0sq hσ).ρ n z) :=
    fun a => mul_nonneg (mul_nonneg hCs0 (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z))) (wN_nonneg _ _)
  cases z with
  | inl p =>
    obtain ⟨-, Lm, hLm, hb⟩ := hn (jetRest q u) hu.1 η hη p
    refine ⟨Lm.comp (jetRest q), hLm.comp u (jetRest q).hasFDerivAt.hasFDerivWithinAt fun v hv => hv.1,
      fun a => ?_⟩
    rw [ContinuousLinearMap.comp_apply]
    by_cases h : a = Fin.last q
    · subst h; rw [jetRest_single_last, map_zero, norm_zero]; exact hM0 _
    · rw [jetRest_single_ne h]
      refine (hb (a.castPred h)).trans ?_
      show P.Cs * (jetΔ Δ n (a.castPred h) * P.m (a.castPred h) p.1) * wN P.γ' ‖p.1‖ ≤
        P.nCs * (Δ n a * P.noisyEnv σ0sq n a (Sum.inl p)) * wN P.γ' ‖p.1‖
      have e1 : jetΔ Δ n (a.castPred h) = Δ n a := by simp [jetΔ]
      have e2 : P.noisyEnv σ0sq n a (Sum.inl p) = P.m (a.castPred h) p.1 := by simp [noisyEnv, h]
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.Cs_le_nCs
        (mul_nonneg (hΔ n a).le (P.m_bd _ _).1)) (wN_nonneg _ _)
  | inr j =>
    refine ⟨0, ?_, fun a => ?_⟩
    · show HasFDerivWithinAt (fun _ => (0 : P2Vec r →L[ℝ] ℝ)) _ _ _
      exact hasFDerivWithinAt_const _ _ _
    · show ‖(0 : (Fin (q + 1) → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ) (Pi.single a 1)‖ ≤ _
      rw [show (0 : (Fin (q + 1) → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ) (Pi.single a 1) = 0 from rfl, norm_zero]; exact hM0 a

lemma noisyRepS_hNmixOn (hκ : 0 ≤ κ) (hJ : P.JointC2) (hH : H ⊆ P.H') :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HNmixOn (wN P.γ') (P.noisyUκ Δ κ) H (P.noisyLη Δ) :=
  L2Rep.hNmixOn_scaleM (one_le_expκ σ0sq hσ κ hκ) (P.noisyRepM_hNmixOn_κ K x Δ hΔ σ0sq hσ κ hJ hH)

/-- **Joint `C¹` of the noisy symbol on `noisyUκ × H`** from `JointC2`. -/
lemma noisyRepS_hC1on_H (hκ : 0 ≤ κ) (hJ : P.JointC2) (hH : H ⊆ P.H') :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HC1on (P.noisyUκ Δ κ) H := by
  have h0 := P.rep_HC1on (fun _ => 0) emptyX (jetΔ Δ) (P.emptyWh (jetΔ Δ))
    (𝒰 := P.locSet (jetΔ Δ) P.U) (Eventually.of_forall fun n u hu => hu) hH hJ
  filter_upwards [h0] with n hn
  obtain ⟨Dj, B, hd, hc, hm, hb⟩ := hn
  set R := P.noisyRepS K x Δ hΔ σ0sq hσ κ
  set F := ContinuousLinearMap.fst ℝ (Fin (q + 1) → ℝ) (P2Vec r)
  set T := jetT (q := q) (r := r)
  have hmaps : MapsTo T (P.noisyUκ Δ κ n ×ˢ H) (P.locSet (jetΔ Δ) P.U n ×ˢ H) := fun w hw => ⟨hw.1.1, hw.2⟩
  set Bn := ((q + 1 : ℕ) : ℝ) * ((Real.exp (κ / σ0sq) * P.nCb) * ((∑ a, Δ n a) * max 1 σ0sq⁻¹))
  refine ⟨fun w => Sum.elim (fun p => (Dj (T w) p).comp T) fun j => (R.Dr n w.1 P.η0 (Sum.inr j)).comp F,
    max (B * ‖T‖) Bn, fun z w hw => ?_, fun z => ?_, fun w hw => ?_, fun z w hw => ?_⟩
  · cases z with
    | inl p => exact (hd p (T w) (hmaps hw)).comp w T.hasFDerivAt.hasFDerivWithinAt hmaps
    | inr j =>
      have h := (P.noisy_r_hasFDerivAt K x Δ hΔ σ0sq hσ n w.1 (Sum.inr j)).comp w (hasFDerivAt_fst (p := w))
      exact h.hasFDerivWithinAt
  · cases z with
    | inl p =>
      exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) ((Fin q → ℝ) × P2Vec r) ℝ).flip
        T).continuous.comp_continuousOn ((hc p).comp T.continuous.continuousOn hmaps)
    | inr j =>
      have hc' : Continuous fun u => R.Dr n u P.η0 (Sum.inr j) := by
        have e : (fun u => R.Dr n u P.η0 (Sum.inr j)) = fun u => ∑ a, R.Dr n u P.η0 (Sum.inr j) (Pi.single a 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) a :=
          funext fun u => clm_eq_sum_single _
        rw [e]
        exact continuous_finsetSum _ fun a _ => (continuous_iff_continuousAt.2 fun u =>
          (P.noisy_Dr_hasFDerivAt K x Δ hΔ σ0sq hσ n u (Sum.inr j) a).continuousAt).smul continuous_const
      exact ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) (Fin (q + 1) → ℝ) ℝ).flip
        F).continuous.comp_continuousOn (hc'.comp continuous_fst).continuousOn
  · have h1 : AEStronglyMeasurable (fun p => (Dj (T w) p).comp T) (csMeas volume) :=
      ((ContinuousLinearMap.compL ℝ ((Fin (q + 1) → ℝ) × P2Vec r) ((Fin q → ℝ) × P2Vec r) ℝ).flip
        T).continuous.comp_aestronglyMeasurable (hm (T w) (hmaps hw))
    set G := (Sum.elim (fun p => (Dj (T w) p).comp T) fun j => (R.Dr n w.1 P.η0 (Sum.inr j)).comp F :
      (E × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) × P2Vec r) →L[ℝ] ℝ)
    have h2 : AEStronglyMeasurable (G ∘ Sum.inr) (natMeas (K n)) := by
      show AEStronglyMeasurable (fun _ : ℕ => (R.Dr n w.1 P.η0 (Sum.inr 0)).comp F) (natMeas (K n))
      exact aestronglyMeasurable_const
    exact ((measEmb_inl (Y := ℕ)).aestronglyMeasurable_map_iff.2 (show AEStronglyMeasurable (G ∘ Sum.inl)
      (csMeas volume) from h1)).add_measure ((measEmb_inr (X := E × Fin 2)).aestronglyMeasurable_map_iff.2 h2)
  · cases z with
    | inl p =>
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hb p (T w) (hmaps hw)) (norm_nonneg _))).trans (le_max_left _ _)
    | inr j =>
      refine le_trans ?_ (le_max_right _ _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
      have hD := P.norm_noisyDr_le_κ K x Δ hΔ σ0sq hσ κ hκ n hw.1 P.η0_mem (Sum.inr j)
      have h0 : 0 ≤ Bn := (norm_nonneg _).trans hD
      calc ‖R.Dr n w.1 P.η0 (Sum.inr j)‖ * ‖F‖ ≤ Bn * 1 := mul_le_mul hD hF (norm_nonneg _) h0
        _ = Bn := mul_one _

/-! ### The conditions that do not involve the parameter set -/

lemma noisyRepS_localM (hκ : 0 ≤ κ) (h : (P.noisyRep K x Δ hΔ σ0sq hσ).LocalM) :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).LocalM :=
  L2Rep.localM_scaleM (one_le_expκ σ0sq hσ κ hκ) (P.noisyRepM_localM K x Δ hΔ σ0sq hσ h)

lemma noisyRepS_regEnv : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).RegEnv (fun _ => 0) :=
  L2Rep.regEnv_scaleM (Real.exp_pos _).le (P.noisyRepM_regEnv K x Δ hΔ σ0sq hσ)

lemma noisyRepS_regEnvN : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).RegEnv (wN P.γ') :=
  L2Rep.regEnv_scaleM (Real.exp_pos _).le (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)

lemma noisyRepS_hW (hd : 1 ≤ d) : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HW (wN P.γ') :=
  P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd

lemma noisyRepS_whitens :
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).WhitensCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData.Sig
      (P.noisyBase K x Δ hΔ σ0sq hσ).W :=
  P.noisyRepM_whitens K x Δ hΔ σ0sq hσ

/-- The envelopes of the scaled representation tend to `0` uniformly (`Δₙ → 0`). -/
lemma noisyRepS_M_small (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a z, (P.noisyRepS K x Δ hΔ σ0sq hσ κ).M n a z ≤ ε := by
  intro ε hε
  have hl := Real.exp_pos (κ / σ0sq)
  have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
  have hB : 0 < Real.exp (κ / σ0sq) * P.nCs * max 1 σ0sq⁻¹ + 1 := by positivity
  have hev : ∀ a, ∀ᶠ n in atTop, Δ n a < ε / (Real.exp (κ / σ0sq) * P.nCs * max 1 σ0sq⁻¹ + 1) := fun a =>
    (hΔ0 a).eventually (gt_mem_nhds (div_pos hε hB))
  filter_upwards [Filter.eventually_all.2 hev] with n hn a z
  show Real.exp (κ / σ0sq) * (P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) ≤ ε
  have h1 : P.noisyEnv σ0sq n a z ≤ max 1 σ0sq⁻¹ := P.noisyEnv_le σ0sq n a z
  have h2 : 0 ≤ P.noisyEnv σ0sq n a z := P.noisyEnv_nonneg hσ n a z
  have hm1 : (1 : ℝ) ≤ max 1 σ0sq⁻¹ := le_max_left _ _
  have h3 : Δ n a * P.noisyEnv σ0sq n a z ≤ Δ n a * max 1 σ0sq⁻¹ :=
    mul_le_mul_of_nonneg_left h1 (hΔ n a).le
  have h5 : (Real.exp (κ / σ0sq) * P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a ≤ ε := by
    have := hn a
    rw [lt_div_iff₀ hB] at this
    linarith
  have hlC : 0 ≤ Real.exp (κ / σ0sq) * P.nCs := by positivity
  calc Real.exp (κ / σ0sq) * (P.nCs * (Δ n a * P.noisyEnv σ0sq n a z))
      = (Real.exp (κ / σ0sq) * P.nCs) * (Δ n a * P.noisyEnv σ0sq n a z) := by ring
    _ ≤ (Real.exp (κ / σ0sq) * P.nCs) * (Δ n a * max 1 σ0sq⁻¹) := mul_le_mul_of_nonneg_left h3 hlC
    _ ≤ (Real.exp (κ / σ0sq) * P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a := by nlinarith [(hΔ n a).le]
    _ ≤ ε := h5

end P1ScoreFamily

end

end MLEJets.Bridge
