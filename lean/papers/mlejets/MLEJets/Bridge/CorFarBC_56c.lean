import MLEJets.Bridge.FarBC_56c

/-!
# `cor:far` (supp/tool_far.tex), settings (b) and (c)

* `cor_far_b_56c`: quasi-uniform designs without noise (`ass:quasi`), `L = (1/d)log n`, `N = CL^{κ₃q}`, `κ = nL^{-(κ₁+2)d-2}`.
* `cor_far_c_56c`: measurement error, `L = log N_n`, `N_n = n^{1/(2β₀)}`, designs with the fill-distance hypothesis of
  `prop:nlorders` or `ass:nlregular`, `N = n^C`, `κ = N_n^dL^{-(κ₁+2)d-2}`. The parameter `p` contains the nuisance and the noise
  variance, so `𝒫_far` leaves both free.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper Metric Filter Topology MLEJets.FarBlocks
open scoped Matrix.Norms.L2Operator

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The three consequences in `cor:far`: with probability tending to one `L_n ≤ -(c/2)κ` on `𝒫_far`; `P(sup_{𝒫_far}L_n ≥ -M) → 0`
for every `M`; with probability tending to one no point of `𝒫_far` maximises `L_n` over `𝒫`. -/
def FarConsequences {I : Type*} (l : Filter I) {q : ℕ} (n : I → ℕ)
    (Sig : ∀ i, (Fin q → ℝ) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (p₀ : Fin q → ℝ) (P : Set (Fin q → ℝ))
    (A : I → Set (Fin q → ℝ)) (κ : I → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun i => lawG (Sig i p₀) {x | ∃ p ∈ A i, -(c / 2 * κ i) < Lrat (Sig i p₀) (Sig i p) x}) l (𝓝 0) ∧
  (∀ M : ℝ, Tendsto (fun i => lawG (Sig i p₀) (supEv (Sig i) p₀ (A i) M)) l (𝓝 0)) ∧
  Tendsto (fun i => lawG (Sig i p₀) {x | ∃ p ∈ A i, p ∈ P ∧
    ∀ p' ∈ P, Lrat (Sig i p₀) (Sig i p') x ≤ Lrat (Sig i p₀) (Sig i p) x}) l (𝓝 0)

/-- `𝒫_far = {p ∈ 𝒫 : |β - β₀| ≥ C₀/L}`. -/
def Pfar {q : ℕ} (iβ : Fin q) (P : Set (Fin q → ℝ)) (p₀ : Fin q → ℝ) (C₀ L : ℝ) : Set (Fin q → ℝ) :=
  {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|}

/-- The statistic of (FR2) on the full design, with errors `ε`. -/
def StatOK {q n : ℕ} (noise : Option (Fin q)) (βlo βhi c C : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lχ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (Smax : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (L K ε : ℝ) : Prop :=
  ∃ W : Matrix (KR Lχ ⌈L ^ 2⌉₊ K v ⊕ KR Lχ ⌈L ^ 2⌉₊ K v) (Fin n) ℝ,
    (∀ g, ClassG d βlo βhi c C g →
      ‖nrmW (nomOn (fun k => kap χ * g (lcPt d (2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ) k)) (KR Lχ ⌈L ^ 2⌉₊ K v)) W
        (specCov volume x g) - 1‖ ≤ ε) ∧
    ∀ s2, 0 ≤ s2 → s2 ≤ Smax → (noise = none → s2 = 0) →
      s2 * ‖nrmW (nomOn (fun k => kap χ * f₀ (lcPt d (2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ) k)) (KR Lχ ⌈L ^ 2⌉₊ K v)) W 1‖ ≤ ε

/-! ### From the sub-design to the design -/

/-- The selection matrix of a sub-design. -/
def selM {n k : ℕ} (e : Fin k → Fin n) : Matrix (Fin k) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id

lemma selM_mul {n k : ℕ} (e : Fin k → Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    selM e * M * (selM e)ᵀ = M.submatrix e e := by
  ext i j; simp [selM, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]

lemma nrmW_selM {n k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → ℝ) (X : Matrix κ (Fin k) ℝ) (e : Fin k → Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) : nrmW D (X * selM e) M = nrmW D X (M.submatrix e e) := by
  unfold nrmW
  rw [← selM_mul e M, transpose_mul]
  simp only [Matrix.mul_assoc]

lemma specCov_submatrix {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : (specCov volume x g).submatrix e e = specCov volume (fun i => x (e i)) g := rfl

/-! ### Consequences -/

/-- The consequences from the bound, for `κ = e^{dL}L^{-a}`, `N ≤ e^{AL}`, `L → ∞`. -/
lemma consequences_of_exp {q : ℕ} (hd : 1 ≤ d) (Sig : ∀ n : ℕ, (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {p₀ : Fin q → ℝ} {P : Set (Fin q → ℝ)} (A : ℕ → Set (Fin q → ℝ)) (hp₀ : p₀ ∈ P)
    (hpd : ∀ᶠ n in atTop, (Sig n p₀).PosDef) {L N κ : ℕ → ℝ} (hL : Tendsto L atTop atTop) {a B c : ℝ} (hc : 0 < c)
    (hκ : ∀ᶠ n in atTop, κ n = exp (d * L n) * L n ^ (-a)) (hN0 : ∀ᶠ n in atTop, 0 ≤ N n)
    (hN : ∀ᶠ n in atTop, N n ≤ exp (B * L n))
    (H : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      lawG (Sig n p₀) (supEv (Sig n) p₀ (A n) t) ≤ ENNReal.ofReal (N n * exp (t / 2 - c * κ n))) :
    FarConsequences atTop (fun n => n) Sig p₀ P A κ c := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκL : ∀ᶠ n in atTop, L n ^ 2 ≤ κ n := by
    filter_upwards [hκ, hL.eventually (ev_rpow_exp (a + 2) (ε := 1) one_pos), hL.eventually_ge_atTop 1] with n h1 h2 h3
    have h0 : 0 < L n := by linarith
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _), Real.rpow_add h0, Real.rpow_two] at h2
    rw [h1, Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = L n ^ a * L n ^ 2 := by ring
      _ ≤ exp (L n) := h2
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  have hL2 : Tendsto (fun n => L n ^ 2) atTop atTop := (tendsto_pow_atTop (by norm_num)).comp hL
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono' atTop hκL hL2
  refine far_consequences (fun n => n) Sig A hp₀ hpd hc hκt ?_ H
  have hlim : Tendsto (fun n => exp (-(L n))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hL
  refine squeeze_zero' (by filter_upwards [hN0] with n h; positivity) ?_ hlim
  filter_upwards [hN, hκL, hL.eventually_ge_atTop (max 1 (2 * (|B| + 1) / c))] with n h1 h2 h3
  have h4 : 1 ≤ L n := (le_max_left _ _).trans h3
  have h5 : 2 * (|B| + 1) / c ≤ L n := (le_max_right _ _).trans h3
  rw [div_le_iff₀ hc] at h5
  calc _ ≤ exp (B * L n) * exp (-(c * κ n / 2)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (B * L n - c * κ n / 2) := by rw [← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by
      have h6 := le_abs_self B
      have h7 : c * L n ^ 2 ≤ c * κ n := mul_le_mul_of_nonneg_left h2 hc.le
      have h8 : (|B| + 1) * 2 * L n ≤ (L n * c) * L n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h9 : B * L n ≤ |B| * L n := mul_le_mul_of_nonneg_right h6 (by linarith)
      nlinarith)

/-! ### (FR1) from `lem:far-brackets`(iii) -/

/-- (FR1) for cubes of side `ρ_n = e^{dL}n^{-1}L^{-κ₃} ≥ n^{-1}`. -/
lemma fr1_bc [NeZero d] {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) {ℓ : ℝ} (hℓ : d ≤ ℓ) {κ₃ : ℝ} (hκ₃ : 0 < κ₃) (x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d))
    {σlo : ℝ} (hσ : 0 < σlo) (hno : ∀ a, noise = some a → ∀ p ∈ P, σlo ≤ p a) {Cl ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hmin : ∀ᶠ n : ℕ in atTop, ∀ pQ ∈ P, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → cube pQ ρ ⊆ P' →
      MinEigGe (SigBr noise f (x n) pQ (-(C4 q C * ρ)) (-ρ)) ((n : ℝ) ^ (-Cl))) :
    ∃ CB ≥ (0 : ℝ), let ρ : ℕ → ℝ := fun n => exp (d * (Real.log n / ℓ)) / n * (Real.log n / ℓ) ^ (-κ₃)
      ∀ᶠ n : ℕ in atTop, ∀ pQ ∈ P, cube pQ (ρ n) ⊆ P' →
        (exp (CB * ρ n * Real.log n) • SigBr noise f (x n) pQ (-(C4 q C * ρ n)) (-ρ n) -
          SigBr noise f (x n) pQ (C4 q C * ρ n) (ρ n)).PosSemidef ∧
        (SigBr noise f (x n) pQ (-(C4 q C * ρ n)) (-ρ n)).PosDef := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨ρ₁, hρ₁, H⟩ := far_brackets_iii_paper_56c (d := d) (βhi := βhi) iβ hc hC S.βlo_gt hσ
  obtain ⟨CB, hCB, n₀, H⟩ := H 1 Cl
  refine ⟨CB, hCB.le, ?_⟩
  intro ρ
  have hLt : Tendsto (fun n : ℕ => Real.log n / ℓ) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hℓ0
  filter_upwards [hmin, eventually_ge_atTop n₀, eventually_ge_atTop 1, hLt.eventually_ge_atTop 1,
    hLt.eventually (ev_rpow_exp κ₃ (ε := 1) one_pos),
    hLt.eventually ((tendsto_rpow_neg_atTop hκ₃).eventually (ge_mem_nhds (lt_min hρ₀ hρ₁)))] with n h1 h2 h3 h4 h5 h6
  intro pQ hpQ hcube
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  set L := Real.log n / ℓ
  have hL0 : 0 < L := by linarith
  have hXn : exp (d * L) ≤ n := by
    rw [← Real.le_log_iff_exp_le hn0]
    have : Real.log n = ℓ * L := by simp only [L]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hℓ hL0.le
  have hρ0 : 0 < ρ n := by show 0 < exp (d * L) / n * L ^ (-κ₃); positivity
  have hρle : ρ n ≤ min ρ₀ ρ₁ := by
    refine le_trans ?_ h6
    show exp (d * L) / n * L ^ (-κ₃) ≤ L ^ (-κ₃)
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hn0).2 hXn)
  have hρn : (n : ℝ) ^ (-(1 : ℝ)) ≤ ρ n := by
    show _ ≤ exp (d * L) / n * L ^ (-κ₃)
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h5
    rw [Real.rpow_neg_one, Real.rpow_neg hL0.le, div_mul_eq_mul_div, ← div_eq_mul_inv, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    rw [le_div_iff₀ (by positivity), one_mul]
    exact h5.trans (exp_le_exp.2 (by nlinarith))
  obtain ⟨g1, g2, -⟩ := H noise P' f S pQ (ρ n) hρ0 (hρle.trans (min_le_right _ _)) hcube (fun a ha => hno a ha pQ hpQ) n h2 hρn
    (x n) (h1 pQ hpQ (ρ n) hρ0 (hρle.trans (min_le_left _ _)) hcube)
  exact ⟨g1, g2⟩

/-- A ball inside an open set, with a taper. -/
lemma exists_ball_taper {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (c₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ closedBall c₀ r ⊆ U ∧
      ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ, IsTaper χ ∧ (∃ x, χ x ≠ 0) ∧
        Function.support χ ⊆ Taper.cube (fun i => c₀ i - r) (2 * r) ∧ ∀ x, x ∉ closedBall c₀ r → χ x = 0 := by
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU c₀ hc₀
  obtain ⟨χ, h1, h2, -, h3, h4⟩ := exists_taper_ball_cube c₀ (half_pos hε)
  exact ⟨c₀, ε / 2, half_pos hε, (closedBall_subset_ball (by linarith)).trans hb, χ, h1, h2, h3, h4⟩

/-- `κ₁` of `cor:far`(b),(c), a function of `d` and `β₋`: `κ₁b₋ = 2`. -/
def kap1 (d : ℕ) (βlo : ℝ) : ℝ := 2 / bMin d βlo

/-- `κ₃` of `cor:far`(b),(c), a function of `d` and `β₋`: `κ₃ = (κ₁+2)d+4`. -/
def kap3 (d : ℕ) (βlo : ℝ) : ℝ := (kap1 d βlo + 2) * d + 4

/-- **`cor:far`(b): quasi-uniform designs without noise.** -/
theorem cor_far_b_56c (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ none P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P) (hband : BandK iβ P f p₀)
    {C₀ : ℝ} (hC₀ : 2 ≤ C₀) {D : Set (EuclideanSpace ℝ (Fin d))} {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
    (hdes : QuasiDesign D ∅ x) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ),
      let L : ℕ → ℝ := fun n => 1 / d * Real.log n
      let κ : ℕ → ℝ := fun n => n * L n ^ (-((kap1 d βlo + 2) * d) - 2)
      (∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
        lawG (SigP none f (x n) p₀) (supEv (SigP none f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t) ≤
          ENNReal.ofReal (CN * L n ^ (kap3 d βlo * q) * exp (t / 2 - cκ * κ n))) ∧
      FarConsequences atTop (fun n => n) (fun n => SigP none f (x n)) p₀ P (fun n => Pfar iβ P p₀ C₀ (L n)) κ cκ := by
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
  obtain ⟨cκ, hcκ, CN, hCN, Hmain⟩ := far_bc hd S hc hC hP hPP hp₀ hband (ℓ := d) le_rfl hκ₁ hC₀ x hχ hne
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
      lawG (SigP none f (x n) p₀) (supEv (SigP none f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t) ≤
        ENNReal.ofReal (CN ^ q * L n ^ (((κ₁ + 2) * d + 4) * q) * exp (t / 2 - cκ * κ n)) := by
    filter_upwards [Hmain, hLt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h1 h2 h3 t ht
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
    have hL0 : 0 < L n := by linarith
    have h4 := h1 t ht
    rw [← eLn n, hexp n h3, div_self hn0.ne', one_mul] at h4
    refine h4.trans (le_of_eq ?_)
    rw [hκe, div_pow, ← Real.rpow_natCast (L n ^ (-((κ₁ + 2) * d + 4))) q, ← Real.rpow_mul hL0.le, neg_mul, Real.rpow_neg hL0.le, div_inv_eq_mul]
  refine ⟨hbound, consequences_of_exp (d := d) hd (fun n => SigP none f (x n)) _ hp₀ (hpd.mono fun n h => h p₀ hp₀) hLt
    (N := fun n => CN ^ q * L n ^ (((κ₁ + 2) * d + 4) * q)) (a := (κ₁ + 2) * d + 2) (B := CN ^ q + ((κ₁ + 2) * d + 4) * q) hcκ ?_ ?_ ?_ hbound⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hexp n hn, hκe]
  · filter_upwards [hLt.eventually_ge_atTop 1] with n hn
    have : 0 < L n := by linarith
    positivity
  · filter_upwards [hLt.eventually_ge_atTop 1] with n hn
    have hL0 : 0 < L n := by linarith
    have hCq : 0 < CN ^ q := by positivity
    rw [show ((CN ^ q + ((κ₁ + 2) * d + 4) * q)) * L n = CN ^ q * L n + ((κ₁ + 2) * d + 4) * q * L n by ring, exp_add]
    refine mul_le_mul ?_ ?_ (by positivity) (exp_pos _).le
    · have := add_one_le_exp (CN ^ q * L n); nlinarith
    · rw [Real.rpow_def_of_pos hL0]
      refine exp_le_exp.2 ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hL0).trans (by linarith)) (by positivity)

/-- **`cor:far`(c): measurement error.** The noise variance is the coordinate `a` of `p`; `β₀ = p₀ iβ`, `N_n = n^{1/(2β₀)}`,
`L = log N_n`. The design satisfies the fill-distance hypothesis of `prop:nlorders`, or `ass:nlregular` with a degree `m` such that
`2m+2+d > 2(β₊+1)`. -/
theorem cor_far_c_56c (hd : 1 ≤ d) {q : ℕ} {iβ a : Fin q} {P P' : Set (Fin q → ℝ)}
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
        lawG (SigP (some a) f (x n) p₀) (supEv (SigP (some a) f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t) ≤
          ENNReal.ofReal ((n : ℝ) ^ CN * exp (t / 2 - cκ * κ n))) ∧
      FarConsequences atTop (fun n => n) (fun n => SigP (some a) f (x n)) p₀ P (fun n => Pfar iβ P p₀ C₀ (L n)) κ cκ := by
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
  obtain ⟨cκ, hcκ, CN, hCN, Hmain⟩ := far_bc hd S hc hC hP hPP hp₀ hband (ℓ := 2 * p₀ iβ) hℓ hκ₁ hC₀ x hχ hne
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
      lawG (SigP (some a) f (x n) p₀) (supEv (SigP (some a) f (x n)) p₀ (Pfar iβ P p₀ C₀ (L n)) t) ≤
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
  refine ⟨hbound, consequences_of_exp (d := d) hd (fun n => SigP (some a) f (x n)) _ hp₀ (hpd.mono fun n h => h p₀ hp₀) hLt
    (N := fun n => (n : ℝ) ^ (3 * (q : ℝ) + 1)) (a := (κ₁ + 2) * d + 2) (B := (3 * (q : ℝ) + 1) * (2 * p₀ iβ)) hcκ ?_ ?_ ?_
      hbound⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hexp n hn, hκe]
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_def_of_pos hn0, eLn n hn]
    refine le_of_eq (congrArg exp ?_)
    field_simp

end MLEJets.Far56c
