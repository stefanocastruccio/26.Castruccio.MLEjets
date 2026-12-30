import MLEJets.Bridge.FarCore_56c
import MLEJets.Bridge.NlSparse_56c
import MLEJets.FarLatticeLip

/-!
# `cor:far`: the common argument of settings (b) and (c)

`far_bc`: with `L = log n/ℓ` (`ℓ = d` in (b), `ℓ = 2β₀` in (c)), `K = e^L L^{-κ₁}`, `ρ = e^{dL}n^{-1}L^{-κ₃}`,
`κ₃ = (κ₁+2)d+4`, from (FR1) for cubes of side `ρ`, (FR2) with errors `O(L^{-3/2})` and the band condition:
`P(sup_{𝒫_far}L_n ≥ -t) ≤ (C_N/ρ)^q e^{t/2-cκ}`, `κ = e^{dL}L^{-(κ₁+2)d-2}`.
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

/-- The band condition `eq:far-bandK`. -/
def BandK {q : ℕ} (iβ : Fin q) (P : Set (Fin q → ℝ)) (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (p₀ : Fin q → ℝ) :
    Prop :=
  ∃ cb > (0 : ℝ), ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∀ p ∈ P, 1 / Real.log K ≤ |p iβ - p₀ iβ| → ∀ a : ℝ,
    cb * min ((p iβ - p₀ iβ) ^ 2) 1 ≤
      (∫ ω in closedAnnulus (K / 2) K, min ((Real.log (f p ω / f p₀ ω) - a) ^ 2) 1) / K ^ d

/-- **(FR3) on a band** from the band condition (`lem:far-lattice`). -/
lemma sep_band (hd : 1 ≤ d) (C : ℝ) (hC : 0 < C) :
    ∃ C₀ cm c' C' : ℝ, 0 < C₀ ∧ 0 < cm ∧ 0 < c' ∧ 0 ≤ C' ∧
      ∀ (v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 → ∀ K s : ℝ, 1 ≤ K → 0 < s → s ≤ K / C₀ →
      cm * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K (openHalf v)).card : ℝ) ∧
      ∀ (b₁ b₀ c : ℝ) (g f₀ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < c → ClassGb b₁ c C g → ClassGb b₀ c C f₀ →
        c' * (2 * ((bandIdx d s K (openHalf v)).card : ℝ)) *
            ((∫ ω in closedAnnulus (K / 2) K, min (Real.log (g ω / f₀ ω) ^ 2) 1) / K ^ d - C' * (s / K)) ≤
          ∑ m ∈ bandIdx d s K (openHalf v), min (Real.log (g (lcPt d s m) / f₀ (lcPt d s m)) ^ 2) 1 := by
  obtain ⟨C₀, cm, Cm, c', C', hC₀, hcm, hCm, hc', hC', H⟩ := far_lattice_paper_lip (d := d) (by omega)
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  refine ⟨max C₀ (2 * √d + 1), cm, c', C' * (1 + 8 * C), by positivity, hcm, hc', by positivity,
    fun v hv K s hK hs hsK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hs1 : s ≤ K / C₀ := hsK.trans (div_le_div_of_nonneg_left hK0.le hC₀ (le_max_left _ _))
  have hs2 : √d * s / 2 ≤ K / 4 := by
    have h1 : s ≤ K / (2 * √d + 1) := hsK.trans (div_le_div_of_nonneg_left hK0.le (by positivity) (le_max_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨h1, -, h3⟩ := H (openHalf v) v (halfSpaceLike_open hv) K s hK hs hs1
  refine ⟨h1, fun b₁ b₀ c g f₀ hc hg hf₀ => ?_⟩
  have hgp : ∀ ω, 0 < g ω := fun ω => lt_of_lt_of_le (by positivity) (hg.lower ω)
  have hfp : ∀ ω, 0 < f₀ ω := fun ω => lt_of_lt_of_le (by positivity) (hf₀.lower ω)
  have hlg : ∀ (g : E → ℝ) (b : ℝ), ClassGb b c C g → (∀ ω, 0 < g ω) → ∀ ω, ω ≠ 0 →
      DifferentiableAt ℝ (fun x => Real.log (g x)) ω := fun g b hg hp ω hω =>
    ((hg.c1 ω hω).differentiableAt (by norm_num)).log (hp ω).ne'
  have hxe : (fun ω => Real.log (g ω / f₀ ω)) = fun ω => Real.log (g ω) - Real.log (f₀ ω) :=
    funext fun ω => Real.log_div (hgp ω).ne' (hfp ω).ne'
  have key := h3 (8 * C / K) (fun ω => Real.log (g ω / f₀ ω)) (by positivity)
    (fun ω => by simp only [hg.even, hf₀.even])
    ((hg.cont.measurable.div hf₀.cont.measurable).log) (fun k hk ζ hζ => ?_)
  · refine le_trans (le_of_eq ?_) key
    congr 2
    field_simp
  · -- mean value along the segment, which stays at distance `K/4` from the origin
    have hζ' : ‖ζ‖ ≤ K / 4 := hζ.trans hs2
    have hseg : ∀ y ∈ segment ℝ k (k + ζ), K / 4 ≤ ‖y‖ := by
      intro y hy
      rw [segment_eq_image'] at hy
      obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hy
      have e : k + θ • (k + ζ - k) = k + θ • ζ := by rw [add_sub_cancel_left]
      show K / 4 ≤ ‖k + θ • (k + ζ - k)‖
      rw [e]
      have h2 : ‖θ • ζ‖ ≤ K / 4 := by
        rw [norm_smul, Real.norm_of_nonneg h0]; nlinarith [norm_nonneg ζ]
      have h3 := norm_sub_norm_le k (-(θ • ζ))
      rw [sub_neg_eq_add, norm_neg] at h3
      have h4 : K / 2 ≤ ‖k‖ := hk.1
      linarith
    have hne : ∀ y ∈ segment ℝ k (k + ζ), y ≠ 0 := fun y hy h0 => by
      have := hseg y hy; rw [h0, norm_zero] at this; linarith
    have hb := (convex_segment k (k + ζ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun ω => Real.log (g ω / f₀ ω)) (C := 8 * C / K) (fun y hy => by
        rw [hxe]; exact (hlg g b₁ hg hgp y (hne y hy)).sub (hlg f₀ b₀ hf₀ hfp y (hne y hy))) (fun y hy => by
        rw [hxe]
        have h5 := ((hlg g b₁ hg hgp y (hne y hy)).hasFDerivAt.sub (hlg f₀ b₀ hf₀ hfp y (hne y hy)).hasFDerivAt).fderiv
        have h6 : fderiv ℝ (fun ω => Real.log (g ω) - Real.log (f₀ ω)) y = _ := h5
        rw [h6]
        have h7 : (1 + ‖y‖)⁻¹ ≤ 4 / K := by
          rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
          linarith [hseg y hy]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ C * (1 + ‖y‖)⁻¹ + C * (1 + ‖y‖)⁻¹ := add_le_add (hg.grad y (hne y hy)) (hf₀.grad y (hne y hy))
          _ ≤ C * (4 / K) + C * (4 / K) := by gcongr
          _ = _ := by ring) (left_mem_segment ℝ k (k + ζ)) (right_mem_segment ℝ k (k + ζ))
    rw [add_sub_cancel_left, Real.norm_eq_abs] at hb
    exact hb

/-- The budget: all three terms are `O(m x^{-3})`. -/
lemma budget_arith {x X m T δ' e c₀ m₀ a₁ a₂ a₃ τ : ℝ} (hx : 1 ≤ x) (hX : 0 < X) (hc₀ : 0 < c₀) (hm₀ : 0 < m₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hτ : 0 ≤ τ) (hm : m₀ * X * x ^ (-τ) ≤ m)
    (hT : T ≤ a₁ * X * x ^ (-τ) * x ^ (-3 : ℝ)) (hδ : δ' ≤ a₂ * x ^ (-τ) * x ^ (-3 : ℝ)) (he : e ≤ a₃ * x ^ (-3 : ℝ))
    (hbig : 2 * (a₁ / m₀ + cA * a₂ + CA * a₃) / (cA * c₀) ≤ x) :
    T + cA * m * δ' + CA * m * e ≤ cA * c₀ * m / x ^ 2 / 2 := by
  have hcA : 0 < cA := cA_pos
  have hCA : 0 < CA := by unfold CA; norm_num
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have p3 : 0 < x ^ (-3 : ℝ) := by positivity
  have hτ1 : x ^ (-τ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have h1 : T ≤ a₁ / m₀ * m * x ^ (-3 : ℝ) := by
    calc T ≤ a₁ / m₀ * (m₀ * X * x ^ (-τ)) * x ^ (-3 : ℝ) := hT.trans (le_of_eq (by field_simp))
      _ ≤ _ := by gcongr
  have h2 : cA * m * δ' ≤ cA * a₂ * m * x ^ (-3 : ℝ) := by
    have : δ' ≤ a₂ * x ^ (-3 : ℝ) := hδ.trans (by
      calc _ ≤ a₂ * 1 * x ^ (-3 : ℝ) := by gcongr
        _ = _ := by ring)
    calc _ ≤ cA * m * (a₂ * x ^ (-3 : ℝ)) := by gcongr
      _ = _ := by ring
  have h3 : CA * m * e ≤ CA * a₃ * m * x ^ (-3 : ℝ) := by
    calc _ ≤ CA * m * (a₃ * x ^ (-3 : ℝ)) := by gcongr
      _ = _ := by ring
  have e3 : x ^ (-3 : ℝ) = 1 / x ^ 2 / x := by
    rw [Real.rpow_neg hx0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp
  rw [div_le_iff₀ (by positivity)] at hbig
  calc _ ≤ (a₁ / m₀ + cA * a₂ + CA * a₃) * (m * x ^ (-3 : ℝ)) := by linarith
    _ ≤ (x * (cA * c₀) / 2) * (m * x ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [e3]; field_simp

/-- `f_p` itself, with its own smoothness, in the class with the enlarged constants of the brackets. -/
lemma FarSetting.classGb {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) {p : Fin q → ℝ} (hp : p ∈ P') :
    ClassGb (p iβ) (c * exp (-1)) (C * exp 1 + (C + 1)) (f p) := by
  have h1 : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have h2 : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
  have h3 : C ≤ C * exp 1 + (C + 1) := by nlinarith
  exact ⟨S.even p hp, S.cont p hp,
    fun ω => (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)).trans (S.lower p hp ω),
    fun ω => (S.upper p hp ω).trans (mul_le_mul_of_nonneg_right h3 (by positivity)), S.c1 p hp,
    fun ω hω => (S.grad p hp ω hω).trans (mul_le_mul_of_nonneg_right h3 (by positivity))⟩

/-- `x^a e^{-x} ≤ ε` for large `x`. -/
lemma ev_rpow_exp (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, x ^ a * exp (-x) ≤ ε := by
  have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos
  simp only [neg_mul, one_mul] at this
  exact this.eventually (ge_mem_nhds hε)

/-- The noise variances of the brackets are in `[0, Smax]`. -/
lemma sBr_range {q : ℕ} {noise : Option (Fin q)} {P : Set (Fin q → ℝ)} (hnv : ∀ a, noise = some a → ∀ p ∈ P, 0 ≤ p a)
    {Smax : ℝ} (hSm0 : 0 ≤ Smax) (hSm : ∀ a, noise = some a → ∀ p ∈ P, p a + 1 ≤ Smax) {p : Fin q → ℝ} (hp : p ∈ P)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ sBr noise p r ∧ sBr noise p r ≤ Smax ∧ (noise = none → sBr noise p r = 0) := by
  cases noise with
  | none => exact ⟨le_rfl, hSm0, fun _ => rfl⟩
  | some a =>
    have h5 := hnv a rfl p hp
    have h6 := hSm a rfl p hp
    exact ⟨show 0 ≤ p a + r by linarith, show p a + r ≤ Smax by linarith, fun h => by simp at h⟩

lemma nvar_eq_sBr {q : ℕ} (noise : Option (Fin q)) (p : Fin q → ℝ) : nvar noise p = sBr noise p 0 := by
  cases noise with
  | none => rfl
  | some a => show p a = p a + 0; rw [add_zero]

/-- The size conditions of `cor:far`(b),(c) as consequences of "`L` large". -/
lemma bc_numbers (hd : 1 ≤ d) {ℓ κ₁ τ K₀ Cs C' cb Lχ ρc ρi ρr : ℝ} (hℓ : d ≤ ℓ) (hκ₁ : 0 < κ₁) (hcb : 0 < cb) (hCs : 0 < Cs)
    (hC' : 0 ≤ C') (hLχ : 0 < Lχ) {n : ℕ} (hn3 : 3 ≤ n) {L : ℝ} (hlogn : Real.log n = ℓ * L) (hL1 : 1 ≤ L)
    (e2 : L ^ κ₁ * exp (-L) ≤ 1 / (max 1 K₀)) (e3 : L ^ (κ₁ + 2) * exp (-L) ≤ 1 / (4 * π / Lχ * Cs))
    (e4 : L ^ (κ₁ + 4) * exp (-L) ≤ cb / (2 * (C' * (4 * π / Lχ) + 1))) (e5 : L ^ (2 * κ₁) * exp (-L) ≤ 1)
    (e6 : L ^ (-(τ + 4)) ≤ min (min ρc ρi) (min ρr 1))
    {Kb sR ρ : ℝ} (hKbd : Kb = (L ^ κ₁)⁻¹ * exp L) (hsRd : sR = 2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ)
    (hρd : ρ = exp (d * L) / n * L ^ (-(τ + 4))) :
    (1 ≤ Kb ∧ K₀ ≤ Kb ∧ Kb ≤ n ∧ L / 2 ≤ Real.log Kb) ∧
    (0 < sR ∧ sR ≤ 4 * π / Lχ * L ^ 2 ∧ sR ≤ Kb / Cs ∧ C' * (sR / Kb) ≤ cb / L ^ 2 / 2) ∧
    (0 < ρ ∧ ρ ≤ L ^ (-(τ + 4)) ∧ ρ ≤ ρc ∧ ρ ≤ ρi ∧ ρ ≤ ρr ∧ ρ ≤ 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 < L := by linarith
  set as := 4 * π / Lχ
  have has : 0 < as := by positivity
  set R := ⌈L ^ 2⌉₊
  have hLk : 0 < L ^ κ₁ := by positivity
  have hexpL : 0 < exp L := exp_pos _
  have hKbi : Kb⁻¹ = L ^ κ₁ * exp (-L) := by rw [hKbd]; rw [mul_inv, inv_inv, ← exp_neg]
  have hKb0 : 0 < Kb := by rw [hKbd]; positivity
  have hKbK : max 1 K₀ ≤ Kb := by
    have h : Kb⁻¹ ≤ 1 / max 1 K₀ := by rw [hKbi]; exact e2
    rw [one_div] at h
    exact (inv_le_inv₀ hKb0 (by positivity)).1 h
  have hKb1 : 1 ≤ Kb := (le_max_left _ _).trans hKbK
  have hRl : (1 : ℝ) ≤ R := by
    have h := Nat.le_ceil (L ^ 2); have : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    exact this.trans h
  have hRu : (R : ℝ) ≤ 2 * L ^ 2 := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L ^ 2); have : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    linarith
  have hsR0 : 0 < sR := by rw [hsRd]; positivity
  have hsRu : sR ≤ as * L ^ 2 := by
    calc sR ≤ 2 * π * (2 * L ^ 2) / Lχ := by rw [hsRd]; gcongr
      _ = _ := by simp only [as]; ring
  -- `s/K`
  have hsK : sR / Kb ≤ as * (L ^ (κ₁ + 2) * exp (-L)) := by
    rw [div_eq_mul_inv, hKbi]
    calc _ ≤ (as * L ^ 2) * (L ^ κ₁ * exp (-L)) := mul_le_mul_of_nonneg_right hsRu (by positivity)
      _ = _ := by rw [Real.rpow_add hL0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hsK1 : sR ≤ Kb / Cs := by
    have h : sR / Kb ≤ 1 / Cs := hsK.trans (by
      calc _ ≤ as * (1 / (as * Cs)) := mul_le_mul_of_nonneg_left e3 has.le
        _ = _ := by field_simp)
    rw [div_le_iff₀ hKb0] at h; linarith [h, (by ring : 1 / Cs * Kb = Kb / Cs)]
  have hsK2 : C' * (sR / Kb) ≤ cb / L ^ 2 / 2 := by
    have h5 : L ^ (κ₁ + 2) * exp (-L) = (L ^ (κ₁ + 4) * exp (-L)) / L ^ 2 := by
      rw [show κ₁ + 4 = (κ₁ + 2) + 2 by ring, Real.rpow_add hL0 (κ₁ + 2), Real.rpow_two]
      field_simp
    calc _ ≤ C' * (as * ((L ^ (κ₁ + 4) * exp (-L)) / L ^ 2)) := by rw [← h5]; exact mul_le_mul_of_nonneg_left hsK hC'
      _ = (C' * as) * (L ^ (κ₁ + 4) * exp (-L)) / L ^ 2 := by ring
      _ ≤ (C' * as) * (cb / (2 * (C' * as + 1))) / L ^ 2 := by gcongr
      _ ≤ (cb / 2) / L ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h6 : 0 ≤ C' * as := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
      _ = _ := by ring
  have hXn : exp (d * L) ≤ n := by
    rw [← Real.le_log_iff_exp_le hn0, hlogn]; exact mul_le_mul_of_nonneg_right hℓ hL0.le
  have hX0 : 0 < exp (d * L) := exp_pos _
  have hratio : exp (d * L) / n ≤ 1 := (div_le_one hn0).2 hXn
  have hρ0 : 0 < ρ := by rw [hρd]; positivity
  have hρle : ρ ≤ L ^ (-(τ + 4)) := by
    rw [hρd]; exact mul_le_of_le_one_left (by positivity) hratio
  have hρ6 := hρle.trans e6
  have r1 : ρ ≤ ρc := hρ6.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : ρ ≤ ρi := hρ6.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : ρ ≤ ρr := hρ6.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : ρ ≤ 1 := hρ6.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKn : Kb ≤ n := by
    have h5 : exp L ≤ n := (exp_le_exp.2 (by nlinarith)).trans hXn
    have h6 : (L ^ κ₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hL1 hκ₁.le)
    calc Kb ≤ 1 * exp L := by
          rw [hKbd]; exact mul_le_mul_of_nonneg_right h6 hexpL.le
      _ ≤ n := by rw [one_mul]; exact h5
  have hlogK : L / 2 ≤ Real.log Kb := by
    have h5 : L ^ κ₁ ≤ exp (L / 2) := by
      have h6 : (L ^ κ₁) ^ 2 ≤ exp L := by
        have h7 : (L ^ κ₁) ^ 2 = L ^ (2 * κ₁) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
        rw [h7]
        have h8 : L ^ (2 * κ₁) * exp (-L) ≤ 1 := e5
        rw [exp_neg, ← div_eq_mul_inv, div_le_one hexpL] at h8; exact h8
      have h7 : exp L = exp (L / 2) ^ 2 := by rw [← exp_natCast_mul]; push_cast; ring_nf
      rw [h7] at h6
      exact (pow_le_pow_iff_left₀ hLk.le (exp_pos _).le (by norm_num)).1 h6
    have h6 : exp (L / 2) ≤ Kb := by
      rw [hKbd]
      rw [inv_mul_eq_div, le_div_iff₀ hLk]
      calc _ ≤ exp (L / 2) * exp (L / 2) := mul_le_mul_of_nonneg_left h5 (exp_pos _).le
        _ = _ := by rw [← exp_add]; ring_nf
    rw [Real.le_log_iff_exp_le hKb0]; exact h6
  exact ⟨⟨hKb1, (le_max_right _ _).trans hKbK, hKn, hlogK⟩, ⟨hsR0, hsRu, hsK1, hsK2⟩, hρ0, hρle, r1, r2, r3, r4⟩

/-- **(FR3) at one centre** in settings (b), (c). -/
lemma bc_sep {q : ℕ} {iβ : Fin q} {P : Set (Fin q → ℝ)} {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p₀ Q : Fin q → ℝ} (hQP : Q ∈ P) {cb K₀ c' C' C₀ L Kb sR m : ℝ} (hcb : 0 < cb) (hc' : 0 < c')
    (hm : 0 ≤ m) (hL1 : 1 ≤ L) (hC₀ : 2 ≤ C₀) (hK₀ : K₀ ≤ Kb) (hlogK : L / 2 ≤ Real.log Kb)
    (hsK2 : C' * (sR / Kb) ≤ cb / L ^ 2 / 2) (hfar : C₀ / L ≤ |Q iβ - p₀ iβ|)
    (hband : ∀ K, K₀ ≤ K → ∀ p ∈ P, 1 / Real.log K ≤ |p iβ - p₀ iβ| → ∀ a : ℝ, cb * min ((p iβ - p₀ iβ) ^ 2) 1 ≤
      (∫ ω in closedAnnulus (K / 2) K, min ((Real.log (f p ω / f p₀ ω) - a) ^ 2) 1) / K ^ d) {sg : ℝ}
    (hsep : c' * m * ((∫ ω in closedAnnulus (Kb / 2) Kb, min (Real.log (f Q ω / f p₀ ω) ^ 2) 1) / Kb ^ d -
      C' * (sR / Kb)) ≤ sg) : c' * cb / 2 * m / L ^ 2 ≤ sg := by
  have hL0 : 0 < L := by linarith
  have hq1 : 1 / Real.log Kb ≤ |Q iβ - p₀ iβ| := by
    refine le_trans ?_ hfar
    rw [div_le_div_iff₀ (by linarith) hL0]; nlinarith
  have hb := hband Kb hK₀ Q hQP hq1 0
  simp only [sub_zero] at hb
  have hb2 : cb / L ^ 2 ≤ cb * min ((Q iβ - p₀ iβ) ^ 2) 1 := by
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hcb.le
    · have h5 : 1 / L ≤ |Q iβ - p₀ iβ| := le_trans (div_le_div_of_nonneg_right (by linarith) hL0.le) hfar
      calc 1 / L ^ 2 = (1 / L) ^ 2 := (one_div_pow L 2).symm
        _ ≤ |Q iβ - p₀ iβ| ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        _ = _ := sq_abs _
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ hL1
  refine le_trans ?_ hsep
  have h6 : cb / L ^ 2 / 2 ≤ (∫ ω in closedAnnulus (Kb / 2) Kb, min (Real.log (f Q ω / f p₀ ω) ^ 2) 1) / Kb ^ d -
      C' * (sR / Kb) := by linarith
  calc _ = c' * m * (cb / L ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- The final arithmetic of `cor:far`(b),(c). -/
lemma bc_final (hd : 1 ≤ d) {ℓ κ₁ τ cm Lχ CB C4' CE' c₀ X nn m : ℝ} (hℓ : 0 < ℓ) (hτ : 0 ≤ τ) (hτd : τ = (κ₁ + 2) * d)
    (hcm : 0 < cm) (hLχ : 0 < Lχ) (hCB : 0 ≤ CB) (hC4 : 0 ≤ C4') (hCE' : 0 ≤ CE') (hc₀ : 0 < c₀) {L Kb sR ρ : ℝ} (hL1 : 1 ≤ L)
    (hXd : X = exp (d * L)) (hn0 : 0 < nn) (hKbd : Kb = (L ^ κ₁)⁻¹ * exp L) (hsR0 : 0 < sR) (hsRu : sR ≤ 4 * π / Lχ * L ^ 2)
    (hρd : ρ = X / nn * L ^ (-(τ + 4))) (hρle : ρ ≤ L ^ (-(τ + 4))) (hm1 : cm * Kb ^ d / sR ^ d ≤ m)
    (e1 : 2 * (CB * ℓ / 4 / (cm / (4 * π / Lχ) ^ d) + cA * (3 * C4' * ℓ) + CA * (2 * CE') ^ 2) / (cA * c₀) ≤ L) :
    nn * (CB * ρ * (ℓ * L)) / 4 + cA * m * (3 * C4' * ρ * (ℓ * L)) +
        CA * m * (CE' * L ^ (-(3 / 2) : ℝ) + CE' * L ^ (-(3 / 2) : ℝ)) ^ 2 ≤ cA * c₀ * m / L ^ 2 / 2 ∧
      cA * c₀ * (cm / (4 * π / Lχ) ^ d) / 2 * (X * L ^ (-(τ + 2))) ≤ cA * c₀ * m / L ^ 2 / 2 := by
  have hcA : 0 < cA := cA_pos
  have hCA : 0 < CA := by unfold CA; norm_num
  have hL0 : 0 < L := by linarith
  have hLk : 0 < L ^ κ₁ := by positivity
  have hX0 : 0 < X := by rw [hXd]; exact exp_pos _
  have hKb0 : 0 < Kb := by rw [hKbd]; positivity
  set as := 4 * π / Lχ
  have has : 0 < as := by positivity
  set m₀ := cm / as ^ d
  have hm₀ : 0 < m₀ := by positivity
  set εn := CE' * L ^ (-(3 / 2) : ℝ)
  have hmlow : m₀ * X * L ^ (-τ) ≤ m := by
    refine le_trans ?_ hm1
    have h5 : Kb ^ d = X * L ^ (-(κ₁ * d)) := by
      rw [hKbd, hXd, mul_pow, ← exp_natCast_mul, inv_pow, ← Real.rpow_natCast (L ^ κ₁) d, ← Real.rpow_mul hL0.le, Real.rpow_neg hL0.le]; ring
    have h6 : sR ^ d ≤ as ^ d * L ^ (2 * (d : ℝ)) := by
      calc sR ^ d ≤ (as * L ^ 2) ^ d := pow_le_pow_left₀ hsR0.le hsRu d
        _ = _ := by rw [mul_pow, ← pow_mul, ← Real.rpow_natCast L (2 * d)]; push_cast; ring
    rw [h5]
    calc _ = cm * (X * L ^ (-(κ₁ * d))) / (as ^ d * L ^ (2 * (d : ℝ))) := by
          have : L ^ (-τ) = L ^ (-(κ₁ * d)) / L ^ (2 * (d : ℝ)) := by
            rw [← Real.rpow_sub hL0]; congr 1; rw [hτd]; ring
          rw [this]; simp only [m₀]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) h6
  have e34 : L ^ (-(τ + 4)) * L = L ^ (-τ) * L ^ (-3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one L]
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
  have hbud := budget_arith (x := L) (X := X) (m := m) (T := nn * (CB * ρ * (ℓ * L)) / 4)
    (δ' := 3 * C4' * ρ * (ℓ * L)) (e := (εn + εn) ^ 2) (c₀ := c₀) (m₀ := m₀) (a₁ := CB * ℓ / 4) (a₂ := 3 * C4' * ℓ) (a₃ := (2 * CE') ^ 2) (τ := τ)
    hL1 hX0 hc₀ hm₀ (by positivity) (by positivity) (by positivity) hτ hmlow
    (by
      refine le_of_eq ?_
      calc _ = CB * ℓ / 4 * X * (L ^ (-(τ + 4)) * L) := by rw [hρd]; field_simp
        _ = _ := by rw [e34]; ring)
    (by
      calc _ ≤ 3 * C4' * L ^ (-(τ + 4)) * (ℓ * L) := by gcongr
        _ = 3 * C4' * ℓ * (L ^ (-(τ + 4)) * L) := by ring
        _ = _ := by rw [e34]; ring)
    (by
      have : (L ^ (-(3 / 2) : ℝ)) ^ 2 = L ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      refine le_of_eq ?_
      calc _ = (2 * CE') ^ 2 * (L ^ (-(3 / 2) : ℝ)) ^ 2 := by simp only [εn]; ring
        _ = _ := by rw [this])
    e1
  have hκlow : cA * c₀ * m₀ / 2 * (X * L ^ (-(τ + 2))) ≤ cA * c₀ * m / L ^ 2 / 2 := by
    have h5 : L ^ (-(τ + 2)) = L ^ (-τ) / L ^ 2 := by
      rw [show -(τ + 2) = -τ - 2 by ring, Real.rpow_sub hL0, Real.rpow_two]
    rw [h5]
    calc _ = cA * c₀ * (m₀ * X * L ^ (-τ)) / L ^ 2 / 2 := by ring
      _ ≤ _ := by gcongr
  exact ⟨hbud, hκlow⟩

set_option maxHeartbeats 1600000 in
/-- **The common argument of `cor:far`(b),(c) at one `n`**, all "large `n`" conditions explicit. -/
theorem far_bc_one (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P)
    {ℓ : ℝ} (hℓ : d ≤ ℓ) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) {C₀ : ℝ} (hC₀ : 2 ≤ C₀)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0)
    {Lχ : ℝ} (hLχ : 0 < Lχ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hnv : ∀ a, noise = some a → ∀ p ∈ P, 0 ≤ p a) {Smax : ℝ} (hSm0 : 0 ≤ Smax)
    (hSm : ∀ a, noise = some a → ∀ p ∈ P, p a + 1 ≤ Smax) {CB CE' : ℝ} (hCB : 0 ≤ CB) (hCE' : 0 ≤ CE')
    {cb K₀ : ℝ} (hcb : 0 < cb)
    (hband : ∀ K, K₀ ≤ K → ∀ p ∈ P, 1 / Real.log K ≤ |p iβ - p₀ iβ| → ∀ a : ℝ, cb * min ((p iβ - p₀ iβ) ^ 2) 1 ≤
      (∫ ω in closedAnnulus (K / 2) K, min ((Real.log (f p ω / f p₀ ω) - a) ^ 2) 1) / K ^ d)
    {Cs cm c' C' : ℝ} (hCs : 0 < Cs) (hcm : 0 < cm) (hc' : 0 < c') (hC' : 0 ≤ C')
    (Hsep : ∀ (v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 → ∀ K s : ℝ, 1 ≤ K → 0 < s → s ≤ K / Cs →
      cm * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K (openHalf v)).card : ℝ) ∧
      ∀ (b₁ b₀ c : ℝ) (g f₀ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < c → ClassGb b₁ c (C * exp 1 + (C + 1)) g →
        ClassGb b₀ c (C * exp 1 + (C + 1)) f₀ →
        c' * (2 * ((bandIdx d s K (openHalf v)).card : ℝ)) *
            ((∫ ω in closedAnnulus (K / 2) K, min (Real.log (g ω / f₀ ω) ^ 2) 1) / K ^ d - C' * (s / K)) ≤
          ∑ m ∈ bandIdx d s K (openHalf v), min (Real.log (g (lcPt d s m) / f₀ (lcPt d s m)) ^ 2) 1)
    {ρc Rb : ℝ} (hRb : 0 ≤ Rb)
    (Hcov : ∀ Pfar ⊆ P, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρc → ∃ s : Finset (Fin q → ℝ), (∀ pQ ∈ s, pQ ∈ Pfar ∧ cube pQ ρ ⊆ P') ∧
      (Pfar ⊆ ⋃ pQ ∈ s, cube pQ ρ) ∧ (s.card : ℝ) ≤ (4 * Rb / ρ + 2) ^ q)
    {ρi : ℝ}
    (Hi : ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρi → cube pQ ρ ⊆ P' →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), ∀ p ∈ cube pQ ρ,
        (SigP noise f t p - SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
        (SigBr noise f t pQ (C4 q C * ρ) ρ - SigP noise f t p).PosSemidef)
    {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (hpdn : ∀ p ∈ P, (SigP noise f x p).PosDef)
    {L : ℝ} (hlogn : Real.log n = ℓ * L)
    (e1 : max 1 (2 * (CB * ℓ / 4 / (cm / (4 * π / Lχ) ^ d) + cA * (3 * C4 q C * ℓ) + CA * (2 * CE') ^ 2) /
      (cA * (c' * cb / 2))) ≤ L)
    (e2 : L ^ κ₁ * exp (-L) ≤ 1 / (max 1 K₀)) (e3 : L ^ (κ₁ + 2) * exp (-L) ≤ 1 / (4 * π / Lχ * Cs))
    (e4 : L ^ (κ₁ + 4) * exp (-L) ≤ cb / (2 * (C' * (4 * π / Lχ) + 1))) (e5 : L ^ (2 * κ₁) * exp (-L) ≤ 1)
    (e6 : L ^ (-((κ₁ + 2) * d + 4)) ≤ min (min ρc ρi) (min (rho0 d q βlo C) 1))
    (e7 : L ^ (-(3 / 2) : ℝ) ≤ 1 / (40 * (CE' + 1)))
    (h1 : ∀ pQ ∈ P, cube pQ (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))) ⊆ P' →
        (exp (CB * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))) * Real.log n) •
            SigBr noise f x pQ (-(C4 q C * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))))
              (-(exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))) -
          SigBr noise f x pQ (C4 q C * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))))
            (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))).PosSemidef ∧
        (SigBr noise f x pQ (-(C4 q C * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))))
          (-(exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))))).PosDef)
    (W : Matrix (KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v ⊕ KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v) (Fin n) ℝ)
    (hW1 : ∀ g, ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) g →
      ‖nrmW (nomOn (fun k => kap χ * g (lcPt d (2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ) k)) (KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v)) W
        (specCov volume x g) - 1‖ ≤ CE' * L ^ (-(3 / 2) : ℝ))
    (hW2 : ∀ s2, 0 ≤ s2 → s2 ≤ Smax → (noise = none → s2 = 0) →
      s2 * ‖nrmW (nomOn (fun k => kap χ * f p₀ (lcPt d (2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ) k))
        (KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v)) W 1‖ ≤ CE' * L ^ (-(3 / 2) : ℝ)) (t : ℝ) :
    lawG (SigP noise f x p₀) (supEv (SigP noise f x) p₀ {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|} t) ≤
      ENNReal.ofReal (((4 * Rb + 2) / (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))) ^ q *
        exp (t / 2 - cA * (c' * cb / 2) * (cm / (4 * π / Lχ) ^ d) / 2 * (exp (d * L) * L ^ (-((κ₁ + 2) * d + 2))))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ0 : 0 < ℓ := by linarith
  have hβ := S.βlo_gt
  have hc1 : 0 < c * exp (-1) := by positivity
  have h4 := C4_pos iβ hC
  have hL1 : 1 ≤ L := (le_max_left _ _).trans e1
  have hL0 : 0 < L := by linarith
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hτ : 0 ≤ (κ₁ + 2) * (d : ℝ) := by positivity
  obtain ⟨Kb, hKbd⟩ : ∃ Kb, Kb = (L ^ κ₁)⁻¹ * exp L := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = ⌈L ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨sR, hsRd⟩ : ∃ sR, sR = 2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)) := ⟨_, rfl⟩
  obtain ⟨εn, hεd⟩ : ∃ εn, εn = CE' * L ^ (-(3 / 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨⟨hKb1, hKbK, hKn, hlogK⟩, ⟨hsR0, hsRu, hsK1, hsK2⟩, hρ0, hρle, r1, r2, r3, r4⟩ :=
    bc_numbers hd hℓ hκ₁ hcb hCs hC' hLχ hn3 hlogn hL1 e2 e3 e4 e5 e6 hKbd hsRd hρd
  have hεn : 0 ≤ εn := by rw [hεd]; positivity
  have hεs : εn + εn ≤ 1 / 20 := by
    have h1 : CE' * L ^ (-(3 / 2) : ℝ) ≤ CE' * (1 / (40 * (CE' + 1))) := mul_le_mul_of_nonneg_left e7 hCE'
    have h2 : CE' * (1 / (40 * (CE' + 1))) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [hεd]; linarith
  rw [← hρd] at h1 ⊢
  clear e2 e3 e4 e5 e6 e7
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ0 r3
  obtain ⟨s, hs1, hs2, hs3⟩ := Hcov {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|} (fun p hp => hp.1) ρ hρ0 r1
  have hQP : ∀ Q ∈ s, Q ∈ P := fun Q hQ => (hs1 Q hQ).1.1
  have hQP' : ∀ Q ∈ s, Q ∈ P' := fun Q hQ => hPP (hQP Q hQ)
  have hI := fun Q (hQ : Q ∈ s) => Hi Q ρ hρ0 r2 (hs1 Q hQ).2
  have hF1 := fun Q (hQ : Q ∈ s) => h1 Q (hQP Q hQ) (hs1 Q hQ).2
  have hkap : 0 < kap χ := by rw [← tN2_eq_kap hχ]; have := tN2_pos hχ hne; positivity
  have habsa : |C4 q C * ρ| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have hag : C4 q C * ρ ≤ βlo - d / 2 := by linarith
  have hδ0 : 0 ≤ CB * ρ * Real.log n := by rw [hlogn]; positivity
  obtain ⟨hm1, hsep⟩ := Hsep v hv Kb sR hKb1 hsR0 hsK1
  revert W
  rw [← hKbd, ← hεd, ← hsRd]
  obtain ⟨KS, hKS⟩ : ∃ KS, KS = KR Lχ ⌈L ^ 2⌉₊ Kb v := ⟨_, rfl⟩
  have hKS' : bandIdx d sR Kb (openHalf v) = KS := by rw [hKS, hsRd]; rfl
  rw [← hKS]
  intro W hW1 hW2
  rw [hKS'] at hm1 hsep
  have hsum : ∀ Q ∈ s, c' * cb / 2 * (2 * (KS.card : ℝ)) / L ^ 2 ≤
      ∑ k ∈ KS, min (Real.log (f Q (lcPt d sR k) / f p₀ (lcPt d sR k)) ^ 2) 1 := fun Q hQ =>
    bc_sep (hQP Q hQ) hcb hc' (by positivity) hL1 hC₀ hKbK hlogK hsK2 (hs1 Q hQ).1.2 hband
      (hsep (Q iβ) (p₀ iβ) (c * exp (-1)) (f Q) (f p₀) hc1 (S.classGb hc hC (hQP' Q hQ)) (S.classGb hc hC (hPP hp₀)))
  have hsBr : ∀ Q ∈ s, 0 ≤ sBr noise Q ρ ∧ sBr noise Q ρ ≤ Smax ∧ (noise = none → sBr noise Q ρ = 0) := fun Q hQ =>
    sBr_range hnv hSm0 hSm (hQP Q hQ) hρ0.le r4
  have hnv0 : 0 ≤ nvar noise p₀ ∧ nvar noise p₀ ≤ Smax ∧ (noise = none → nvar noise p₀ = 0) := by
    rw [nvar_eq_sBr]; exact sBr_range hnv hSm0 hSm hp₀ le_rfl zero_le_one
  have hbrG : ∀ Q ∈ s, ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) (br f Q (C4 q C * ρ)) := fun Q hQ =>
    S.classG hc hC (hQP' Q hQ) habsa hag
  have hf0G : ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) (f p₀) := by
    have := S.classG hc hC (hPP hp₀) (a := 0) (by simp) (by linarith)
    rwa [br_zero] at this
  have hmain := far_main_one (Sig := SigP noise f x) (p₀ := p₀) (P := P)
    (A := {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|}) (fun p hp => hp.1) hp₀ hpdn s (fun Q => cube Q ρ) hs2
    (Sm := fun Q => SigBr noise f x Q (-(C4 q C * ρ)) (-ρ)) (Ssig := fun Q => specCov volume x (br f Q (C4 q C * ρ)))
    (sQ := fun Q => sBr noise Q ρ) (S₀sig := specCov volume x (f p₀)) (s₀ := nvar noise p₀) rfl hnv0.1
    (fun Q hQ => (hsBr Q hQ).1) (fun Q hQ => by
      show (_)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, specCov_symm]) (fun Q hQ => (hF1 Q hQ).2)
    (δ := CB * ρ * Real.log n) (δ' := 3 * C4 q C * ρ * Real.log n) (ε := εn) (ε' := εn) (c₀ := c' * cb / 2) (L := L)
    hδ0 hεn hεn hεs (fun Q hQ p hp _ => (hI Q hQ n x p hp).1)
    (fun Q hQ p hp _ => (hI Q hQ n x p hp).2) (fun Q hQ => (hF1 Q hQ).1)
    (fun Q hQ => by
      have h5 := (hF1 Q hQ).2.add_posSemidef ((hI Q hQ n x Q (mem_closedBall_self (by positivity))).1.add
        (hI Q hQ n x Q (mem_closedBall_self (by positivity))).2)
      have e : SigBr noise f x Q (-(C4 q C * ρ)) (-ρ) + ((SigP noise f x Q -
          SigBr noise f x Q (-(C4 q C * ρ)) (-ρ)) + (SigBr noise f x Q (C4 q C * ρ) ρ - SigP noise f x Q)) =
          SigBr noise f x Q (C4 q C * ρ) ρ := by abel
      rw [e] at h5; exact h5)
    KS W (D₀ := fun k => kap χ * f p₀ (lcPt d sR k)) (DQ := fun Q k => kap χ * br f Q (C4 q C * ρ) (lcPt d sR k))
    (fun k => mul_pos hkap (S.pos hc (hPP hp₀) _)) (fun Q hQ k => mul_pos hkap (S.br_pos hc (hQP' Q hQ) _ _))
    (hW1 _ hf0G) (fun Q hQ => hW1 _ (hbrG Q hQ)) (hW2 _ hnv0.1 hnv0.2.1 hnv0.2.2)
    (fun Q hQ => hW2 _ (hsBr Q hQ).1 (hsBr Q hQ).2.1 (hsBr Q hQ).2.2)
    (fun Q k => Real.log (f Q (lcPt d sR k) / f p₀ (lcPt d sR k))) (fun Q hQ k hk => by
      have p1 := S.pos hc (hQP' Q hQ) (lcPt d sR k)
      have p2 := S.pos hc (hPP hp₀) (lcPt d sR k)
      have p3 := S.br_pos hc (hQP' Q hQ) (C4 q C * ρ) (lcPt d sR k)
      have h5 : ‖lcPt d sR k‖ ≤ Kb := by
        rw [← hKS'] at hk; exact ((mem_bandIdx hsR0 k).1 hk).1.2
      rw [mul_div_mul_left _ _ hkap.ne', Real.log_div p3.ne' p2.ne', Real.log_div p1.ne' p2.ne', sub_sub_sub_cancel_right]
      have e : Real.log (br f Q (C4 q C * ρ) (lcPt d sR k)) - Real.log (f Q (lcPt d sR k)) =
          C4 q C * ρ * (1 + Real.log (1 + ‖lcPt d sR k‖)) := by
        unfold br; rw [Real.log_mul p1.ne' (exp_pos _).ne', Real.log_exp]; ring
      rw [e, abs_of_nonneg (mul_nonneg a0.le (brW_nonneg' _))]
      exact far_brackets_iii_deltaPrime hn3' a0.le (norm_nonneg _) (h5.trans hKn)) hsum t
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hbud, hκlow⟩ := bc_final hd (nn := (n : ℝ)) (m := 2 * (KS.card : ℝ)) (c₀ := c' * cb / 2) (C4' := C4 q C) hℓ0 hτ rfl
    hcm hLχ hCB h4.le hCE' (by positivity) hL1 rfl (by linarith) hKbd hsR0 hsRu hρd hρle hm1 ((le_max_right _ _).trans e1)
  rw [← hlogn, ← hεd] at hbud
  have hcard : (s.card : ℝ) ≤ ((4 * Rb + 2) / ρ) ^ q := by
    refine hs3.trans (pow_le_pow_left₀ (by positivity) ?_ q)
    rw [add_div]
    have : (2 : ℝ) ≤ 2 / ρ := by rw [le_div_iff₀ hρ0]; linarith
    linarith
  refine (exp_budget (Nat.cast_nonneg _) hbud hκlow).trans ?_
  exact mul_le_mul_of_nonneg_right hcard (exp_pos _).le

set_option maxHeartbeats 1600000 in
/-- **The common argument of `cor:far`(b),(c).** -/
theorem far_bc (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P)
    (hband : BandK iβ P f p₀) {ℓ : ℝ} (hℓ : d ≤ ℓ) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) {C₀ : ℝ} (hC₀ : 2 ≤ C₀)
    (x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0)
    {Lχ : ℝ} (hLχ : 0 < Lχ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hpd : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, (SigP noise f (x n) p).PosDef)
    (hnv : ∀ a, noise = some a → ∀ p ∈ P, 0 ≤ p a)
    {CB : ℝ} (hCB : 0 ≤ CB)
    (H1 : let ρ : ℕ → ℝ := fun n => exp (d * (Real.log n / ℓ)) / n * (Real.log n / ℓ) ^ (-((κ₁ + 2) * d + 4))
      ∀ᶠ n : ℕ in atTop, ∀ pQ ∈ P, cube pQ (ρ n) ⊆ P' →
        (exp (CB * ρ n * Real.log n) • SigBr noise f (x n) pQ (-(C4 q C * ρ n)) (-ρ n) -
          SigBr noise f (x n) pQ (C4 q C * ρ n) (ρ n)).PosSemidef ∧
        (SigBr noise f (x n) pQ (-(C4 q C * ρ n)) (-ρ n)).PosDef)
    (H2 : ∀ Smax : ℝ, 0 ≤ Smax → ∃ CE' ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log n / ℓ
      let R := ⌈L ^ 2⌉₊
      let KS := KR Lχ R ((L ^ κ₁)⁻¹ * exp L) v
      ∃ W : Matrix (KS ⊕ KS) (Fin n) ℝ,
        (∀ g, ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) g →
          ‖nrmW (nomOn (fun k => kap χ * g (lcPt d (2 * π * R / Lχ) k)) KS) W (specCov volume (x n) g) - 1‖ ≤
            CE' * L ^ (-(3 / 2) : ℝ)) ∧
        ∀ s2, 0 ≤ s2 → s2 ≤ Smax → (noise = none → s2 = 0) →
          s2 * ‖nrmW (nomOn (fun k => kap χ * f p₀ (lcPt d (2 * π * R / Lχ) k)) KS) W 1‖ ≤ CE' * L ^ (-(3 / 2) : ℝ)) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log n / ℓ
      ∀ t : ℝ, 0 ≤ t →
        lawG (SigP noise f (x n) p₀)
            (supEv (SigP noise f (x n)) p₀ {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|} t) ≤
          ENNReal.ofReal ((CN / (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))) ^ q *
            exp (t / 2 - cκ * (exp (d * L) * L ^ (-((κ₁ + 2) * d + 2))))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hβ := S.βlo_gt
  set c1 := c * exp (-1)
  set C1 := C * exp 1 + (C + 1)
  have hc1 : 0 < c1 := by positivity
  have hC1 : 0 < C1 := by positivity
  have hcA : 0 < cA := cA_pos
  have hCA : 0 < CA := by unfold CA; norm_num
  set τ := (κ₁ + 2) * d
  have hτ : 2 ≤ τ := by simp only [τ]; nlinarith
  -- the noise range
  obtain ⟨Smax, hSm0, hSm⟩ : ∃ Smax ≥ (0 : ℝ), ∀ a, noise = some a → ∀ p ∈ P, p a + 1 ≤ Smax := by
    obtain ⟨B, hB⟩ := hP.isBounded.exists_norm_le
    refine ⟨|B| + 1, by positivity, fun a _ p hp => ?_⟩
    have := (le_abs_self (p a)).trans ((norm_le_pi_norm p a).trans (hB p hp))
    linarith [le_abs_self B]
  obtain ⟨CE', hCE', H2⟩ := H2 Smax hSm0
  obtain ⟨cb, hcb, K₀, hband⟩ := hband
  obtain ⟨Cs, cm, c', C', hCs, hcm, hc', hC', Hsep⟩ := sep_band hd C1 hC1
  obtain ⟨ρc, hρc, Rb, hRb, Hcov⟩ := far_cover_56c hP S.isOpen hPP
  obtain ⟨ρi, hρi, _, _, _, _, Hi⟩ := far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  have h4 := C4_pos iβ hC
  set ρr := rho0 d q βlo C
  have hρr : 0 < ρr := rho0_pos iβ hC hβ
  set as := 4 * π / Lχ
  have has : 0 < as := by positivity
  set c₀ := c' * cb / 2
  have hc₀ : 0 < c₀ := by positivity
  set m₀ := cm / as ^ d
  have hm₀ : 0 < m₀ := by positivity
  set a₁ := CB * ℓ / 4
  set a₂ := 3 * C4 q C * ℓ
  set a₃ := (2 * CE') ^ 2
  refine ⟨cA * c₀ * m₀ / 2, by positivity, 4 * Rb + 2, by positivity, ?_⟩
  -- eventualities in `x = L`
  have hLt : Tendsto (fun n : ℕ => Real.log n / ℓ) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hℓ0
  have E1 := hLt.eventually_ge_atTop (max 1 (2 * (a₁ / m₀ + cA * a₂ + CA * a₃) / (cA * c₀)))
  -- `K ≥ max(1, K₀)`, `s ≤ K/C_s`, `C' s/K ≤ cb L^{-2}/2`, `log K ≥ L/2`
  have E2 := hLt.eventually (ev_rpow_exp κ₁ (ε := 1 / (max 1 K₀)) (by positivity))
  have E3 := hLt.eventually (ev_rpow_exp (κ₁ + 2) (ε := 1 / (as * Cs)) (by positivity))
  have E4 := hLt.eventually (ev_rpow_exp (κ₁ + 4) (ε := cb / (2 * (C' * as + 1))) (by positivity))
  have E5 := hLt.eventually (ev_rpow_exp (2 * κ₁) (ε := 1) one_pos)
  have hrp : ∀ {e : ℝ}, 0 < e → ∀ {η : ℝ}, 0 < η → ∀ᶠ y : ℝ in atTop, y ^ (-e) ≤ η := fun he η hη =>
    (tendsto_rpow_neg_atTop he).eventually (ge_mem_nhds hη)
  have E6 := hLt.eventually (hrp (by linarith : 0 < τ + 4) (lt_min (lt_min hρc hρi) (lt_min hρr one_pos)))
  have E7 := hLt.eventually (hrp (by norm_num : (0 : ℝ) < 3 / 2) (by positivity : 0 < 1 / (40 * (CE' + 1))))
  filter_upwards [E1, E2, E3, E4, E5, E6, E7, hpd, H1, H2, eventually_ge_atTop 3] with n e1 e2 e3 e4 e5 e6 e7 hpdn h1 h2 hn3
  intro L t _
  obtain ⟨W, hW1, hW2⟩ := h2
  exact far_bc_one hd S hc hC hPP hp₀ hℓ hκ₁ hC₀ hχ hne hLχ hv hnv hSm0 hSm hCB hCE' hcb hband hCs hcm hc' hC' Hsep hRb Hcov
    (fun pQ ρ h h' h'' => (Hi noise P' f S pQ ρ h h' h'').2.1) hn3 (x n) hpdn (mul_div_cancel₀ _ hℓ0.ne').symm e1 e2 e3 e4 e5
    e6 e7 h1 W hW1 hW2 t

end MLEJets.Far56c
