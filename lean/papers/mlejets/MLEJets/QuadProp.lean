import Mathlib
import MLEJets.Skeleton.Part1
import MLEJets.QuadThresholds

/-!
# `prop:quad` (b), (c) and the formulas of (a); the new sentence of `prop:quorders`

Paper: `part1.tex`, Proposition `prop:quad` and its proof; Proposition `prop:quorders` (last sentence).

* (a), formulas (`quad_V_lt`, `quad_V_boundary`): from `quad-eq:DN`, `κ_χ = L^d/(|D| eff χ)` and
  `log N = a log(1/h)`, `V_j = κ_χ (G⁻¹)_{jj}/D_{N,jj}` has the stated equivalents.
* `eff_info_equiv`: `Δ_n I_n Δ_n → 1` (Theorem `thm:gdlan`(a), named hypothesis) gives
  `I^eff_n(a) = {(I_n⁻¹)_{aa}}⁻¹ = Δ_{n,aa}^{-2}(1 + o(1))` (continuity of the matrix inverse).
* (b) (`quad_b_tau`, `quad_b_theta`): `I^eff_n(τ) V₀ ∼ (2π)^d/(|D| eff |B₁|) · n/N^d` and
  `I^eff_n(θ₁) V₁ → 1/(a eff χ)`; `n/N^d = n^{1-a}` on design (I) (`n_div_Npow_iid`) and
  `n/N^d ∼ |D|^a n^{1-a}` on design (II) (`n_div_Npow_strat`), and `log(1/h)/log n → 1/d` (`log_inv_h_div_log_n`).
* (c) (`quad_c_upper`, `quad_c_lower`, `quad_c_iid`): `(I_n)_{jj} V_j ≤ C (n/N^d)^{1-2γ_j/d}`,
  `I^eff_n V_j ≥ c (n/N^d)^{1-2γ_j/d}`, and `(I_n)_{jj} V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`.
* `prop:quorders`, new sentence (`quorders_info_known`): with the smoothness known, the first part of
  Assumption `ass:quasi` suffices for Assumption `ass:info`: the lower bound (first part of `ass:quasi`) and the upper
  bound `I_{aa} ≤ C∫m_a²` (every design: `gd-lem:bessel`(c), `lem:gdhs`(d)) give `λ_min(Γ_n) ≥ c/C`; no separation
  and no moment condition enter. `eff_info_ge`: then `I^eff_n(ϑ_j) ≥ (c/C) I_{n,jj}`, the step used in (c).
-/

open Filter Topology Asymptotics Matrix Real

namespace MLEJets.Quad

variable {ι : Type*} {l : Filter ι}

/-! ### (a): the asymptotic variances -/

/-- **`prop:quad`(a), `γ_j < d/2`.** If `D_{N,jj} ∼ ½‖ẽ_j‖²(L/2π)^d N^{d-2γ_j}/(d-2γ_j)` (`quad-eq:DN`) and
`V_j = κ_χ (G⁻¹)_{jj}/D_{N,jj}` with `κ_χ = L^d/(|D| eff χ)`, then
`V_j ∼ 2(d-2γ_j)(2π)^d (G⁻¹)_{jj}/(|D| eff χ ‖ẽ_j‖² N^{d-2γ_j})`. -/
theorem quad_V_lt {D N V : ι → ℝ} {e L Dvol eff G d γ : ℝ} (hγ : γ < d / 2) (he : 0 < e) (hL : 0 < L)
    (hDvol : 0 < Dvol) (heff : 0 < eff) (hN : ∀ᶠ i in l, 0 < N i)
    (hDN : D ~[l] fun i => 1 / 2 * e * (L / (2 * π)) ^ d * N i ^ (d - 2 * γ) / (d - 2 * γ))
    (hV : ∀ i, V i = L ^ d / (Dvol * eff) * G / D i) :
    V ~[l] fun i => 2 * (d - 2 * γ) * (2 * π) ^ d * G / (Dvol * eff * e * N i ^ (d - 2 * γ)) := by
  have hπ := Real.pi_pos
  have hdg : 0 < d - 2 * γ := by linarith
  have hq := (IsEquivalent.refl (u := fun _ : ι => L ^ d / (Dvol * eff) * G) (l := l)).div hDN
  have hVeq : V = (fun _ : ι => L ^ d / (Dvol * eff) * G) / D := by funext i; simp [hV]
  rw [hVeq]
  refine hq.congr_right (hN.mono fun i hi => ?_)
  simp only [Pi.div_apply]
  have hNp : 0 < N i ^ (d - 2 * γ) := rpow_pos_of_pos hi _
  rw [div_rpow hL.le (by positivity)]
  have : 0 < L ^ d := rpow_pos_of_pos hL _
  have : 0 < (2 * π) ^ d := rpow_pos_of_pos (by positivity) _
  field_simp

/-- **`prop:quad`(a), `γ_J = d/2`.** If `D_{N,JJ} ∼ ½‖ẽ_J‖²(L/2π)^d log N`, `N = h^{-a}` and
`V_J = κ_χ (G⁻¹)_{JJ}/D_{N,JJ}` with `(G⁻¹)_{JJ} = 1`, then `V_J ∼ 2(2π)^d/(|D| eff χ ‖ẽ_J‖² a log(1/h))`. -/
theorem quad_V_boundary {D N V h : ι → ℝ} {e L Dvol eff d a : ℝ} (ha : 0 < a) (he : 0 < e) (hL : 0 < L)
    (hDvol : 0 < Dvol) (heff : 0 < eff) (hh : ∀ᶠ i in l, 0 < h i ∧ h i < 1) (hNh : ∀ i, N i = h i ^ (-a))
    (hDN : D ~[l] fun i => 1 / 2 * e * (L / (2 * π)) ^ d * Real.log (N i))
    (hV : ∀ i, V i = L ^ d / (Dvol * eff) * 1 / D i) :
    V ~[l] fun i => 2 * (2 * π) ^ d / (Dvol * eff * e * (a * Real.log (1 / h i))) := by
  have hπ := Real.pi_pos
  have hq := (IsEquivalent.refl (u := fun _ : ι => L ^ d / (Dvol * eff) * 1) (l := l)).div hDN
  have hVeq : V = (fun _ : ι => L ^ d / (Dvol * eff) * 1) / D := by funext i; simp [hV]
  rw [hVeq]
  refine hq.congr_right (hh.mono fun i ⟨hi0, hi1⟩ => ?_)
  simp only [Pi.div_apply]
  have hlogN : Real.log (N i) = a * Real.log (1 / h i) := by
    rw [hNh, Real.log_rpow hi0, one_div, Real.log_inv]; ring
  have hl : 0 < Real.log (1 / h i) := Real.log_pos (by rw [lt_div_iff₀ hi0]; linarith)
  rw [hlogN, div_rpow hL.le (by positivity)]
  have : 0 < L ^ d := rpow_pos_of_pos hL _
  have : 0 < (2 * π) ^ d := rpow_pos_of_pos (by positivity) _
  field_simp

/-! ### Efficient information from `Δ_n I_n Δ_n → 1` -/

/-- **`thm:gdlan`(a) ⇒ efficient information.** If `Δ_n I_n Δ_n → 1` with `Δ_n = diag(δ_n)`, `δ_n > 0`, then
`I^eff_n(a) Δ_{n,aa}² → 1`, where `I^eff_n(a) = 1/(I_n⁻¹)_{aa}`. -/
theorem eff_info_equiv {q : ℕ} {I : ι → Matrix (Fin q) (Fin q) ℝ} {δ : ι → Fin q → ℝ}
    (hδ : ∀ i a, 0 < δ i a)
    (hΓ : Tendsto (fun i => diagonal (δ i) * I i * diagonal (δ i)) l (𝓝 1)) (a : Fin q) :
    Tendsto (fun i => 1 / (I i)⁻¹ a a * δ i a ^ 2) l (𝓝 1) := by
  have hcont : ContinuousAt Inv.inv (1 : Matrix (Fin q) (Fin q) ℝ) := by
    refine continuousAt_matrix_inv 1 ?_
    rw [det_one]
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero
  have hinv : Tendsto (fun i => (diagonal (δ i) * I i * diagonal (δ i))⁻¹) l (𝓝 1) := by
    have := hcont.tendsto.comp hΓ
    rwa [inv_one] at this
  have hent : Tendsto (fun i => (diagonal (δ i) * I i * diagonal (δ i))⁻¹ a a) l (𝓝 1) := by
    have h1 := tendsto_pi_nhds.mp hinv a
    have h2 := tendsto_pi_nhds.mp h1 a
    simpa using h2
  have hdinv : ∀ i, (diagonal (δ i))⁻¹ = diagonal fun j => (δ i j)⁻¹ := fun i => by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    have : (fun j => (δ i j)⁻¹ * δ i j) = fun _ => (1 : ℝ) := funext fun j => inv_mul_cancel₀ (hδ i j).ne'
    rw [this, diagonal_one]
  have heq : ∀ i, (diagonal (δ i) * I i * diagonal (δ i))⁻¹ a a = (δ i a)⁻¹ * (I i)⁻¹ a a * (δ i a)⁻¹ := by
    intro i
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hdinv, ← Matrix.mul_assoc, mul_diagonal, diagonal_mul]
  have := hent.inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr fun i => ?_
  rw [heq]
  have := (hδ i a).ne'
  by_cases h0 : (I i)⁻¹ a a = 0
  · simp [h0]
  · field_simp

/-! ### (b): leading and boundary coefficients -/

/-- **`prop:quad`(b), leading coefficient.** From `I^eff_n(τ) ∼ n/2` and `V₀ ∼ 2(2π)^d/(|D| eff χ |B₁| N^d)`
(`quad_V_lt` with `γ₀ = 0`, `‖ẽ₀‖² = d|B₁|`, `(G⁻¹)₀₀ = 1`): `I^eff_n(τ) V₀ ∼ (2π)^d/(|D| eff χ |B₁|) · n/N^d`. -/
theorem quad_b_tau {Ieff V n N : ι → ℝ} {d Dvol eff B1 : ℝ}
    (hI : Ieff ~[l] fun i => n i / 2)
    (hV : V ~[l] fun i => 2 * (2 * π) ^ d / (Dvol * eff * B1 * N i ^ d)) :
    (fun i => Ieff i * V i) ~[l] fun i => (2 * π) ^ d / (Dvol * eff * B1) * (n i / N i ^ d) := by
  refine (hI.mul hV).congr_right (Eventually.of_forall fun i => ?_)
  simp only [Pi.mul_apply]
  ring

/-- `V₀` in the form of (b): `quad_V_lt` with `γ = 0`, `‖ẽ₀‖² = |S^{d-1}| = d|B₁|`, `(G⁻¹)₀₀ = 1`. -/
theorem quad_V0 {D N V : ι → ℝ} {L Dvol eff d B1 : ℝ} (hd : 0 < d) (hB1 : 0 < B1) (hL : 0 < L)
    (hDvol : 0 < Dvol) (heff : 0 < eff) (hN : ∀ᶠ i in l, 0 < N i)
    (hDN : D ~[l] fun i => 1 / 2 * (d * B1) * (L / (2 * π)) ^ d * N i ^ (d - 2 * 0) / (d - 2 * 0))
    (hV : ∀ i, V i = L ^ d / (Dvol * eff) * 1 / D i) :
    V ~[l] fun i => 2 * (2 * π) ^ d / (Dvol * eff * B1 * N i ^ d) := by
  have := quad_V_lt (γ := 0) (by linarith) (by positivity) hL hDvol heff hN hDN hV
  refine this.congr_right (hN.mono fun i hi => ?_)
  have : 0 < N i ^ d := rpow_pos_of_pos hi _
  simp only [mul_zero, sub_zero]
  field_simp

/-- **`prop:quad`(b), boundary coefficient.** From `I^eff_n(θ₁) ∼ κ₁ log n`, `κ₁ = |D|‖ẽ₁‖²/(2d(2π)^d)`,
`V₁ ∼ 2(2π)^d/(|D| eff χ ‖ẽ₁‖² a log(1/h))` (`quad_V_boundary`) and `log(1/h)/log n → 1/d`:
`I^eff_n(θ₁) V₁ → 1/(a eff χ)`. -/
theorem quad_b_theta {Ieff V n h : ι → ℝ} {d Dvol eff e a : ℝ} (hd : 0 < d) (hDvol : 0 < Dvol) (heff : 0 < eff)
    (he : 0 < e) (ha : 0 < a)
    (hI : Ieff ~[l] fun i => Dvol * e / (2 * d * (2 * π) ^ d) * Real.log (n i))
    (hV : V ~[l] fun i => 2 * (2 * π) ^ d / (Dvol * eff * e * (a * Real.log (1 / h i))))
    (hlog : Tendsto (fun i => Real.log (1 / h i) / Real.log (n i)) l (𝓝 (1 / d)))
    (hpos : ∀ᶠ i in l, 0 < Real.log (n i) ∧ 0 < Real.log (1 / h i)) :
    Tendsto (fun i => Ieff i * V i) l (𝓝 (1 / (a * eff))) := by
  have hπ := Real.pi_pos
  have h2 : 0 < (2 * π) ^ d := rpow_pos_of_pos (by positivity) _
  refine (hI.mul hV).symm.tendsto_nhds ?_
  have hlim : Tendsto (fun i => (1 / (d * a * eff)) * (Real.log (1 / h i) / Real.log (n i))⁻¹) l
      (𝓝 ((1 / (d * a * eff)) * (1 / d)⁻¹)) := (hlog.inv₀ (by positivity)).const_mul _
  have hval : (1 / (d * a * eff)) * (1 / d)⁻¹ = 1 / (a * eff) := by field_simp
  rw [hval] at hlim
  refine hlim.congr' (hpos.mono fun i ⟨h1, h2'⟩ => ?_)
  simp only [Pi.mul_apply]
  field_simp

/-- Design (I): with `h = n^{-1/d}` and `N = h^{-a}`, `n/N^d = n^{1-a}`. -/
theorem n_div_Npow_iid {n : ℝ} (hn : 0 < n) {d a : ℝ} (hd : 0 < d) :
    n / ((n ^ (-(1 / d))) ^ (-a)) ^ d = n ^ (1 - a) := by
  rw [← rpow_mul hn.le, ← rpow_mul hn.le, rpow_sub hn, rpow_one]
  congr 1
  field_simp

/-- Design (II): if `h^{-d}/(n/|D|) → 1` and `N = h^{-a}`, then `(n/N^d)/(|D|^a n^{1-a}) → 1`. -/
theorem n_div_Npow_strat {n h N : ι → ℝ} {d a Dvol : ℝ} (hDvol : 0 < Dvol)
    (hpos : ∀ᶠ i in l, 0 < h i ∧ 0 < n i) (hNh : ∀ i, N i = h i ^ (-a))
    (hn : Tendsto (fun i => h i ^ (-d) / (n i / Dvol)) l (𝓝 1)) :
    Tendsto (fun i => (n i / N i ^ d) / (Dvol ^ a * n i ^ (1 - a))) l (𝓝 1) := by
  have h1 : Tendsto (fun i => (h i ^ (-d) / (n i / Dvol)) ^ (-a)) l (𝓝 1) := by
    have := (continuousAt_rpow_const 1 (-a) (Or.inl one_ne_zero)).tendsto.comp hn
    rw [Real.one_rpow] at this; exact this
  refine h1.congr' (hpos.mono fun i ⟨hh, hn0⟩ => ?_)
  have hx : 0 < n i / Dvol := div_pos hn0 hDvol
  have hhd : 0 < h i ^ (-d) := rpow_pos_of_pos hh _
  have hN0 : 0 < N i := by rw [hNh]; exact rpow_pos_of_pos hh _
  have hNd : 0 < N i ^ d := rpow_pos_of_pos hN0 _
  have hDa : 0 < Dvol ^ a := rpow_pos_of_pos hDvol _
  have hna : 0 < n i ^ (1 - a) := rpow_pos_of_pos hn0 _
  have hL := rpow_pos_of_pos (div_pos hhd hx) (-a)
  have hR := div_pos (div_pos hn0 hNd) (mul_pos hDa hna)
  have key : Real.log ((h i ^ (-d) / (n i / Dvol)) ^ (-a)) =
      Real.log (n i / N i ^ d / (Dvol ^ a * n i ^ (1 - a))) := by
    rw [Real.log_rpow (div_pos hhd hx), Real.log_div hhd.ne' hx.ne', Real.log_rpow hh,
    Real.log_div hn0.ne' hDvol.ne', Real.log_div (div_pos hn0 hNd).ne' (mul_pos hDa hna).ne',
    Real.log_div hn0.ne' hNd.ne', Real.log_rpow hN0, hNh, Real.log_rpow hh, Real.log_mul hDa.ne' hna.ne',
    Real.log_rpow hDvol, Real.log_rpow hn0]
    ring
  exact Real.log_injOn_pos hL hR key

/-- If `h^{-d}/(n/|D|) → 1` and `n → ∞`, then `log(1/h)/log n → 1/d` (`log(1/h) = (1/d) log n + O(1)`). -/
theorem log_inv_h_div_log_n {n h : ι → ℝ} {d Dvol : ℝ} (hd : 0 < d) (hDvol : 0 < Dvol)
    (hpos : ∀ᶠ i in l, 0 < h i) (hn : Tendsto n l atTop)
    (hr : Tendsto (fun i => h i ^ (-d) / (n i / Dvol)) l (𝓝 1)) :
    Tendsto (fun i => Real.log (1 / h i) / Real.log (n i)) l (𝓝 (1 / d)) := by
  have hlogn : Tendsto (fun i => Real.log (n i)) l atTop := Real.tendsto_log_atTop.comp hn
  have hlr : Tendsto (fun i => Real.log (h i ^ (-d) / (n i / Dvol))) l (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at this; exact this
  have hA : Tendsto (fun i => (Real.log (h i ^ (-d) / (n i / Dvol)) - Real.log Dvol) / Real.log (n i)) l
      (𝓝 0) := (hlr.sub_const _).div_atTop hlogn
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).add hA).const_mul (1 / d)
  rw [add_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos, hn.eventually_gt_atTop 1] with i hh hn1
  have hn0 : 0 < n i := by linarith
  have hl : 0 < Real.log (n i) := Real.log_pos hn1
  rw [Real.log_div (rpow_pos_of_pos hh _).ne' (div_pos hn0 hDvol).ne', Real.log_rpow hh,
    Real.log_div hn0.ne' hDvol.ne', Real.log_div one_ne_zero hh.ne', Real.log_one]
  field_simp
  ring

/-! ### (c): other jets -/

/-- `n^{1-2γ/d} N^{-(d-2γ)} = (n/N^d)^{1-2γ/d}`. -/
lemma rate_identity {n N d γ : ℝ} (hn : 0 < n) (hN : 0 < N) (hd : 0 < d) :
    n ^ (1 - 2 * γ / d) * N ^ (-(d - 2 * γ)) = (n / N ^ d) ^ (1 - 2 * γ / d) := by
  have he : d * (1 - 2 * γ / d) = d - 2 * γ := by field_simp
  rw [div_rpow hn.le (rpow_nonneg hN.le _), ← rpow_mul hN.le, he, rpow_neg hN.le, div_eq_mul_inv]
  rfl

/-- **`prop:quad`(c), upper bound** (every design): from `(I_n)_{jj} ≤ C₁ n^{1-2γ_j/d}` (`gd-cor:rates`(b)) and
`V_j ≤ C₂ N^{-(d-2γ_j)}` (from (a)), `(I_n)_{jj} V_j ≤ C₁C₂ (n/N^d)^{1-2γ_j/d}`. -/
theorem quad_c_upper {Ijj V n N : ℝ} {d γ C₁ C₂ : ℝ} (hn : 0 < n) (hN : 0 < N) (hd : 0 < d)
    (hV0 : 0 ≤ V) (hC₁ : 0 ≤ C₁) (hI : Ijj ≤ C₁ * n ^ (1 - 2 * γ / d)) (hV : V ≤ C₂ * N ^ (-(d - 2 * γ))) :
    Ijj * V ≤ C₁ * C₂ * (n / N ^ d) ^ (1 - 2 * γ / d) := by
  rw [← rate_identity hn hN hd]
  calc Ijj * V ≤ C₁ * n ^ (1 - 2 * γ / d) * V := mul_le_mul_of_nonneg_right hI hV0
    _ ≤ C₁ * n ^ (1 - 2 * γ / d) * (C₂ * N ^ (-(d - 2 * γ))) :=
        mul_le_mul_of_nonneg_left hV (mul_nonneg hC₁ (rpow_nonneg hn.le _))
    _ = _ := by ring

/-- **`prop:quad`(c), lower bound** (design (II)): from `I^eff_n(ϑ_j) ≥ c₁ n^{1-2γ_j/d}` (`eff_info_ge` with
`prop:quorders` and `I_{n,jj} ≥ c∫_{|ω|≤n^{1/d}} w_{γ_j}²`) and `V_j ≥ c₂ N^{-(d-2γ_j)}`. -/
theorem quad_c_lower {Ieff V n N : ℝ} {d γ c₁ c₂ : ℝ} (hn : 0 < n) (hN : 0 < N) (hd : 0 < d)
    (hc₂ : 0 ≤ c₂) (hI0 : 0 ≤ Ieff) (hI : c₁ * n ^ (1 - 2 * γ / d) ≤ Ieff) (hV : c₂ * N ^ (-(d - 2 * γ)) ≤ V) :
    c₁ * c₂ * (n / N ^ d) ^ (1 - 2 * γ / d) ≤ Ieff * V := by
  rw [← rate_identity hn hN hd]
  calc c₁ * c₂ * (n ^ (1 - 2 * γ / d) * N ^ (-(d - 2 * γ)))
      = (c₁ * n ^ (1 - 2 * γ / d)) * (c₂ * N ^ (-(d - 2 * γ))) := by ring
    _ ≤ Ieff * (c₂ * N ^ (-(d - 2 * γ))) :=
        mul_le_mul_of_nonneg_right hI (mul_nonneg hc₂ (rpow_nonneg hN.le _))
    _ ≤ Ieff * V := mul_le_mul_of_nonneg_left hV hI0

/-- Two-sided bounds from an equivalent: if `V ∼ K f` with `K > 0`, `f > 0`, then eventually
`(K/2) f ≤ V ≤ 2K f`. -/
theorem bounds_of_isEquivalent {V f : ι → ℝ} {K : ℝ} (hK : 0 < K) (hf : ∀ᶠ i in l, 0 < f i)
    (hV : V ~[l] fun i => K * f i) : ∀ᶠ i in l, K / 2 * f i ≤ V i ∧ V i ≤ 2 * K * f i := by
  have hne : ∀ᶠ i in l, K * f i ≠ 0 := hf.mono fun i hi => (mul_pos hK hi).ne'
  have ht := (isEquivalent_iff_tendsto_one hne).mp hV
  filter_upwards [hf, ht.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two)]
    with i hi hr
  obtain ⟨h1, h2⟩ := hr
  simp only [Pi.div_apply] at h1 h2
  have hKf : 0 < K * f i := mul_pos hK hi
  rw [lt_div_iff₀ hKf] at h1
  rw [div_lt_iff₀ hKf] at h2
  constructor <;> nlinarith

/-- **`prop:quad`(c), design (I).** If `log (I_n)_{jj}/log n → 1 - 2γ_j/d` (`gd-cor:intermediate`) and
`V_j ∼ K N^{-(d-2γ_j)}` with `N = n^{a/d}`, then `log((I_n)_{jj} V_j)/log n → (1-a)(1-2γ_j/d)`, i.e.
`(I_n)_{jj} V_j = n^{(1-a)(1-2γ_j/d)+o(1)}`. -/
theorem quad_c_iid {I V : ℕ → ℝ} {d γ a K : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hIpos : ∀ᶠ n : ℕ in atTop, 0 < I n)
    (hI : Tendsto (fun n : ℕ => Real.log (I n) / Real.log n) atTop (𝓝 (1 - 2 * γ / d)))
    (hV : V ~[atTop] fun n : ℕ => K * ((n : ℝ) ^ (a / d)) ^ (-(d - 2 * γ))) :
    Tendsto (fun n : ℕ => Real.log (I n * V n) / Real.log n) atTop
      (𝓝 ((1 - a) * (1 - 2 * γ / d))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) ^ (a / d)) ^ (-(d - 2 * γ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact rpow_pos_of_pos (rpow_pos_of_pos (by exact_mod_cast hn) _) _
  have hne : ∀ᶠ n : ℕ in atTop, K * ((n : ℝ) ^ (a / d)) ^ (-(d - 2 * γ)) ≠ 0 :=
    hf.mono fun n hn => (mul_pos hK hn).ne'
  have hrat := (isEquivalent_iff_tendsto_one hne).mp hV
  have hlr : Tendsto (fun n : ℕ => Real.log ((V / fun n : ℕ => K * ((n : ℝ) ^ (a / d)) ^ (-(d - 2 * γ))) n))
      atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rw [Real.log_one] at this; exact this
  have hA : Tendsto (fun n : ℕ => (Real.log ((V / fun n : ℕ => K * ((n : ℝ) ^ (a / d)) ^ (-(d - 2 * γ))) n)
      + Real.log K) / Real.log n) atTop (𝓝 0) := (hlr.add_const _).div_atTop hlog
  have hsum := hI.add (hA.sub_const (a * (1 - 2 * γ / d)))
  have hval : (1 - 2 * γ / d) + (0 - a * (1 - 2 * γ / d)) = (1 - a) * (1 - 2 * γ / d) := by ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [hIpos, hf, hrat.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with n hIn hfn hrn hn1
  simp only [Pi.div_apply] at hrn ⊢
  have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn1'
  have hKf : 0 < K * ((n : ℝ) ^ (a / d)) ^ (-(d - 2 * γ)) := mul_pos hK hfn
  have hVn : 0 < V n := by
    have := (div_pos_iff.mp hrn); rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · linarith
  rw [Real.log_mul hIn.ne' hVn.ne', Real.log_div hVn.ne' hKf.ne', Real.log_mul hK.ne' hfn.ne',
    ← rpow_mul hn0.le, Real.log_rpow hn0]
  field_simp
  ring

/-! ### `prop:quorders`: the new sentence, and the efficient information -/

open GaussianLean.Skeleton.LK in
/-- **`prop:quorders`, last sentence** ("with the smoothness known, the first part of Assumption `ass:quasi`
suffices for Assumption `ass:info`"). The inputs are only the lower bound `vᵀI_nv ≥ c∑_a v_a² J_a`,
`J_a = ∫_{|ω|≤n^{1/d}} m_a²` (which uses the first part of `ass:quasi` only), and the upper bound `I_{aa} ≤ C J_a`,
which holds for every design (`gd-lem:bessel`(c), `lem:gdhs`(d), the envelopes being powers): no separation of the
points and no moment condition. Conclusion: `λ_min(Γ_n) ≥ c/C` for `Γ_n = Δ_nI_nΔ_n`. -/
theorem quorders_info_known {q : ℕ} {I : Matrix (Fin q) (Fin q) ℝ} {J : Fin q → ℝ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hJ : ∀ a, 0 < J a)
    (hlow_firstPart : ∀ v, c * ∑ a, v a ^ 2 * J a ≤ quad I v)
    (hBessel_everyDesign : ∀ a, I a a ≤ C * J a) (hpos : ∀ a, 0 < I a a) (u : Fin q → ℝ) :
    c / C * (u ⬝ᵥ u) ≤
      quad (diagonal (fun a => 1 / Real.sqrt (I a a)) * I * diagonal (fun a => 1 / Real.sqrt (I a a))) u :=
  quorders_info hc hC hJ hlow_firstPart hBessel_everyDesign hpos u

open GaussianLean.Skeleton.LK in
/-- **Efficient information from the lower bound** (proof of `prop:quad`(c), design (II)): if
`vᵀIv ≥ c∑_a v_a² J_a` and `I_{aa} ≤ C J_a`, `J > 0`, then `I` is invertible and `I^eff(j) = 1/(I⁻¹)_{jj} ≥ (c/C) I_{jj}`. -/
theorem eff_info_ge {q : ℕ} {I : Matrix (Fin q) (Fin q) ℝ} {J : Fin q → ℝ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hJ : ∀ a, 0 < J a) (hlow : ∀ v, c * ∑ a, v a ^ 2 * J a ≤ quad I v)
    (hdiag : ∀ a, I a a ≤ C * J a) (j : Fin q) :
    IsUnit I.det ∧ c / C * I j j ≤ 1 / I⁻¹ j j := by
  have hsingle : ∀ a, c * J a ≤ I a a := by
    intro a
    have h2 := hlow (Pi.single a 1)
    have hs : ∑ b, (Pi.single a (1 : ℝ) : Fin q → ℝ) b ^ 2 * J b = J a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have h3 : quad I (Pi.single a 1) = I a a := by
      simp [quad, Matrix.mulVec_single, single_dotProduct]
    rwa [hs, h3] at h2
  have hIpos : ∀ a, 0 < I a a := fun a => lt_of_lt_of_le (mul_pos hc (hJ a)) (hsingle a)
  -- `vᵀIv ≥ (c/C) ∑ v_a² I_aa`
  have hlow' : ∀ v, c / C * ∑ a, v a ^ 2 * I a a ≤ quad I v := by
    intro v
    refine le_trans ?_ (hlow v)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := hdiag a
    have hv := sq_nonneg (v a)
    calc c / C * (v a ^ 2 * I a a) ≤ c / C * (v a ^ 2 * (C * J a)) := by gcongr
      _ = c * (v a ^ 2 * J a) := by field_simp
  have hzero : ∀ v, quad I v ≤ 0 → v = 0 := by
    intro v h0
    have h1 := (hlow v).trans h0
    funext a
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ v b ^ 2 * J b := fun b _ => mul_nonneg (sq_nonneg _) (hJ b).le
    have hsum : ∑ a, v a ^ 2 * J a ≤ 0 := by
      by_contra hcon; push Not at hcon; nlinarith
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hsum (Finset.sum_nonneg hnn)) a
      (Finset.mem_univ a)
    have : v a ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (hJ a).ne'
    simpa using this
  have hinj : Function.Injective I.mulVec := by
    intro v u hvu
    have hv' : I *ᵥ (v - u) = 0 := by rw [Matrix.mulVec_sub, hvu, sub_self]
    have := hzero (v - u) (le_of_eq (by simp [quad, hv']))
    exact sub_eq_zero.mp this
  have hunit : IsUnit I.det :=
    (Matrix.isUnit_iff_isUnit_det I).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨hunit, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = I⁻¹ *ᵥ Pi.single j 1 := ⟨_, rfl⟩
  have hIw : I *ᵥ w = Pi.single j 1 := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hx : quad I w = w j := by
    show w ⬝ᵥ (I *ᵥ w) = w j
    rw [hIw, dotProduct_single, mul_one]
  have hwj : w j = I⁻¹ j j := by
    subst hw; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hkey : c / C * (w j ^ 2 * I j j) ≤ w j := by
    have hs : w j ^ 2 * I j j ≤ ∑ a, w a ^ 2 * I a a :=
      Finset.single_le_sum (f := fun a => w a ^ 2 * I a a)
        (fun a _ => mul_nonneg (sq_nonneg _) (hIpos a).le) (Finset.mem_univ j)
    calc c / C * (w j ^ 2 * I j j) ≤ c / C * ∑ a, w a ^ 2 * I a a :=
          mul_le_mul_of_nonneg_left hs (div_pos hc hC).le
      _ ≤ quad I w := hlow' w
      _ = w j := hx
  have hwpos : 0 < w j := by
    have h0 : 0 ≤ w j := le_trans (by have := hIpos j; have := div_pos hc hC; positivity) hkey
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hw0 : w = 0 := hzero w (by rw [hx, ← h])
      have : I *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
      rw [hIw] at this
      have := congr_fun this j
      simp at this
  rw [← hwj, le_div_iff₀ hwpos]
  have hCc : 0 < c / C := div_pos hc hC
  nlinarith [hIpos j]

end MLEJets.Quad
