import MLEJets.Bridge.GridCentGlobalMLEU
import MLEJets.Bridge.P3MaternNuisD3
/-!
# `thm:grid`, unknown smoothness, global ML on the box: the Matérn wrapper (`1 ≤ d ≤ 3`, range fixed)

`grid_paper_globalmle_unknown_box` for the Matérn `(τ, β)` jet `nL e` (range `a = e₀ > 0` fixed), on
`Θ' = U_b = (τ₀-T, τ₀+T) × (β₀-ε, β₀+ε)` (`0 < ε ≤ 1`, `d < 2(β₀-ε)`):

* `AssE.mono`, `AssF.mono` (general): Assumptions E, F restrict to subsets.
* **`ncentAssKi`**: `ass:K`(i) (`centAssKi`) holds for `nL e` on `U_b`.
* **`grid_paper_globalmle_unknown_box_matern`**: the global ML conclusion, with Assumptions E, F, `ass:K`(i), G
  (`nhG_seq`, `nhG2`, `Γ = gram2 d β₀`) discharged. Kept: `ass:K`(ii) (`centBandK`) and (iii) (`centKiii`) on `Θ`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open MLEJets.Partials19b

namespace MLEJets.Partials19b

variable {p d : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U V : Set (Jet p)}

theorem AssE.mono (hE : AssE L x₀ U) (hV : V ⊆ U) : AssE L x₀ V :=
  ⟨hE.decay, fun x hx => hE.even x (hV hx), fun x hx => hE.cont x (hV hx), hE.bounds⟩

theorem AssF.mono {γ : Fin p → ℝ} (hF : AssF L x₀ U γ) (hV : V ⊆ U) : AssF L x₀ V γ := by
  obtain ⟨C1, h1⟩ := hF.first
  obtain ⟨C2, h2⟩ := hF.second
  exact ⟨hF.order, fun ω => (hF.smooth ω).mono hV, ⟨C1, fun x hx => h1 x (hV hx)⟩,
    ⟨C2, fun x hx => h2 x (hV hx)⟩, hF.regular, hF.grad⟩

end MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- The bounded box `U_b = (τ₀-T, τ₀+T) × (β₀-ε, β₀+ε)`. -/
def nUb (τ₀ β₀ T ε : ℝ) : Set (Jet 0) :=
  Set.Ioo (τ₀ - T) (τ₀ + T) ×ˢ (Set.univ ×ˢ Set.Ioo (β₀ - ε) (β₀ + ε))

lemma nUb_isOpen (τ₀ β₀ T ε : ℝ) : IsOpen (nUb τ₀ β₀ T ε) := isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)

lemma nUb_convex (τ₀ β₀ T ε : ℝ) : Convex ℝ (nUb τ₀ β₀ T ε) :=
  (convex_Ioo _ _).prod (convex_univ.prod (convex_Ioo _ _))

lemma nX0_mem_nUb {τ₀ β₀ T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) : nX0 τ₀ β₀ ∈ nUb τ₀ β₀ T ε := by
  refine ⟨⟨?_, ?_⟩, trivial, ?_, ?_⟩ <;> simp [nX0] <;> linarith

lemma nUb_sub {τ₀ β₀ T ε : ℝ} (hε1 : ε ≤ 1) : nUb τ₀ β₀ T ε ⊆ nU β₀ := fun x hx =>
  ⟨trivial, trivial, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩

/-- **`ass:K`(i) for the Matérn `(τ, β)` jet on `U_b`.** -/
theorem ncentAssKi {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ T ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεβ : (d : ℝ) < 2 * (β₀ - ε)) :
    centAssKi (nL (d := d) e) (nUb τ₀ β₀ T ε) γ0 := by
  set a := e.ofLp 0 with hadef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set K₀ := 2 * (1 + 1 / a) with hK₀def
  have hK₀ : 1 ≤ K₀ := by have : 0 < 1 / a := by positivity
                          simp only [K₀]; linarith
  refine ⟨⟨β₀ - ε, by linarith, fun x hx => hx.2.2.1.le⟩, ?_, ?_, ?_⟩
  · refine ⟨Real.exp (τ₀ - T) * (a + 1) ^ (-(β₀ + ε)), Real.exp (τ₀ + T) * K₀ ^ (β₀ + ε), by positivity,
      fun x hx ω => ?_⟩
    obtain ⟨⟨hτ1, hτ2⟩, -, hβ1, hβ2⟩ := hx
    set β := x.2.2
    have hβ0 : 0 < β := by linarith
    have hs := eNorm_nonneg ω
    have hr : nsq ω = Partials19b.eNorm ω ^ 2 := (eNorm_sq ω).symm
    have hv : 0 < a + nsq ω := by linarith [nsq_nonneg ω]
    have hp : 0 < (1 + Partials19b.eNorm ω) ^ 2 := by positivity
    have hexp : Real.exp (nL (d := d) e x ω) = Real.exp x.1 * (a + nsq ω) ^ (-β) := by
      rw [Real.rpow_def_of_pos hv, ← Real.exp_add]; congr 1; simp only [nL, β, hadef]; ring
    have hpow : (1 + Partials19b.eNorm ω) ^ (-2 * β) = ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
    rw [hexp, hpow]
    have up : a + nsq ω ≤ (a + 1) * (1 + Partials19b.eNorm ω) ^ 2 := by rw [hr]; nlinarith
    have lo : (1 + Partials19b.eNorm ω) ^ 2 ≤ K₀ * (a + nsq ω) := by rw [hr]; exact one_add_sq_le ha hs
    have he1 : Real.exp (τ₀ - T) ≤ Real.exp x.1 := Real.exp_le_exp.2 hτ1.le
    have he2 : Real.exp x.1 ≤ Real.exp (τ₀ + T) := Real.exp_le_exp.2 hτ2.le
    constructor
    · have h1 : (a + 1) ^ (-(β₀ + ε)) ≤ (a + 1) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (a + 1) ^ (-β) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) ≤ (a + nsq ω) ^ (-β) := by
        rw [← Real.mul_rpow (by linarith) hp.le]
        exact Real.rpow_le_rpow_of_nonpos hv up (by linarith)
      have hq : 0 ≤ ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by positivity
      calc Real.exp (τ₀ - T) * (a + 1) ^ (-(β₀ + ε)) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)
          ≤ Real.exp x.1 * ((a + 1) ^ (-β) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)) := by
            rw [mul_assoc]
            exact mul_le_mul he1 (mul_le_mul_of_nonneg_right h1 hq) (by positivity) (by positivity)
        _ ≤ Real.exp x.1 * (a + nsq ω) ^ (-β) := mul_le_mul_of_nonneg_left h2 (by positivity)
    · have h1 : K₀ ^ β ≤ K₀ ^ (β₀ + ε) := Real.rpow_le_rpow_of_exponent_le hK₀ (by linarith)
      have h2 : (a + nsq ω) ^ (-β) ≤ K₀ ^ β * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
        have hK0 : 0 < K₀ := by linarith
        have : (a + nsq ω) ^ (-β) ≤ ((1 + Partials19b.eNorm ω) ^ 2 / K₀) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hK0]; linarith) (by linarith)
        refine this.trans (le_of_eq ?_)
        rw [Real.div_rpow hp.le hK0.le, Real.rpow_neg hK0.le, div_eq_mul_inv, inv_inv, mul_comm]
      have hq : 0 ≤ ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by positivity
      calc Real.exp x.1 * (a + nsq ω) ^ (-β) ≤ Real.exp x.1 * (K₀ ^ β * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ Real.exp (τ₀ + T) * K₀ ^ (β₀ + ε) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
            rw [mul_assoc]
            exact mul_le_mul he2 (mul_le_mul_of_nonneg_right h1 hq) (by positivity) (by positivity)
  · intro x _
    have hpos : ∀ ω : Fin d → ℝ, a + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    have hlog : ContDiff ℝ 1 fun ω : Fin d → ℝ => Real.log (a + nsq ω) :=
      (contDiff_const.add contDiff_nsq).log hpos
    have e1 : pd (nL e) x eTau = fun _ : Fin d → ℝ => (1 : ℝ) := funext fun ω => by rw [pd_nL]; simp [eTau]
    have e2 : pd (nL e) x eBe = fun ω : Fin d → ℝ => -Real.log (a + nsq ω) := funext fun ω => by
      rw [pd_nL]; simp [eBe, a]
    refine ⟨contDiff_const.sub (contDiff_const.mul hlog), ?_, fun j => j.elim0, ?_⟩
    · rw [e1]; exact contDiff_const
    · rw [e2]; exact hlog.neg
  · obtain ⟨C₁, hC₁⟩ := (nassF (d := d) ha τ₀ β₀).grad
    refine ⟨2 * (|β₀| + 1) * K₀ + |C₁|, fun x hx ω => ⟨?_, fun j => j.elim0, ?_⟩⟩
    · have hn := nsq_nonneg ω
      have hp : 0 < a + nsq ω := by linarith
      have hw1 := Partials19b.wEnv_nonneg 1 ω
      have hs := eNorm_nonneg ω
      have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one ha ω
      have hb : |x.2.2| ≤ |β₀| + 1 := nU_b (nUb_sub hε1 hx)
      have hD : HasDerivAt (fun r => x.1 - x.2.2 * Real.log (a + r)) (-(x.2.2 * (1 / (a + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul x.2.2 |>.const_sub x.1
        simpa using this
      have hfun : nL (d := d) e x = fun ω => (fun r => x.1 - x.2.2 * Real.log (a + r)) (nsq ω) := rfl
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h0 : 0 ≤ Partials19b.eNorm ω * (a + nsq ω)⁻¹ := by positivity
      have h1 : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω ≤ 2 * (|β₀| + 1) * (K₀ * Partials19b.wEnv 1 ω) := by
        have : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω =
          2 * |x.2.2| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
        rw [this]
        exact mul_le_mul (by linarith) e1 h0 (by positivity)
      have : 0 ≤ |C₁| * Partials19b.wEnv 1 ω := mul_nonneg (abs_nonneg _) hw1
      nlinarith
    · have hfun : (fun ω : Fin d → ℝ => pd (nL e) x eBe ω + Real.log (1 + nsq ω)) =
          fun ω => pd (nL e) (nX0 τ₀ β₀) eBe ω + Real.log (1 + nsq ω) := by
        funext ω; rw [pd_nL, pd_nL]
      rw [hfun]
      have h := (hC₁ ω).2.2
      have hw1 := Partials19b.wEnv_nonneg 1 ω
      have : C₁ * Partials19b.wEnv 1 ω ≤ |C₁| * Partials19b.wEnv 1 ω :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hw1
      have : 0 ≤ 2 * (|β₀| + 1) * K₀ * Partials19b.wEnv 1 ω := mul_nonneg (by positivity) hw1
      nlinarith

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, global ML on the box, Matérn `(τ, β)` jet** (range `a = e₀ > 0` fixed at its
true value): `grid_paper_globalmle_unknown_box` with `Θ' = U_b`, Assumptions E (`nassE`), F (`nassF`), `ass:K`(i)
(`ncentAssKi`), G (`nhG_seq`, `nhG2`, `Γ = gram2 d β₀`, `gram2_posDef`) all discharged. Every maximiser of the
likelihood over the compact convex neighbourhood `Θ ⊆ U_b` of `ϑ₀` is efficient. Kept: `ass:K`(ii) (`hband`) and
(iii) (`hKiii`) on `Θ`. -/
theorem grid_paper_globalmle_unknown_box_matern (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0)
    {τ₀ β₀ T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεβ : (d : ℝ) < 2 * (β₀ - ε))
    {r : ℕ} (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nUb τ₀ β₀ T ε)
    (hband : centBandK (nL (d := d) e) (nX0 τ₀ β₀) Θ h)
    (hKiii : centKiii (nL (d := d) e) (nX0 τ₀ β₀) Θ h (centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h))
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box (L := nL (d := d) e) (x₀ := nX0 τ₀ β₀) (U := nUb τ₀ β₀ T ε)
      ((nassE ha (by linarith : (d : ℝ) < 2 * β₀)).mono (nUb_sub hε1)) ((nassF ha τ₀ β₀).mono (nUb_sub hε1))
      (nUb_isOpen τ₀ β₀ T ε) (nUb_convex τ₀ β₀ T ε) (nX0_mem_nUb hT hε) (nL_logScale e)
      (ncentAssKi ha hε hε1 hεβ) hd N hN η0 h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith))
      hΘc hΘv hΘn hΘU hband hKiii nobs) :=
  grid_paper_globalmle_unknown_box (L := nL (d := d) e) (x₀ := nX0 τ₀ β₀) (U := nUb τ₀ β₀ T ε)
      ((nassE ha (by linarith : (d : ℝ) < 2 * β₀)).mono (nUb_sub hε1)) ((nassF ha τ₀ β₀).mono (nUb_sub hε1))
      (nUb_isOpen τ₀ β₀ T ε) (nUb_convex τ₀ β₀ T ε) (nX0_mem_nUb hT hε) (nL_logScale e)
      (ncentAssKi ha hε hε1 hεβ) hd N hN η0 h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd ha (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith))
      hΘc hΘv hΘn hΘU hband hKiii nobs

end MLEJets.Bridge.MaternNuisD3
