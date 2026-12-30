import MLEJets.Bridge.P1CorVerifyPeriodicChrist

/-!
# `cor:verify`(b), periodic designs: the sublattice Gram matrix `G'_h` of the lower half

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, "Lower bound" (l.467-478): the tapered vectors on each sublattice
have Gram matrix asymptotically proportional to `G'_h(k)`, `G'_h(ω) = Σ_qf(ω_q)w_qw_q^*`, `w_q = (e^{2πiq·x_r})_r`;
equivalently `G'_h = D^*G_hD` with the unitary `D(ω) = diag(e^{iω·hx_r})`. "The `w_q` do not depend on `ω`, so the
termwise bounds on `f(ω_q)/f(k_q)` give `(1-ε)G'_h(k) ≤ G'_h(ω) ≤ (1+ε)G'_h(k)` [...] and `G'_h(ω) ≤
C(1+|ω-k|)^{2β}G'_h(k)`; these replace conditions (i)-(ii) on `F` in the proof of `lem:taper`." Also
"`𝓑' = G_h'^{-1/2}M_h'G_h'^{-1/2}` is unitarily equivalent to `𝓑 = G_h^{-1/2}M_hG_h^{-1/2}`".

General (namespace `MLEJets.Periodic.PerPattern`):
* `Dph h ω = diag(e^{iω·hx_r})`, `Dph_mul_conj`, `conj_mul_Dph`: `D` is unitary.
* `Gp h f ω = D^*G_hD`; `uq k y = Σ_sy_se^{-2πiq·x_s}` (independent of `ω`); `zq_Dph`: `z_q(ω, Dy) = u_q(y)`.
* **`quad_Gp`**: `y^*G'_h(ω)y = Σ_qf(ω_q)|u_q(y)|²`.
* **`quad_Gp_le`**: `f(ω_q) ≤ c·f(k_q)` for all `q` gives `G'_h(ω) ≤ cG'_h(k)` (as Hermitian forms); both sides of
  `(1-ε)G'_h(k) ≤ G'_h(ω) ≤ (1+ε)G'_h(k)` and the polynomial comparison are instances.
* **`Gp_posDef`**: `G'_h ≻ 0` (offsets distinct modulo `Λ`).
* **`trace_Gp_eq`**: `tr(G'^{-1}M'G'^{-1}M'') = tr(G⁻¹MG⁻¹M'')` (the unitary equivalence of `𝓑'` and `𝓑`).
* **`ratio_le_of_logDeriv`**: `‖∇f‖ ≤ A(1+|η|)⁻¹f` gives `f(ξ)/f(ξ') ∈ [e^{-AR/(1+ρ-R)}, e^{AR/(1+ρ-R)}]` for
  `|ξ'| ≥ ρ ≥ R`, `|ξ-ξ'| ≤ R`; **`quad_Gp_slow`**: `e^{-…}G'_h(κ) ≤ G'_h(ω) ≤ e^{…}G'_h(κ)` for `κ` in the cell,
  `|κ| ≥ ρ`, `|ω-κ| ≤ R` (the `(1±ε)` comparison).
* `ex2`, `ex2_distinct`: the pattern `Λ = 2ℤ`, offsets `0, 1` (`p = 2`), offsets distinct modulo `Λ`.

Paper-specific (`P1ScoreFamily`):
* `f0R_le_poly`, **`quad_Gp_poly`**: `G'_h(ω) ≤ (C₀/c₀)(1+|ω-κ|)^sG'_h(κ)` (the polynomial comparison).
* **`ex2_facts`**: for the `p = 2` pattern, `G_h ≻ 0`, the integral identity, the upper Assumption-C bound and the
  outer-shell bound.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean
open scoped ComplexOrder

variable {d p : ℕ}

namespace PerPattern

variable (P : PerPattern d p)

/-- The unitary `D(ω) = diag(e^{iω·hx_r})`. -/
def Dph (h : ℝ) (ω : Fin d → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  diagonal fun r => Complex.exp (Complex.I * ((ω ⬝ᵥ (h • P.x r) : ℝ) : ℂ))

lemma exp_mul_conj (a : ℝ) : Complex.exp (Complex.I * (a : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (a : ℂ))) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]; simp

lemma Dph_mul_conj (h : ℝ) (ω : Fin d → ℝ) : P.Dph h ω * (P.Dph h ω)ᴴ = 1 := by
  rw [Dph, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext r
  exact exp_mul_conj _

lemma conj_mul_Dph (h : ℝ) (ω : Fin d → ℝ) : (P.Dph h ω)ᴴ * P.Dph h ω = 1 := by
  rw [Dph, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext r
  rw [mul_comm]; exact exp_mul_conj _

/-- **The sublattice Gram matrix** `G'_h(ω) = D(ω)^*G_h(ω)D(ω)`. -/
def Gp (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  (P.Dph h ω)ᴴ * P.G h f ω * P.Dph h ω

/-- `u_q(y) = Σ_sy_se^{-2πiq·x_s}`, `q = B^{-⊤}k`: independent of `ω` and `h`. -/
def uq (k : Fin d → ℤ) (y : Fin p → ℂ) : ℂ :=
  ∑ s, y s * Complex.exp (-(Complex.I * ((2 * π * (P.dual k ⬝ᵥ P.x s) : ℝ) : ℂ)))

/-- `z_q(ω, D(ω)y) = u_q(y)`. -/
lemma zq_Dph {h : ℝ} (hh : h ≠ 0) (ω : Fin d → ℝ) (k : Fin d → ℤ) (y : Fin p → ℂ) :
    P.zq h ω k (P.Dph h ω *ᵥ y) = P.uq k y := by
  simp only [zq, uq, Dph, mulVec_diagonal, wv, conj_exp_I]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm (Complex.exp _) (y s), mul_assoc, ← Complex.exp_add]
  congr 2
  have e : P.als h ω k ⬝ᵥ (h • P.x s) = ω ⬝ᵥ (h • P.x s) + 2 * π * (P.dual k ⬝ᵥ P.x s) := by
    simp only [als, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  rw [e]; push_cast; ring

/-- **`y^*G'_h(ω)y = Σ_qf(ω_q)|u_q(y)|²`**: the phases `u_q(y)` do not depend on `ω`. -/
theorem quad_Gp {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => f (P.als h ω k)) (y : Fin p → ℂ) :
    star y ⬝ᵥ (P.Gp h f ω *ᵥ y) = ((∑' k, f (P.als h ω k) * Complex.normSq (P.uq k y) : ℝ) : ℂ) := by
  rw [Gp, quad_conjTranspose, P.quad_G hs]
  simp only [P.zq_Dph hh]

/-- **Termwise comparison of the Gram matrices** (l.471-473): if `f(ω_q) ≤ c·f(k_q)` for every alias, then
`G'_h(ω) ≤ cG'_h(k)` as Hermitian forms. -/
theorem quad_Gp_le {h c : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω κ : Fin d → ℝ}
    (hω : Summable fun k => f (P.als h ω k)) (hκ : Summable fun k => f (P.als h κ k))
    (hle : ∀ k, f (P.als h ω k) ≤ c * f (P.als h κ k)) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re ≤ c * (star y ⬝ᵥ (P.Gp h f κ *ᵥ y)).re := by
  rw [P.quad_Gp hh hω, P.quad_Gp hh hκ, Complex.ofReal_re, Complex.ofReal_re, ← tsum_mul_left]
  have hs1 : Summable fun k => f (P.als h ω k) * Complex.normSq (P.uq k y) := by
    simpa only [P.zq_Dph hh] using P.summable_quad hω (P.Dph h ω *ᵥ y)
  have hs2 : Summable fun k => f (P.als h κ k) * Complex.normSq (P.uq k y) := by
    simpa only [P.zq_Dph hh] using P.summable_quad hκ (P.Dph h κ *ᵥ y)
  refine Summable.tsum_le_tsum (fun k => ?_) hs1 (hs2.mul_left c)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle k) (Complex.normSq_nonneg _)

/-- **`G'_h ≻ 0`** for `f > 0` on the aliases and offsets distinct modulo `Λ`. -/
theorem Gp_posDef (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => f (P.als h ω k)) (hpos : ∀ k, 0 < f (P.als h ω k)) : (P.Gp h f ω).PosDef := by
  have hG := P.G_posDef hD hh hs hpos
  have hinj : Function.Injective (P.Dph h ω *ᵥ ·) := by
    intro a b hab
    have := congrArg ((P.Dph h ω)ᴴ *ᵥ ·) hab
    simpa only [mulVec_mulVec, P.conj_mul_Dph, one_mulVec] using this
  have := hG.conjTranspose_mul_mul_same hinj
  simpa only [Gp] using this

/-- `(D^*GD)⁻¹ = D^*G⁻¹D` for invertible `G` and unitary `D`. -/
lemma inv_Gp {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hG : IsUnit (P.G h f ω).det) :
    (P.Gp h f ω)⁻¹ = (P.Dph h ω)ᴴ * (P.G h f ω)⁻¹ * P.Dph h ω := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Gp]
  calc (P.Dph h ω)ᴴ * (P.G h f ω)⁻¹ * P.Dph h ω * ((P.Dph h ω)ᴴ * P.G h f ω * P.Dph h ω)
      = (P.Dph h ω)ᴴ * (P.G h f ω)⁻¹ * (P.Dph h ω * (P.Dph h ω)ᴴ) * P.G h f ω * P.Dph h ω := by
        simp only [Matrix.mul_assoc]
    _ = (P.Dph h ω)ᴴ * ((P.G h f ω)⁻¹ * P.G h f ω) * P.Dph h ω := by
        rw [P.Dph_mul_conj, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hG, Matrix.mul_one, P.conj_mul_Dph]

/-- **The unitary equivalence of `𝓑'` and `𝓑`** (l.476): `tr(G'^{-1}M'G'^{-1}M'') = tr(G⁻¹MG⁻¹M'')` with
`M' = D^*G_h[g]D`, `M'' = D^*G_h[g']D`. -/
theorem trace_Gp_eq {h : ℝ} {f g g' : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hG : IsUnit (P.G h f ω).det) :
    ((P.Gp h f ω)⁻¹ * P.Gp h g ω * (P.Gp h f ω)⁻¹ * P.Gp h g' ω).trace =
      ((P.G h f ω)⁻¹ * P.G h g ω * (P.G h f ω)⁻¹ * P.G h g' ω).trace := by
  rw [P.inv_Gp hG]
  simp only [Gp]
  set D := P.Dph h ω
  have hDD : D * Dᴴ = 1 := P.Dph_mul_conj h ω
  set Gi := (P.G h f ω)⁻¹
  set A := P.G h g ω
  set B := P.G h g' ω
  calc (Dᴴ * Gi * D * (Dᴴ * A * D) * (Dᴴ * Gi * D) * (Dᴴ * B * D)).trace
      = (Dᴴ * (Gi * (D * Dᴴ) * A * (D * Dᴴ) * Gi * (D * Dᴴ) * B * D)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Gi * (D * Dᴴ) * A * (D * Dᴴ) * Gi * (D * Dᴴ) * B * D * Dᴴ).trace := by
        rw [trace_mul_comm]
    _ = (Gi * A * Gi * B).trace := by
        rw [hDD]; simp only [Matrix.mul_one, Matrix.mul_assoc, hDD]

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Polynomial comparison of `f₀`** (Peetre): `f₀(ξ) ≤ (C₀/c₀)(1+|ξ-ξ'|)^s f₀(ξ')`. -/
lemma f0R_le_poly (ξ ξ' : Fin d → ℝ) :
    P.f0R ξ ≤ P.C0 / P.c0 * (1 + ‖(WithLp.toLp 2 (ξ - ξ') : E)‖) ^ P.s * P.f0R ξ' := by
  have hs : 0 ≤ P.s := le_trans (Nat.cast_nonneg d) P.s_gt.le
  set a := ‖(WithLp.toLp 2 ξ : E)‖
  set b := ‖(WithLp.toLp 2 ξ' : E)‖
  set c := ‖(WithLp.toLp 2 (ξ - ξ') : E)‖
  have hpeetre : 1 + b ≤ (1 + a) * (1 + c) := by
    have : b ≤ a + c := by
      have e : (WithLp.toLp 2 ξ' : E) = WithLp.toLp 2 ξ - WithLp.toLp 2 (ξ - ξ') := by
        rw [← WithLp.toLp_sub]; congr 1; abel
      rw [show b = ‖(WithLp.toLp 2 ξ' : E)‖ from rfl, e]
      exact norm_sub_le _ _
    nlinarith [norm_nonneg (WithLp.toLp 2 ξ : E), norm_nonneg (WithLp.toLp 2 (ξ - ξ') : E)]
  have hhi : P.f0R ξ ≤ P.C0 * (1 + a) ^ (-P.s) := P.hi _
  have hlo : P.c0 * (1 + b) ^ (-P.s) ≤ P.f0R ξ' := P.lo _
  have ha : 0 < 1 + a := by positivity
  have hb : 0 < 1 + b := by positivity
  have hc : 0 < 1 + c := by positivity
  have hC0 : 0 ≤ P.C0 := P.C0_nonneg
  -- (1+a)^{-s} ≤ (1+c)^s (1+b)^{-s}
  have key : (1 + a) ^ (-P.s) ≤ (1 + c) ^ P.s * (1 + b) ^ (-P.s) := by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hb _),
      inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos ha _), ← Real.mul_rpow hc.le ha.le]
    exact Real.rpow_le_rpow hb.le (by nlinarith) hs
  calc P.f0R ξ ≤ P.C0 * (1 + a) ^ (-P.s) := hhi
    _ ≤ P.C0 * ((1 + c) ^ P.s * (1 + b) ^ (-P.s)) := mul_le_mul_of_nonneg_left key hC0
    _ = P.C0 / P.c0 * (1 + c) ^ P.s * (P.c0 * (1 + b) ^ (-P.s)) := by field_simp [P.c0_pos.ne']
    _ ≤ P.C0 / P.c0 * (1 + c) ^ P.s * P.f0R ξ' :=
        mul_le_mul_of_nonneg_left hlo (by have := P.c0_pos; positivity)

/-- **`G'_h(ω) ≤ C(1+|ω-κ|)^sG'_h(κ)`** (l.472, the polynomial comparison replacing condition (ii) on `F` in
`lem:taper`), for the family, any pattern and `h > 0`. -/
theorem quad_Gp_poly (Pat : PerPattern d p) {h : ℝ} (hh : 0 < h) (ω κ : Fin d → ℝ) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ y)).re ≤ P.C0 / P.c0 * (1 + ‖(WithLp.toLp 2 (ω - κ) : E)‖) ^ P.s *
      (star y ⬝ᵥ (Pat.Gp h P.f0R κ *ᵥ y)).re := by
  refine Pat.quad_Gp_le hh.ne' (Pat.summable_als hh P.s_gt P.f0R_le ω) (Pat.summable_als hh P.s_gt P.f0R_le κ)
    (fun k => ?_) y
  have e : Pat.als h ω k - Pat.als h κ k = ω - κ := by simp [PerPattern.als]
  have := P.f0R_le_poly (Pat.als h ω k) (Pat.als h κ k)
  rwa [e] at this

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Periodic

open Real Set Matrix

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Slow variation from the logarithmic-derivative bound**: if `‖∇f(η)‖ ≤ A(1+|η|)⁻¹f(η)`, `f > 0`, then for
`|ξ'| ≥ ρ ≥ R ≥ 0` and `|ξ-ξ'| ≤ R`, `f(ξ) ≤ e^{AR/(1+ρ-R)}f(ξ')` and `f(ξ') ≤ e^{AR/(1+ρ-R)}f(ξ)` (Euclidean norms). -/
theorem ratio_le_of_logDeriv {f : (Fin d → ℝ) → ℝ} (hpos : ∀ η, 0 < f η) {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hd : ∀ η, HasFDerivAt f (f' η) η) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η) {R ρ : ℝ} (hR : 0 ≤ R) (hRρ : R ≤ ρ)
    {ξ ξ' : Fin d → ℝ} (hξ' : ρ ≤ ‖(WithLp.toLp 2 ξ' : E)‖) (hξ : ‖(WithLp.toLp 2 (ξ - ξ') : E)‖ ≤ R) :
    f ξ ≤ Real.exp (A * R / (1 + ρ - R)) * f ξ' ∧ f ξ' ≤ Real.exp (A * R / (1 + ρ - R)) * f ξ := by
  set s : Set (Fin d → ℝ) := {η | ‖(WithLp.toLp 2 (η - ξ') : E)‖ ≤ R}
  have hlin : IsLinearMap ℝ fun η : Fin d → ℝ => (WithLp.toLp 2 η : E) :=
    ⟨fun x y => WithLp.toLp_add 2 x y, fun c x => WithLp.toLp_smul 2 c x⟩
  have hs : Convex ℝ s := by
    have : s = (fun η : Fin d → ℝ => (WithLp.toLp 2 η : E)) ⁻¹' Metric.closedBall (WithLp.toLp 2 ξ') R := by
      ext η; simp [s, dist_eq_norm, WithLp.toLp_sub]
    rw [this]; exact (convex_closedBall _ _).is_linear_preimage hlin
  have hξs : ξ ∈ s := hξ
  have hξ's : ξ' ∈ s := by simp [s, hR]
  have hden : 0 < 1 + ρ - R := by linarith
  have hder : ∀ η ∈ s, HasFDerivWithinAt (fun v => Real.log (f v)) ((f η)⁻¹ • f' η) s η :=
    fun η _ => ((hd η).log (hpos η).ne').hasFDerivWithinAt
  have hbd : ∀ η ∈ s, ‖(f η)⁻¹ • f' η‖ ≤ A / (1 + ρ - R) := by
    intro η hη
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos η).le)]
    have h1 : ρ - R ≤ ‖(WithLp.toLp 2 η : E)‖ := by
      have e : (WithLp.toLp 2 η : E) = WithLp.toLp 2 ξ' + WithLp.toLp 2 (η - ξ') := by
        rw [← WithLp.toLp_add]; congr 1; abel
      have := norm_sub_norm_le (WithLp.toLp 2 ξ' : E) (-(WithLp.toLp 2 (η - ξ') : E))
      rw [sub_neg_eq_add, ← e, norm_neg] at this
      have : ‖(WithLp.toLp 2 (η - ξ') : E)‖ ≤ R := hη
      linarith
    have h2 : (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ ≤ (1 + ρ - R)⁻¹ :=
      inv_anti₀ hden (by linarith)
    calc (f η)⁻¹ * ‖f' η‖ ≤ (f η)⁻¹ * (A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η) :=
          mul_le_mul_of_nonneg_left (hb η) (inv_nonneg.2 (hpos η).le)
      _ = A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ := by field_simp [(hpos η).ne']
      _ ≤ A * (1 + ρ - R)⁻¹ := mul_le_mul_of_nonneg_left h2 hA
      _ = _ := by rw [div_eq_mul_inv]
  have hmvt := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hξ's hξs
  have hsup0 : ‖ξ - ξ'‖ ≤ ‖(WithLp.toLp 2 (ξ - ξ') : E)‖ := by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 (ξ - ξ') : E)
  have hsup := hsup0.trans hξ
  have hlog : |Real.log (f ξ) - Real.log (f ξ')| ≤ A * R / (1 + ρ - R) := by
    rw [← Real.norm_eq_abs]
    refine hmvt.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hsup (div_nonneg hA hden.le)
  rw [abs_le] at hlog
  constructor
  · calc f ξ = Real.exp (Real.log (f ξ)) := (Real.exp_log (hpos ξ)).symm
      _ ≤ Real.exp (A * R / (1 + ρ - R) + Real.log (f ξ')) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log (hpos ξ')]
  · calc f ξ' = Real.exp (Real.log (f ξ')) := (Real.exp_log (hpos ξ')).symm
      _ ≤ Real.exp (A * R / (1 + ρ - R) + Real.log (f ξ)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log (hpos ξ)]

namespace PerPattern

variable (P : PerPattern d p)

/-- **`(1+ε)⁻¹G'_h(κ) ≤ G'_h(ω) ≤ (1+ε)G'_h(κ)`** (l.471): for `κ` in the Voronoi cell with `|κ| ≥ ρ ≥ R` and
`|ω-κ| ≤ R`, with `1+ε = e^{AR/(1+ρ-R)} → 1` as `ρ → ∞` for fixed `R`, under the logarithmic-derivative bound. -/
theorem quad_Gp_slow {h : ℝ} (hh : 0 < h) {f : (Fin d → ℝ) → ℝ} (hpos : ∀ η, 0 < f η)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} (hd : ∀ η, HasFDerivAt f (f' η) η) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η) {R ρ : ℝ} (hR : 0 ≤ R) (hRρ : R ≤ ρ)
    {ω κ : Fin d → ℝ} (hκ : κ ∈ P.cell h) (hκρ : ρ ≤ ‖(WithLp.toLp 2 κ : E)‖)
    (hωκ : ‖(WithLp.toLp 2 (ω - κ) : E)‖ ≤ R)
    (hω : Summable fun k => f (P.als h ω k)) (hκs : Summable fun k => f (P.als h κ k)) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re ≤ Real.exp (A * R / (1 + ρ - R)) * (star y ⬝ᵥ (P.Gp h f κ *ᵥ y)).re ∧
    (star y ⬝ᵥ (P.Gp h f κ *ᵥ y)).re ≤ Real.exp (A * R / (1 + ρ - R)) * (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re := by
  have hk : ∀ k, f (P.als h ω k) ≤ Real.exp (A * R / (1 + ρ - R)) * f (P.als h κ k) ∧
      f (P.als h κ k) ≤ Real.exp (A * R / (1 + ρ - R)) * f (P.als h ω k) := by
    intro k
    have e : P.als h ω k - P.als h κ k = ω - κ := by simp [als]
    refine ratio_le_of_logDeriv hpos hd hA hb hR hRρ (hκρ.trans (P.norm_le_als hκ k)) ?_
    rw [e]; exact hωκ
  exact ⟨P.quad_Gp_le hh.ne' hω hκs (fun k => (hk k).1) y, P.quad_Gp_le hh.ne' hκs hω (fun k => (hk k).2) y⟩

end PerPattern

end MLEJets.Periodic

/-! ### A pattern with `p = 2` -/

namespace MLEJets.Periodic

open Real Matrix

/-- The pattern `Λ = 2ℤ`, offsets `x_1 = 0`, `x_2 = 1` in `d = 1` (the design `hℤ` read as two interleaved
sublattices `2hℤ` and `h(1 + 2ℤ)`). -/
def ex2 : PerPattern 1 2 := ⟨!![2], by simp, ![![0], ![1]]⟩

lemma ex2_distinct : ex2.Distinct := by
  intro r s hrs k H
  have := congrFun H 0
  simp only [ex2, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_one, GaussianLean.intVec] at this
  fin_cases r <;> fin_cases s
  · exact hrs rfl
  · simp at this
    have h2 : ((-1 : ℤ) : ℝ) = ((2 * k 0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective (α := ℝ) h2
    omega
  · simp at this
    have h2 : ((1 : ℤ) : ℝ) = ((2 * k 0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective (α := ℝ) h2
    omega
  · exact hrs rfl

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix MLEJets.Periodic
open scoped ComplexOrder

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N 1)

/-- **The `p = 2` pattern satisfies the hypotheses used above**: for any family in `d = 1` and `h > 0`,
`G_h(ω) ≻ 0`, `vᵀĨ^per_hv = |D|/(2(2π))∫_{C_{h,Λ}}tr{(G_h⁻¹M_h)²}`, `Ĩ^per_{h,aa} ≤ C∫_{C_{h,Λ}}m_a²`, and the outer
shell bound holds. -/
theorem ex2_facts {vD h : ℝ} (hh : 0 < h) (hvD : 0 ≤ vD) :
    (∀ ω, (ex2.G h P.f0R ω).PosDef) ∧
    (∀ v : Fin q → ℝ, ∑ a, ∑ b, v a * v b * ex2.Iper vD h P.f0R P.g0R a b =
      vD / (2 * (2 * π) ^ 1) * ∫ ω in ex2.cell h, ex2.trI h P.f0R (P.gv v) (P.gv v) ω) ∧
    (∀ a, ex2.Iper vD h P.f0R P.g0R a a ≤ vD * 2 * P.Cℓ ^ 2 / (2 * (2 * π) ^ 1) *
      ∫ v in ex2.cell h, wN (P.γ a) ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 1))‖ ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ h δ : ℝ, 0 < h → 0 ≤ δ → δ ≤ 1 / 2 → ∀ v : Fin q → ℝ,
      ∫ ω in ex2.shell h δ, ex2.trI h P.f0R (P.gv v) (P.gv v) ω ≤
        C * δ * ∑ a, v a ^ 2 * ∫ ω in ex2.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin 1))‖ ^ 2) :=
  ⟨fun ω => ex2.G_posDef ex2_distinct hh.ne' (ex2.summable_als hh P.s_gt P.f0R_le ω) fun _ => P.f0R_pos _,
    P.quad_Iper_cell ex2 ex2_distinct hh, fun a => by
      have := P.Iper_diag_le_cell ex2 ex2_distinct hh hvD a
      simpa using this,
    P.excluded_shell ex2 ex2_distinct⟩

end MLEJets.Bridge.P1ScoreFamily

