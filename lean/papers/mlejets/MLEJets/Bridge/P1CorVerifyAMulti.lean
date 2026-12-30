import MLEJets.Bridge.P1CorVerifyADirUpper
import MLEJets.GdlanAssembly

/-!
# `cor:verify`(a): `τ` together with several boundary coordinates (wired)

Paper: main text, Corollary `cor:verify`(a) (`supp/part1.tex` l.243-262), proof via `thm:gdlan`(a)
(`supp/part1.tex` l.376-385). The design lies in `D`: `supp/notation.tex` l.24 ("We write `T_n ⊂ D` for the design")
and `sections/setting.tex` l.4 ("observed at `n` distinct points of a fixed bounded domain `D`").

General:
* `gdlanGamma_posDef`: `Γ = diag(1, Γ_𝒜)` is positive definite when `𝒜` is.
* `gdlanDeltaPos`: the paper's norming `Δₙ` made positive for small `n`; it equals `gdlanDelta` eventually.

Paper-specific (`P1ScoreFamily (q+1)`, coordinate `0` = `τ`, coordinates `j.succ` = boundary coordinates):
* **`cor_verify_a_multi`**: `I_{n,ττ} = n/2`, `ΔₙIₙΔₙ → Γ` entrywise (`Γ = diag(1, normalised Gram matrix of
  (σ_j))`, `Δₙ = diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`, `κ_j = |D̄|𝒜_jj/{2d(2π)^d}`), and `ass:info` (`InfoAss`).
  Inputs: `gdlan_a_assembly` with `hid` from `Iθ_self_of_unit`, `Iθ_cross_of_unit`; `hm` from `sc_gramDens_bound`;
  `hup`, `hlo` from `Iθ_sub_dir_unif` (`ι = Fin.succ`, `c_D = 2κ_D`); then `infoAss_gdlanDelta` (`cor_verify_info`,
  designs of `n + k` points).
* **`Iθ_sub_quad_two_sided`**: `c|v|² log n ≤ vᵀ(Iₙ)_{ιι}v ≤ C|v|² log n` uniformly in `v` (`𝒜 ≻ 0`), the
  per-direction input of `lem:gdkl`.
* **`P1ScoreLocal'.cor_verify_a_multi_main1b`**: the nuisance version on `Θ'×H'` (`genmle_paper_F5`): `ass:info`
  derived and the maximum-likelihood clause of `thm:main1`(b), `ass:ident` (`lem:gdkl`) kept as the named input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets

open Filter Topology Matrix Real

variable {q : ℕ}

/-- `Γ = diag(1, Γ_𝒜)` is positive definite when `𝒜` is. -/
lemma gdlanGamma_posDef (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.PosDef) (hAs : A.IsSymm) :
    (gdlanGamma A).PosDef := by
  have hAd : ∀ j, 0 < A j j := fun j => hA.diag_pos
  have hA' := (posDef_iff_dotProduct_mulVec.1 hA).2
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu => ?_⟩
  · have h := gdlanGamma_isSymm A hAs
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.eq
  rw [star_trivial, gamma_quad]
  set w : Fin q → ℝ := fun j => u (some j) / √(A j j) with hwdef
  have hw : ∑ j, ∑ k, u (some j) * (A j k / √(A j j * A k k)) * u (some k) = w ⬝ᵥ (A *ᵥ w) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hj := Real.sqrt_pos.2 (hAd j)
    have hk := Real.sqrt_pos.2 (hAd k)
    rw [Real.sqrt_mul (hAd j).le, hwdef]
    field_simp
  rw [hw]
  have hq : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have := hA' hw0; rw [star_trivial] at this; exact this.le
  by_cases hn : u none = 0
  · have hw0 : w ≠ 0 := by
      intro hw0
      apply hu
      funext o
      rcases o with _ | j
      · exact hn
      · have h := congrFun hw0 j
        simp only [hwdef, Pi.zero_apply, div_eq_zero_iff] at h
        rcases h with h | h
        · exact h
        · exact absurd h (Real.sqrt_pos.2 (hAd j)).ne'
    have := hA' hw0; rw [star_trivial] at this
    rw [hn]; simpa using this
  · have : 0 < u none ^ 2 := by positivity
    linarith

/-- The paper's norming `Δₙ`, made positive for small `n` (`max · 1`). -/
noncomputable def gdlanDeltaPos (cD : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (n : ℕ) : Option (Fin q) → ℝ
  | none => √(2 / max (n : ℝ) 1)
  | some j => 1 / √(cD * A j j / 2 * max (Real.log n) 1)

lemma gdlanDeltaPos_pos {cD : ℝ} (hcD : 0 < cD) {A : Matrix (Fin q) (Fin q) ℝ} (hAd : ∀ j, 0 < A j j)
    (n : ℕ) (o : Option (Fin q)) : 0 < gdlanDeltaPos cD A n o := by
  rcases o with _ | j
  · exact Real.sqrt_pos.2 (by positivity)
  · have : 0 < cD * A j j / 2 * max (Real.log n) 1 :=
      mul_pos (by have := hAd j; positivity) (lt_max_of_lt_right one_pos)
    simp only [gdlanDeltaPos]; positivity

lemma gdlanDeltaPos_eventually (cD : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    ∀ᶠ n : ℕ in atTop, gdlanDeltaPos cD A n = gdlanDelta cD A n := by
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hL, eventually_ge_atTop 1] with n hn hn1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  funext o
  rcases o with _ | j
  · simp only [gdlanDeltaPos, gdlanDelta, max_eq_left h1]
  · simp only [gdlanDeltaPos, gdlanDelta, max_eq_left hn]

end MLEJets

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Real Matrix GaussianLean Metric Set GaussianLean.Skeleton.LK

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:info` from `ΔₙIₙΔₙ → Γ`** for `τ` and several boundary coordinates (via `cor_verify_info`), on designs of
`K n = n + k` points, with the paper's norming `gdlanDelta c_D 𝒜 (n + k)` (made positive for small `n`): the bound
`Δ²J ≤ C` from `Jm_le_order0` (for `τ`) and `Jm_le_half` (for the boundary coordinates). -/
theorem infoAss_gdlanDelta (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (k : ℕ) (hK : ∀ n, K n = n + k)
    (hγ0 : P.γ 0 = 0) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    {cD : ℝ} (hcD : 0 < cD) {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hAs : A.IsSymm)
    (hconv : ∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD A (n + k) (finSuccEquiv q a) *
      P.Iθ K x hx n a b * gdlanDelta cD A (n + k) (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma A (finSuccEquiv q a) (finSuccEquiv q b))))
    (Θ : Set (Fin (q + 1) → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) (q + 1) N)
    (trE2 kl₁ kl₂ : ℕ → (Fin (q + 1) → ℝ) → ℝ) :
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAd : ∀ j, 0 < A j j := fun j => hA.diag_pos
  set f := finSuccEquiv q
  have hV : 0 < volume.real (ball (0 : E) 1) := by
    show 0 < ((volume : Measure E) (ball (0 : E) 1)).toReal
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set K₀ := max (volume.real (ball (0 : E) 1)) (d * volume.real (ball (0 : E) 1))
  have hK₀ : 0 ≤ K₀ := le_max_of_le_left hV.le
  set Cθ : Fin q → ℝ := fun j => K₀ * (1 + 1 / d) / (cD * A j j / 2) with hCθ
  have hCθ0 : ∀ j, 0 ≤ Cθ j := fun j => by have := hAd j; simp only [hCθ]; positivity
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n + k : ℕ) :=
    tendsto_add_atTop_nat k |>.eventually
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  have hDev : ∀ᶠ n : ℕ in atTop, gdlanDeltaPos cD A (n + k) = gdlanDelta cD A (n + k) :=
    tendsto_add_atTop_nat k |>.eventually (gdlanDeltaPos_eventually cD A)
  have hJm : ∀ n a, P.Jm K n a = P.Jm (fun n => n) (n + k) a := fun n a => by simp only [Jm, hK]
  refine Partials19b.cor_verify_info (P.model K x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0) (fun _ _ => rfl)
    (Δ' := fun n a => gdlanDeltaPos cD A (n + k) (f a)) (Γ := (gdlanGamma A).submatrix f f)
    (fun n a => gdlanDeltaPos_pos hcD hAd (n + k) (f a)) (fun a b => ?_) (fun a => ?_)
    ((gdlanGamma_posDef A hA hAs).submatrix f.injective)
    (C := 2 * volume.real (ball (0 : E) 1) + ∑ j, Cθ j + 1)
    (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCθ0 j]) ?_ trivial
  · refine (hconv a b).congr' ?_
    filter_upwards [hDev] with n hn
    simp only [hn]
    rfl
  · show gdlanGamma A (f a) (f a) = 1
    rcases f a with _ | j
    · rfl
    · show A j j / √(A j j * A j j) = 1
      rw [Real.sqrt_mul_self (hAd j).le, div_self (hAd j).ne']
  · filter_upwards [hDev, hL, eventually_ge_atTop 1] with n hn hLn hn1 a
    set m := n + k with hm
    have hm1 : 1 ≤ m := by omega
    have hn0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hLp : 0 < Real.log m := by linarith
    show gdlanDeltaPos cD A m (f a) ^ 2 * P.Jm K n a ≤ _
    rw [hn, hJm]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [f, finSuccEquiv_zero, gdlanDelta]
      rw [Real.sq_sqrt (by positivity)]
      have hJ := P.Jm_le_order0 0 hγ0 m hm1
      have : 2 / (m : ℝ) * P.Jm (fun n => n) m 0 ≤ 2 * volume.real (ball (0 : E) 1) := by
        calc 2 / (m : ℝ) * P.Jm (fun n => n) m 0 ≤ 2 / m * (volume.real (ball (0 : E) 1) * m) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = 2 * volume.real (ball (0 : E) 1) := by field_simp
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCθ0 j]
    · simp only [f, finSuccEquiv_succ, gdlanDelta]
      have hkj : 0 < cD * A j j / 2 := by have := hAd j; positivity
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hJ := P.Jm_le_half hd j.succ (hγ j) m hm1
      have h1 : 1 / (cD * A j j / 2 * Real.log m) * P.Jm (fun n => n) m j.succ ≤ Cθ j := by
        calc 1 / (cD * A j j / 2 * Real.log m) * P.Jm (fun n => n) m j.succ
            ≤ 1 / (cD * A j j / 2 * Real.log m) * (K₀ * (1 + Real.log m / d)) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = K₀ * (1 / Real.log m + 1 / d) / (cD * A j j / 2) := by field_simp
          _ ≤ Cθ j := by
              simp only [hCθ]
              gcongr
              rw [div_le_one hLp]; exact hLn
      have h2 : Cθ j ≤ ∑ j, Cθ j := Finset.single_le_sum (fun j _ => hCθ0 j) (Finset.mem_univ j)
      linarith [hV]

set_option maxHeartbeats 2000000 in
/-- **`cor:verify`(a) on the concrete Part 1 model: `τ` and several boundary coordinates** (`supp/part1.tex`,
Corollary `cor:verify`(a); `thm:gdlan`(a)). The family `P` has `q + 1` jet coordinates: `τ` (index `0`, `s_τ ≡ 1`,
order `0`) and boundary coordinates `j.succ` (order `d/2`, differentiable scores with `‖∇s‖ ≤ C_g w_{d/2+1}`,
directional expansion `|ω|^{d/2}s_{j.succ}(ω) − σ_j(ω̂) → 0` uniformly) with `𝒜 = ∫_Sσσᵀ ≻ 0`, `f₀` slowly varying.
On designs of `n` distinct points of a bounded `D` (`|∂D| = 0`, `|D̄| > 0`, `T_n ⊂ D`) satisfying `ass:design`:
`I_{n,ττ} = n/2`; with `c_D = 2κ_D = |D̄|/{d(2π)^d}`, the paper's `Δₙ = gdlanDelta c_D 𝒜 n`
(`diag((n/2)^{-1/2}, (κ_j log n)^{-1/2})`, `κ_j = c_D𝒜_jj/2 = |D̄|𝒜_jj/{2d(2π)^d}`) gives `ΔₙIₙΔₙ → Γ = gdlanGamma 𝒜`
(`diag(1, 𝒜_jk/(𝒜_jj𝒜_kk)^{1/2})`) entrywise (indices transported by `finSuccEquiv`: `0 ↦ τ`, `j.succ ↦ θ_j`);
and **`ass:info` holds** for the model (`InfoAss`, via `cor_verify_info`). -/
theorem cor_verify_a_multi (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0 : P.γ 0 = 0) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ (P.sc j.succ)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (P.sc j.succ) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j.succ ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (Θ : Set (Fin (q + 1) → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin n)) (q + 1) N)
    (trE2 kl₁ kl₂ : ℕ → (Fin (q + 1) → ℝ) → ℝ) :
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    (∀ n, P.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
      (∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q a) *
          P.Iθ (fun n => n) x hx n a b * gdlanDelta cD (Part1Lower.gramDir σ) n (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
      InfoAss (P.model (fun n => n) x hx Θ Dset O trE2 kl₁ kl₂) := by
  intro cD
  set A := Part1Lower.gramDir σ with hAdef
  set κD : ℝ := (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) with hκD
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hκD0 : 0 < κD := by positivity
  have hcD : 0 < cD := by positivity
  have hAd : ∀ j, 0 < A j j := fun j => hA.diag_pos
  have hAs : A.IsSymm := Part1Lower.gramDir_symm σ
  set f := finSuccEquiv q
  set I' : ℕ → Matrix (Option (Fin q)) (Option (Fin q)) ℝ :=
    fun n => (P.Iθ (fun n => n) x hx n).submatrix f.symm f.symm with hI'
  have hI's : ∀ n, (I' n).IsSymm := fun n => (P.Iθ_isSymm _ x hx n).submatrix f.symm
  -- the density part of `gd-ass:boundary`
  have hs2 : 2 * (P.s / 2) = P.s := by ring
  have hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) (P.s / 2) :=
    ⟨by rw [hs2]; exact P.s_gt, ⟨P.c0, P.C0, P.c0_pos, fun ω => ⟨by rw [hs2]; exact P.lo ω, by rw [hs2]; exact P.hi ω⟩⟩,
      hslow⟩
  -- the middle term `m` and the trace term `t`
  set c : ℕ → Fin q → ℝ := fun n k =>
    ∫ ω, P.sc k.succ ω * gramDens volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) ω with hc
  set m : ℕ → (Fin q → ℝ) → ℝ := fun n w => ∑ j, w j * c n j with hm
  set t : ℕ → (Fin q → ℝ) → ℝ := fun n w =>
    2 * (w ⬝ᵥ ((P.Iθ (fun n => n) x hx n).submatrix Fin.succ Fin.succ *ᵥ w)) with ht
  have hττ : ∀ n, P.Iθ (fun n => n) x hx n 0 0 = n / 2 := fun n => P.Iθ_self_of_unit (fun n => n) x hx n hu
  -- `hid`
  have hid : ∀ᶠ n : ℕ in atTop, ∀ v : Option (Fin q) → ℝ,
      2 * (v ⬝ᵥ I' n *ᵥ v) = n * v none ^ 2 + 2 * v none * m n (fun j => v (some j)) +
        t n (fun j => v (some j)) := by
    refine Eventually.of_forall fun n v => ?_
    have hcr : ∀ k : Fin q, P.Iθ (fun n => n) x hx n 0 k.succ = c n k / 2 ∧
        P.Iθ (fun n => n) x hx n k.succ 0 = c n k / 2 := fun k =>
      P.Iθ_cross_of_unit (fun n => n) x hx n hu k.succ
    rw [quad_option]
    simp only [hI', submatrix_apply, f, finSuccEquiv_symm_none, finSuccEquiv_symm_some, hττ,
      fun k => (hcr k).1, fun k => (hcr k).2, ht, hm, dotProduct, mulVec]
    have e1 : ∑ k, c n k / 2 * v (some k) = (∑ j, v (some j) * c n j) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ j, v (some j) * (c n j / 2 * v none +
        ∑ k, P.Iθ (fun n => n) x hx n j.succ k.succ * v (some k)) =
        v none * (∑ j, v (some j) * c n j) / 2 +
          ∑ j, v (some j) * ∑ k, P.Iθ (fun n => n) x hx n j.succ k.succ * v (some k) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]
    ring
  -- `hm`
  choose Cx hCx using fun j : Fin q => P.sc_gramDens_bound hd hD j.succ (hγ j)
  have hmb : ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      |m n w| ≤ (∑ j, |Cx j|) * √(∑ j, w j ^ 2) * (1 + √n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn w
    have hwj : ∀ j, |w j| ≤ √(∑ j, w j ^ 2) := fun j =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j))
    have hcj : ∀ j, |c n j| ≤ |Cx j| * √n := fun j =>
      ((hCx j) (x n) (hx n) (hxD n) hn).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
    calc |m n w| ≤ ∑ j, |w j * c n j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, √(∑ j, w j ^ 2) * (|Cx j| * √n) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hwj j) (hcj j) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (∑ j, |Cx j|) * √(∑ j, w j ^ 2) * √n := by
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (∑ j, |Cx j|) * √(∑ j, w j ^ 2) * (1 + √n) := by
          have : 0 ≤ (∑ j, |Cx j|) * √(∑ j, w j ^ 2) :=
            mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (Real.sqrt_nonneg _)
          nlinarith
  -- `hup`, `hlo`
  have H := P.Iθ_sub_dir_unif Fin.succ hd hx hD hfr hvol hxD hdes hDen hdiff hgrad hσm hσb hlim
  have hup : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      t n w ≤ cD * (w ⬝ᵥ A *ᵥ w) * Real.log n + ε * (∑ j, w j ^ 2) * Real.log n := by
    intro ε hε
    filter_upwards [H (ε / 2) (by positivity)] with n hn w
    have := (abs_le.1 (hn w)).2
    simp only [ht]
    linarith
  have hlo : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin q → ℝ,
      cD * (w ⬝ᵥ A *ᵥ w) * Real.log n - ε * (∑ j, w j ^ 2) * Real.log n ≤ t n w := by
    intro ε hε
    filter_upwards [H (ε / 2) (by positivity)] with n hn w
    have := (abs_le.1 (hn w)).1
    simp only [ht]
    linarith
  have hconvO := gdlan_a_assembly hcD A hAs hAd I' hI's m t hid hmb hup hlo
  have hIeq : ∀ n (a b : Fin (q + 1)), I' n (f a) (f b) = P.Iθ (fun n => n) x hx n a b := fun n a b => by
    simp only [hI', submatrix_apply, Equiv.symm_apply_apply]
  have hconv : ∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD A n (f a) *
      P.Iθ (fun n => n) x hx n a b * gdlanDelta cD A n (f b)) atTop (𝓝 (gdlanGamma A (f a) (f b))) :=
    fun a b => (hconvO (f a) (f b)).congr fun n => by rw [hIeq]
  exact ⟨hττ, hconv, P.infoAss_gdlanDelta hd (fun n => n) x hx 0 (fun n => rfl) hγ0 hγ hcD hA hAs
    (fun a b => hconv a b) Θ Dset O trE2 kl₁ kl₂⟩


set_option maxHeartbeats 1000000 in
/-- **The two-sided directional bound behind `lem:gdkl` with several boundary coordinates**: under the hypotheses of
`Iθ_sub_dir_unif` and `𝒜 ≻ 0`, there are `0 < c ≤ C` with `c|v|² log n ≤ vᵀ(Iₙ)_{ιι}v ≤ C|v|² log n` for all `v`,
eventually (`gramDir_quad_lower` for the lower constant, `|vᵀ𝒜v| ≤ (∑|𝒜_jk|)|v|²` for the upper one). This is the
input `c log K ≤ I_θθ ≤ C log K` of the one-coordinate `klG_ge_boundary`, per direction and uniformly in it. -/
theorem Iθ_sub_quad_two_sided {Q : ℕ} (P : P1ScoreFamily Q N d) {p : ℕ} (ι : Fin p → Fin Q) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ i, Differentiable ℝ (P.sc (ι i))) {Cg : ℝ}
    (hgrad : ∀ i ω, ‖fderiv ℝ (P.sc (ι i)) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin p → E → ℝ} {M : ℝ} (hσm : ∀ i, Measurable (σ i)) (hσb : ∀ i ω, |σ i ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ i ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc (ι i) ω - Part1Lower.dirN (σ i) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef) :
    ∃ c > 0, ∃ C, ∀ᶠ n : ℕ in atTop, ∀ v : Fin p → ℝ,
      c * (∑ i, v i ^ 2) * Real.log n ≤ v ⬝ᵥ ((P.Iθ (fun n => n) x hx n).submatrix ι ι *ᵥ v) ∧
      v ⬝ᵥ ((P.Iθ (fun n => n) x hx n).submatrix ι ι *ᵥ v) ≤ C * (∑ i, v i ^ 2) * Real.log n := by
  set A := Part1Lower.gramDir σ
  set κD : ℝ := (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) with hκD
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ0 : 0 < κD := by positivity
  obtain ⟨lam, hlam, hlow⟩ := Part1Lower.gramDir_quad_lower hA
  set CA : ℝ := ∑ j, ∑ k, |A j k| with hCA
  have hupA : ∀ v : Fin p → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ CA * ∑ i, v i ^ 2 := fun v => by
    set S := ∑ i, v i ^ 2
    have hvj : ∀ j, |v j| ≤ √S := fun j =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    have hS : √S * √S = S := Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have e : v ⬝ᵥ (A *ᵥ v) = ∑ j, ∑ k, v j * A j k * v k := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, hCA, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    calc v j * A j k * v k ≤ |v j * A j k * v k| := le_abs_self _
      _ = |A j k| * (|v j| * |v k|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |A j k| * (√S * √S) := by
          gcongr
          · exact hvj j
          · exact hvj k
      _ = |A j k| * S := by rw [hS]
  have H := P.Iθ_sub_dir_unif ι hd hx hD hfr hvol hxD hdes hDen hdiff hgrad hσm hσb hlim
  refine ⟨κD * lam / 2, by positivity, κD * CA + κD * lam / 2, ?_⟩
  filter_upwards [H (κD * lam / 2) (by positivity), eventually_ge_atTop 1] with n hn hn1 v
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hS0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨h1, h2⟩ := abs_le.1 (hn v)
  have hl := hlow v
  have hu := hupA v
  have hl' : κD * (lam * (∑ i, v i ^ 2)) * Real.log n ≤ κD * (v ⬝ᵥ (A *ᵥ v)) * Real.log n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hκ0.le) hL
  have hu' : κD * (v ⬝ᵥ (A *ᵥ v)) * Real.log n ≤ κD * (CA * ∑ i, v i ^ 2) * Real.log n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hκ0.le) hL
  constructor <;> nlinarith

end MLEJets.Bridge.P1ScoreFamily

/-! ### `thm:main1`(b) on the concrete model (`genmle_paper_F5`), several boundary coordinates -/

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Real Matrix GaussianLean Metric Set GaussianLean.Skeleton.LK

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma ret_ℓ_truth_q (P : P1ScoreLocal' q N d) (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (ω : E) :
    (D.extend R hR).ℓ (D.extend R hR).θ0 (D.extend R hR).η0 ω = P.ℓ P.θ0 P.η0 ω :=
  D.ℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω

lemma ret_sc_q (P : P1ScoreLocal' q N d) (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (a : Fin q) (ω : E) :
    (D.extend R hR).sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := by
  show D.Dℓe R P.θ0 P.η0 ω (Pi.single a 1) = _
  have h := D.Dℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω
  exact DFunLike.congr_fun h _

set_option maxHeartbeats 2000000 in
/-- **`cor:verify`(a) ⇒ `thm:main1`(b), `τ` and several boundary coordinates, with a nuisance on `Θ'×H'`**
(`supp/part1.tex`, Corollary `cor:verify`(a)): on the concrete Part 1 model of `genmle_paper_F5` (the `retΘ`
extension of `P : P1ScoreLocal' (q+1)`, `ass:score`(a) with constants uniform on `U × H'`, the `C²` clause `hC2`),
with the paper's design `Tₙ ⊂ D` of `n` points satisfying `ass:design` (the model uses `T_{n+1}`), coordinate `0`
the scale `τ`, coordinates `j.succ` boundary coordinates with directional limits `σ_j` and `𝒜 = ∫_Sσσᵀ ≻ 0`, `f₀`
slowly varying, and `ass:ident` (`hid`, the KL clause of `lem:gdkl`) kept as the named input: `ass:info` holds
(derived through `cor_verify_a_multi` and `infoAss_gdlanDelta`), and the maximum-likelihood clause of `thm:main1`(b):
for `H₁ = {η*}` and `H₁ = H` every maximiser selection has `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands under every
`P_{ϑ₀,η}`, `η ∈ H`, and attains the minimax bound there. -/
theorem cor_verify_a_multi_main1b (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E} {Θ : Set (Fin (q + 1) → ℝ)}
    (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N}
    (hid : IdentAss (P1ScoreFamily.model ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
      (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))) H)
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    InfoAss M ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe M
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := ret_ℓ_truth_q P Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d)) with hcDdef
  have hcD : 0 < cD := by positivity
  have hmain := Pe.cor_verify_a_multi hd hx hD hfr hvol hxD hdes (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ'
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) Θ Dset
    (P1ScoreFamily.fieldO Pe (fun n => n) x hx Dset) (P1ScoreFamily.trG Pe (fun n => n) x hx)
    (P1ScoreFamily.klG Pe (fun n => n) x hx) (P1ScoreFamily.klM' Pe (fun n => n) x hx)
  obtain ⟨-, hconv, -⟩ := hmain
  have hinfo : InfoAss M :=
    Pe.infoAss_gdlanDelta hd (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) 1 (fun n => rfl) hγ0' hγ'
      hcD hA (Part1Lower.gramDir_symm σ) (fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)) Θ Dset _ _ _ _
  have hγd : ∀ a : Fin (q + 1), 2 * P.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · rw [hγ j]; linarith
  have h := genmle_paper_F5 P hR (K := fun n => n + 1) (x := fun n => x (n + 1)) (fun n => hx (n + 1))
    (Dset := Dset) hΘc hΘcv hΘU hΘ hC2 hD (fun n j => hxD (n + 1) j) (fun n => Nat.le_add_left 1 n)
    (tendsto_add_atTop_nat 1) hγd hinfo hid hH hHR hηs
  exact ⟨hinfo, h.1⟩

end MLEJets.Bridge.P1ScoreLocal'
