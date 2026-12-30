import MLEJets.Bridge.P1CorVerifyGrid
import MLEJets.Bridge.P1CorVerifyD

/-!
# `cor:verify`(b): periodic designs (`thm:gdperiodic`), definitions, the grid case and the reduction

Paper: `supp/part1.tex`, Section `sec:gdperiodic` (l.433-500): Theorem `thm:gdperiodic` and the proof of
Corollary `cor:verify`(b) (l.420-424).

General (namespace `MLEJets.Periodic`, coordinates `ℝ^d` as in `foldSum`/`gridCube`):
* `PerPattern d p`: a periodic pattern, the lattice `Λ = Bℤ^d` (`det B ≠ 0`) and offsets `x_1,…,x_p`.
  - `dual k = B^{-⊤}k` (the dual lattice `Λ^* = B^{-⊤}ℤ^d`), `als h ω k = ω + (2π/h)B^{-⊤}k` (the aliases `ω_q`);
  - `design h D = {h(x_r + Bk)} ∩ D` (the design `T_h`);
  - `G h f ω`: the matrix spectral density `G_h(ω)_{rs} = ∑_{q∈Λ^*} f(ω_q)e^{iω_q·h(x_r-x_s)}` (with `∂_aG_h`
    = `G h (∂_af)`);
  - `cell h`: the Voronoi cell `C_{h,Λ}` of `(2π/h)Λ^*` (Euclidean distance);
  - `Iper vD h f g`: `Ĩ^per_{h,ab} = |D|/(2(2π)^d) ∫_{C_{h,Λ}} tr(G_h⁻¹∂_aG_hG_h⁻¹∂_bG_h)`.
* `GdPeriodicInfoConcl I It`: the information part of `thm:gdperiodic`, `Δ_h(I_h - Ĩ_h)Δ_h → 0`,
  `Δ_h = diag(Ĩ_h)^{-1/2}`.
* The trivial pattern `triv d` (`B = 1`, `p = 1`, `x_1 = 0`): `triv_G` (`G_h = (f)_h`, the folding), `triv_cell`
  (`C_{h,ℤ^d} = C_h`, the cube), `triv_trace`, `triv_Iper` (`Ĩ^per_h = Ĩ_h = c_D/2∫_{C_h}s_{h,a}s_{h,b}`).

Paper-specific (`P1ScoreFamily`):
* `Iper_triv_eq_whJ`: for the trivial pattern, `Ĩ^per_h` is the Whittle matrix `whJ` of the grid files.
* **`gdperiodic_info_triv`**: the information part of `thm:gdperiodic` for the trivial pattern, under the
  conditions of `thm:main2` (through `cor_verify_c_info`), with `ass:info`.
* **`cor_verify_b_info`**: `cor:verify`(b), `ass:info`, from the information part of `thm:gdperiodic`
  (`GdPeriodicInfoConcl`), `Δ_hĨ_hΔ_h → Γ^per ≻ 0` and `J_{n,a} ≤ CĨ_{h,aa}` (Assumption C for `Ĩ^per` with the
  geometric comparison `J_{n,a} ≤ C∫_{C_{h,Λ}}m_a²`), for any matrix sequence `Ĩ_h`.
* `ratio_norming_ge`: under the information part, `diag(I_h)^{-1/2} = Δ_h{1+o(1)}`; eventually
  `Δ_{n,a}/Δ_{h,a} ≥ 1/2`.
* **`cor_verify_b_ident`**: `cor:verify`(b), `ass:ident` (`HK` with the Gaussian atoms), from the bound
  `tr(ΠR_ϑΠR_ϑ) ≥ c|Δ_h⁻¹(ϑ-ϑ₀)|² - C` of the proof of `thm:gdperiodic` and `lem:kl-main`(a)
  (`quident_klLower_model`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean

variable {d p : ℕ}

/-- A **periodic pattern** (`sec:gdperiodic`): the lattice `Λ = Bℤ^d` (`B` invertible; `p = |det B|` in the paper is
the number of points per cell, here the number of offsets) and offsets `x_1,…,x_p` in a fundamental cell. -/
structure PerPattern (d p : ℕ) where
  /-- The lattice matrix. -/
  B : Matrix (Fin d) (Fin d) ℝ
  B_det : B.det ≠ 0
  /-- The offsets. -/
  x : Fin p → Fin d → ℝ

namespace PerPattern

variable (P : PerPattern d p)

/-- The dual lattice point `B^{-⊤}k`, `k ∈ ℤ^d` (`Λ^* = B^{-⊤}ℤ^d`). -/
def dual (k : Fin d → ℤ) : Fin d → ℝ := (P.Bᵀ)⁻¹ *ᵥ intVec k

/-- The alias `ω_q = ω + 2πq/h`, `q = B^{-⊤}k ∈ Λ^*`. -/
def als (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) : Fin d → ℝ := ω + (2 * π / h) • P.dual k

/-- The periodic design `T_h = {h(x_r + λ) : r ≤ p, λ ∈ Λ} ∩ D`. -/
def design (h : ℝ) (D : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {t | t ∈ D ∧ ∃ r k, t = h • (P.x r + P.B *ᵥ intVec k)}

/-- The **matrix spectral density** `G_h(ω)_{rs} = ∑_{q∈Λ^*} f(ω_q) e^{iω_q·h(x_r-x_s)}` of the `p`-variate process on
`hΛ`; `∂_aG_h` is `G h (∂_af)`. -/
def G (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r s => ∑' k : Fin d → ℤ, (f (P.als h ω k) : ℂ) *
    Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ))

/-- The **Voronoi cell** `C_{h,Λ}` of the dual lattice `(2π/h)Λ^*` (Euclidean distance). -/
def cell (h : ℝ) : Set (Fin d → ℝ) := {ω | ∀ k : Fin d → ℤ, ω ⬝ᵥ ω ≤ P.als h ω k ⬝ᵥ P.als h ω k}

/-- **The multivariate Whittle information** `Ĩ^per_{h,ab} = |D|/(2(2π)^d) ∫_{C_{h,Λ}} tr(G_h⁻¹∂_aG_hG_h⁻¹∂_bG_h)`
(`vD = |D|`, `g a = ∂_af`). -/
def Iper {q : ℕ} (vD h : ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (a b : Fin q) : ℝ :=
  vD / (2 * (2 * π) ^ d) * ∫ ω in P.cell h,
    ((P.G h f ω)⁻¹ * P.G h (g a) ω * (P.G h f ω)⁻¹ * P.G h (g b) ω).trace.re

end PerPattern

/-- **The information part of `thm:gdperiodic`** for an information sequence `I` and a Whittle sequence `Ĩ`:
`Δ_h(I_h - Ĩ_h)Δ_h → 0` with `Δ_h = diag(Ĩ_h)^{-1/2}`. -/
def GdPeriodicInfoConcl {q : ℕ} (I It : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * (I n a b - It n a b) * It n b b ^ (-(1 : ℝ) / 2)) atTop
    (𝓝 0)

/-! ### The trivial pattern: the cubic grid -/

/-- The trivial pattern `Λ = ℤ^d`, `p = 1`, `x_1 = 0` (the cubic grid `hℤ^d ∩ D`). -/
def triv (d : ℕ) : PerPattern d 1 := ⟨1, by simp, fun _ => 0⟩

lemma triv_dual (k : Fin d → ℤ) : (triv d).dual k = intVec k := by
  simp [PerPattern.dual, triv]

lemma triv_G (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    (triv d).G h f ω = Matrix.of fun _ _ => ((foldSum h f ω : ℝ) : ℂ) := by
  ext r s
  simp only [PerPattern.G, Matrix.of_apply, foldSum, PerPattern.als, triv_dual]
  rw [Complex.ofReal_tsum]
  congr 1; funext k
  simp [triv]

/-- The inverse of a `1 × 1` matrix. -/
lemma inv_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) : A⁻¹ = Matrix.of fun _ _ => (A 0 0)⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one, Ring.inverse_eq_inv']
  ext i j
  fin_cases i; fin_cases j; simp

lemma triv_trace (A B C : ℂ) :
    ((Matrix.of fun _ _ => A : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * (Matrix.of fun _ _ => B) *
      (Matrix.of fun _ _ => A)⁻¹ * (Matrix.of fun _ _ => C)).trace = B / A * (C / A) := by
  rw [inv_fin_one]
  simp [Matrix.trace_fin_one, Matrix.mul_apply]
  ring

/-- The Voronoi cell of `(2π/h)ℤ^d` is the cube `C_h = [-π/h, π/h]^d`. -/
lemma triv_cell {h : ℝ} (hh : 0 < h) : (triv d).cell h = gridCube (d := d) h 0 := by
  set c := 2 * π / h with hc
  have hc0 : 0 < c := by positivity
  have hpc : π / h = c / 2 := by rw [hc]; ring
  ext ω
  simp only [PerPattern.cell, PerPattern.als, triv_dual, mem_ofPred_eq, gridCube, mem_Icc, Pi.le_def, sub_zero,
    one_mul, hpc]
  constructor
  · intro H
    have key : ∀ i, |ω i| ≤ c / 2 := by
      intro i
      have h1 := H (Pi.single i 1)
      have h2 := H (Pi.single i (-1))
      have e : ∀ z : ℤ, (ω + c • intVec (Pi.single i z : Fin d → ℤ)) ⬝ᵥ (ω + c • intVec (Pi.single i z)) =
          ω ⬝ᵥ ω + (2 * c * z * ω i + c ^ 2 * z ^ 2) := by
        intro z
        have hv : intVec (Pi.single i z : Fin d → ℤ) = Pi.single i (z : ℝ) := by
          funext j; by_cases hj : j = i
          · subst hj; simp [intVec]
          · simp [intVec, Pi.single_apply, hj]
        rw [hv]
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← sub_eq_zero]
        have : ∀ j, (ω j + c * (Pi.single i (z : ℝ) : Fin d → ℝ) j) * (ω j + c * (Pi.single i (z : ℝ) : Fin d → ℝ) j)
            - ω j * ω j = if j = i then 2 * c * z * ω i + c ^ 2 * z ^ 2 else 0 := by
          intro j; by_cases hj : j = i
          · subst hj; simp; ring
          · simp [Pi.single_apply, hj]
        have hs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => this j
        rw [Finset.sum_sub_distrib] at hs
        rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ _)] at hs
        linarith
      rw [e] at h1 h2
      push_cast at h1 h2
      rw [abs_le]; constructor <;> nlinarith
    exact ⟨fun i => by have := key i; rw [abs_le] at this; linarith,
      fun i => by have := key i; rw [abs_le] at this; linarith⟩
  · rintro ⟨hlo, hhi⟩ k
    have hi : ∀ i, |ω i| ≤ c / 2 := fun i => abs_le.2 ⟨by linarith [hlo i], hhi i⟩
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hk : (intVec k i) = (k i : ℝ) := rfl
    rw [hk]
    have hz : (k i : ℝ) = 0 ∨ 1 ≤ |(k i : ℝ)| := by
      rcases eq_or_ne (k i) 0 with h0 | h0
      · left; simp [h0]
      · right; rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    rcases hz with hz | hz
    · rw [hz]; simp
    · have hsq : |(k i : ℝ)| ≤ (k i : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith
      have hprod : -(2 * c * (k i : ℝ) * ω i) ≤ 2 * c * |(k i : ℝ)| * (c / 2) := by
        have := abs_mul (k i : ℝ) (ω i)
        have h3 : |(k i : ℝ) * ω i| ≤ |(k i : ℝ)| * (c / 2) := by
          rw [this]; exact mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)
        have h4 := neg_abs_le ((k i : ℝ) * ω i)
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
      nlinarith

/-- **For the trivial pattern `Ĩ^per_h = Ĩ_h`** (`p = 1`): `|D|/(2(2π)^d)∫_{C_h} s_{h,a}s_{h,b}`,
`s_{h,a} = (∂_af)_h/(f)_h`. -/
lemma triv_Iper {q : ℕ} {h : ℝ} (hh : 0 < h) (vD : ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (a b : Fin q) :
    (triv d).Iper vD h f g a b = vD / (2 * (2 * π) ^ d) * ∫ ω in gridCube (d := d) h 0,
      foldSum h (g a) ω / foldSum h f ω * (foldSum h (g b) ω / foldSum h f ω) := by
  simp only [PerPattern.Iper, triv_cell hh, triv_G, triv_trace]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Periodic

variable {d : ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- For the trivial pattern, `Ĩ^per_h` of the family is the grid Whittle matrix `whJ` (`c_D = |D|/(2π)^d`). -/
lemma Iper_triv_eq_whJ (vD : ℝ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (n : ℕ) (a b : Fin q) :
    (triv d).Iper vD (h n) P.f0R P.g0R a b = P.whJ (vD / (2 * π) ^ d) h n a b := by
  rw [triv_Iper (hh n)]
  simp only [whJ, p3Sym]
  congr 1
  field_simp

/-- **The information part of `thm:gdperiodic` for the trivial pattern** (`p = 1`, `Λ = ℤ^d`: the grid
`hℤ^d ∩ D`), with `Ĩ^per_h` (`Iper`) as defined for any pattern, under the conditions of `thm:main2` read on `P`
(those of `cor_verify_c_info`, with Assumption C and the Whittle limit stated for `Ĩ^per_h`):
`Δ_h(I_h - Ĩ^per_h)Δ_h → 0`, and `ass:info` holds. -/
theorem gdperiodic_info_triv (hd : 1 ≤ d) {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0R (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0R η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0R a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0R η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤
      C * (triv d).Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => (triv d).Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      (triv d).Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      (triv d).Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (Nn n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    GdPeriodicInfoConcl (P.Iθ Nn x hx)
      (fun n => Matrix.of fun a b => (triv d).Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) ∧
    InfoAss (P.model Nn x hx Θ Dset O trE2 kl₁ kl₂) := by
  have e : ∀ n a b, (triv d).Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b =
      P.whJ ((volume (closure Dd)).toReal / (2 * π) ^ d) h n a b := fun n a b => P.Iper_triv_eq_whJ _ h hh n a b
  simp only [e] at hC1 hW
  obtain ⟨hconv, hinfo⟩ := P.cor_verify_c_info hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hAω hfω hfω'
    hgω hgω' hh0 hγd rfl hC1 hΓ hW Θ Dset O trE2 kl₁ kl₂
  refine ⟨fun a b => ?_, hinfo⟩
  have := (hconv a b).sub (hW a b)
  rw [sub_self] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only [Matrix.of_apply, e]
  ring

/-- **`cor:verify`(b), `ass:info`, from `thm:gdperiodic`** (proof of `cor:verify`(b), `supp/part1.tex` l.420-422):
for any design `x` and any matrix sequence `Ĩ_h` (in the paper `Ĩ^per_h` of the periodic pattern), if the information
part of `thm:gdperiodic` holds (`Δ_h(I_h - Ĩ_h)Δ_h → 0`, `Δ_h = diag(Ĩ_h)^{-1/2}`), `Δ_hĨ_hΔ_h → Γ^per ≻ 0`, and
`J_{n,a} ≤ CĨ_{h,aa}` (Assumption C for `Ĩ^per`, `Ĩ_{h,jj} ≥ c∫_{C_{h,Λ}}m_j²`, together with
`J_{n,a} = ∫_{|ω|<n^{1/d}} m_a² ≤ C∫_{C_{h,Λ}}m_a²`), then `Δ_hI_hΔ_h → Γ^per` and `ass:info` holds. -/
theorem cor_verify_b_info (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ n a, 0 < It n a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) It)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b)))
    (hJ : ∃ C, ∀ n a, P.Jm K n a ≤ C * It n a a)
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨C1, hC1⟩ := hJ
  set Δ' : ℕ → Fin q → ℝ := fun n a => It n a a ^ (-(1 : ℝ) / 2) with hΔ'def
  have hΔ'pos : ∀ n a, 0 < Δ' n a := fun n a => rpow_pos_of_pos (hpos n a) _
  have hconv : ∀ a b, Tendsto (fun n => Δ' n a * P.Iθ K x hx n a b * Δ' n b) atTop (𝓝 (Γ a b)) := by
    intro a b
    have := (hper a b).add (hW a b)
    rw [zero_add] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [hΔ'def]; ring
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    exact (rpow_half_mul_self_mul (hpos n a)).symm
  have hJ' : ∀ᶠ n in atTop, ∀ a, Δ' n a ^ 2 * P.Jm K n a ≤ |C1| + 1 := by
    refine Eventually.of_forall fun n a => ?_
    have hJ := hpos n a
    show (It n a a ^ (-(1 : ℝ) / 2)) ^ 2 * _ ≤ _
    rw [rpow_half_sq' hJ]
    calc (It n a a)⁻¹ * P.Jm K n a ≤ (It n a a)⁻¹ * (|C1| * It n a a) :=
          mul_le_mul_of_nonneg_left ((hC1 n a).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hJ.le))
            (inv_nonneg.2 hJ.le)
      _ = |C1| := by field_simp
      _ ≤ |C1| + 1 := by linarith
  exact ⟨hconv, Partials19b.cor_verify_info (P.model K x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0) (fun _ _ => rfl) hΔ'pos hconv hdiag hΓ
    (C := |C1| + 1) (by positivity) hJ' trivial⟩

/-- Under the information part of `thm:gdperiodic`, the model norming `Δₙ = diag(Iₙ)^{-1/2}` and
`Δ_h = diag(Ĩ_h)^{-1/2}` agree to first order: eventually `Δ_{n,a} ≥ Δ_{h,a}/2` for every `a`. -/
lemma ratio_norming_ge (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ n a, 0 < It n a a)
    (hc : ∀ a, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a a * It n a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ a, It n a a ^ (-(1 : ℝ) / 2) / 2 ≤ P.Δn K x hx n a := by
  refine eventually_all.2 fun a => ?_
  filter_upwards [(hc a).eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4))]
    with n hn
  obtain ⟨h0, h4⟩ := hn
  set D' := It n a a ^ (-(1 : ℝ) / 2) with hD'
  have hD0 : 0 < D' := rpow_pos_of_pos (hpos n a) _
  set I := P.Iθ K x hx n a a
  have hI : 0 < I := by
    by_contra hneg; push Not at hneg
    have : D' * I * D' ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hD0.le hneg
      nlinarith
    linarith
  have hsq : √(D' * I * D') = D' * √I := by
    rw [show D' * I * D' = D' ^ 2 * I by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hD0.le]
  have hs2 : √(D' * I * D') < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt h0.le h4
  have hsI : 0 < √I := Real.sqrt_pos.2 hI
  show D' / 2 ≤ 1 / √I
  rw [hsq] at hs2
  rw [div_le_div_iff₀ (by norm_num) hsI]
  nlinarith

/-- **`cor:verify`(b), `ass:ident`** (proof of `cor:verify`(b), `supp/part1.tex` l.422-424): with the Gaussian atoms
(`trG`, `klG`, `klM'`) and `Θ ⊆ U`, under the information part of `thm:gdperiodic` (`hper`) with
`Δ_hĨ_hΔ_h → Γ^per` (`hW`, unit diagonal), the bound of its proof
`tr(ΠR_ϑΠR_ϑ) ≥ c|Δ_h⁻¹(ϑ-ϑ₀)|² - C` on `Uₙ` (`hID`; `ϑ - ϑ₀ = Δₙu`, so `Δ_h⁻¹(ϑ-ϑ₀) = (Δ_{n,a}/Δ_{h,a} u_a)_a`)
gives, with `lem:kl-main`(a), Assumption `ass:ident` (`HK`). -/
theorem cor_verify_b_ident [Nontrivial E] (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hpos : ∀ n a, 0 < It n a a)
    (hper : GdPeriodicInfoConcl (P.Iθ K x hx) It)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b)))
    (hID : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ n,
        c₁ * ‖fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 - C₁ ≤ P.trG K x hx n u) :
    HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
      (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  have hdiag : ∀ a, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * P.Iθ K x hx n a a * It n a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 1) := by
    intro a
    have h1 : Γ a a = 1 :=
      tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (rpow_half_mul_self_mul (hpos n a)).symm))
    have := (hper a a).add (hW a a)
    rw [zero_add, h1] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    ring
  have hr := P.ratio_norming_ge K x hx It hpos hdiag
  obtain ⟨c', hc', hkl⟩ := quident_klLower_model P hx (Dset := Dset) (O := O) hΘU
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hID
  refine ⟨c' * c₁ / 4, c' * C₁, by positivity, ?_⟩
  filter_upwards [hkl, hB, hr] with n hk hb hrn u hu
  set v : Fin q → ℝ := fun a => P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) * u a
  have hv : ‖u‖ ≤ 2 * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hD0 : 0 < It n a a ^ (-(1 : ℝ) / 2) := rpow_pos_of_pos (hpos n a) _
    have hra : 1 / 2 ≤ P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2) := by
      rw [le_div_iff₀ hD0]; linarith [hrn a]
    have hva : ‖v a‖ ≤ ‖v‖ := norm_le_pi_norm v a
    simp only [v, Real.norm_eq_abs, abs_mul] at hva ⊢
    rw [abs_of_pos (by linarith : (0 : ℝ) < P.Δn K x hx n a / It n a a ^ (-(1 : ℝ) / 2))] at hva
    nlinarith [abs_nonneg (u a)]
  have hv2 : ‖u‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
  obtain ⟨hk1, hk2⟩ := hk u hu
  have hbu := hb u hu
  have key : c' * c₁ / 4 * ‖u‖ ^ 2 - c' * C₁ ≤ c' * P.trG K x hx n u := by
    have h1 := mul_le_mul_of_nonneg_left hbu hc'.le
    have h2 := mul_le_mul_of_nonneg_left hv2 (mul_pos hc' hc₁).le
    linear_combination h1 + (1 / 4 : ℝ) * h2
  exact ⟨key.trans hk1, key.trans hk2⟩

end MLEJets.Bridge.P1ScoreFamily
