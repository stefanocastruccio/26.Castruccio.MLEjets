import MLEJets.Bridge.NuisRatio_58a
import MLEJets.Bridge.OneStepUnknown_56a

/-!
# `lem:pc-nuis`: the folded `L²(C_h)` representation (58a)

`NuisSeq_58a`: a sequence of stages (`NuisStage_58a`) for the grid data at `h_n m_{n,j}`, with base densities
`f_{ϑ₀,η} = φ₀ η` not depending on `n`. `nuisRep_58a T η₁`: the paper's representation at the base point `(ϑ₀,η₁)`:
`L²` of `C_h` (times two points for cosine and sine), the whitened trigonometric basis, the ratio `r_{u,η} =
f_{ϑ(u),η,h}/f_{ϑ₀,η₁,h} - 1` for every `(u,η)` (no clipping), its actual derivatives in `u`, the envelopes
`M_a = C₁Δ_aaM^h_a` and the radius `dist(ω,Λ_h^*)` (`= |ω|_∞` on `C_h`).
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `K ⊆ H'` etc. are fixed; `n` is the stage. `dens`: `f_{ϑ,η}` is a spectral density of a real field (measurable, even). -/
structure NuisSeq_58a (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ) (S : ℕ → Set (Fin q → ℝ)) (H H' : Set (P3Vec r)) (η₀ : P3Vec r)
    (g : Fin q → ℝ) (k : Fin q → ℕ) (γ' : ℝ) (δ : ℕ → Fin q → ℝ) (A : ℝ) (φ₀ : P3Vec r → (Fin d → ℝ) → ℝ) (c C s : ℝ) : Prop where
  stage : ∀ n, NuisStage_58a (ℓ n) (S n) H H' η₀ g k γ' (δ n) A (h n)
  inj : ∀ n, Function.Injective (m n)
  zero_mem : ∀ n, 0 ∈ S n
  base : ∀ n, ∀ e ∈ H', ∀ ξ, Real.exp (ℓ n 0 e ξ) = φ₀ e ξ
  c_pos : 0 < c
  C_nonneg : 0 ≤ C
  s_gt : (d : ℝ) < s
  lo : ∀ ξ, c * (1 + ‖ξ‖) ^ (-s) ≤ φ₀ η₀ ξ
  hi : ∀ ξ, φ₀ η₀ ξ ≤ C * (1 + ‖ξ‖) ^ (-s)
  dens : ∀ n, ∀ u ∈ S n, ∀ e ∈ H', Measurable (fun ξ => Real.exp (ℓ n u e ξ)) ∧ ∀ ξ, Real.exp (ℓ n u e (-ξ)) = Real.exp (ℓ n u e ξ)

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
  {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {A : ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ} {c C s : ℝ}

namespace NuisSeq_58a

variable (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s)

include T

theorem base_near (n : ℕ) : NearBase_56a (φ₀ η₀) (fun ξ => Real.exp (ℓ n 0 η₀ ξ)) c C s 0 0 (h n) 0 := by
  have hb := fun ξ => T.base n η₀ (T.stage n).η0_mem' ξ
  have hp : ∀ ξ, 0 < φ₀ η₀ ξ := fun ξ => by rw [← hb ξ]; exact Real.exp_pos _
  refine ⟨(T.stage n).h_pos, (T.stage n).h_le, le_rfl, by simp, T.lo, T.hi, fun ξ => Real.exp_pos _, fun ξ => ?_⟩
  rw [hb ξ, div_self (hp ξ).ne']; simp

/-- `f_{ϑ₀,η}` decays, for every `η ∈ H'`. -/
theorem base_dec {e : P3Vec r} (he : e ∈ H') : Dec_58a (φ₀ e) := by
  have h1 := (T.stage 0).nearBase (T.zero_mem 0) he le_rfl (fun ξ => by
    rw [← T.base 0 η₀ (T.stage 0).η0_mem' ξ]; exact Real.exp_pos _) (T.base_near 0)
  obtain ⟨C', b, hb, hC⟩ := dec_of_near_58a T.c_pos T.C_nonneg h1 (by linarith [T.s_gt]) T.s_gt
  exact ⟨C', b, hb, fun ξ => by rw [← T.base 0 e he ξ]; exact hC ξ⟩

theorem foldDens {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ S n) {e : P3Vec r} (he : e ∈ H') (hd : Dec_58a (fun ξ => Real.exp (ℓ n u e ξ))) :
    FoldDens (h n) (fun ξ => Real.exp (ℓ n u e ξ)) := by
  obtain ⟨C', b, hb, hC⟩ := hd
  exact foldDens_of_upper_56a (fun ξ => (Real.exp_pos _).le) hC hb (T.dens n u hu e he).1 (T.dens n u hu e he).2
    (T.stage n).h_pos (T.stage n).h_le

theorem foldDens_base (n : ℕ) {e : P3Vec r} (he : e ∈ H') : FoldDens (h n) (φ₀ e) := by
  have h1 : (fun ξ => Real.exp (ℓ n 0 e ξ)) = φ₀ e := funext (T.base n e he)
  have h2 := T.foldDens (T.zero_mem n) he (by rw [h1]; exact T.base_dec he)
  rwa [h1] at h2

theorem fold_pos (n : ℕ) {e : P3Vec r} (he : e ∈ H') (ω : Fin d → ℝ) : 0 < foldSum (h n) (φ₀ e) ω :=
  (T.foldDens_base n he).summable ω |>.tsum_pos (fun i => (T.foldDens_base n he).nonneg _) 0
    (by rw [← T.base n e he]; exact Real.exp_pos _)

theorem foldE_meas {n : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : FoldDens (h n) f) : Measurable (foldE (d := d) (h n) f) :=
  (measurable_foldSum hf.measurable (h n)).comp (WithLp.measurable_ofLp _ _)

omit T in
/-- The grid points. -/
abbrev pts (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (n : ℕ) : Fin (N n) → E := fun j => h n • zE (m n j)

theorem posDef (n : ℕ) {e : P3Vec r} (he : e ∈ H') :
    (specCov (volume.restrict (Ch (h n))) (pts h m n) (foldE (h n) (φ₀ e))).PosDef := by
  have hfd := T.foldDens_base n he
  rw [← specCov_indicator_Ch, ← specCov_grid_fold (T.stage n).h_pos (m n) hfd]
  refine specCov_posDef (fun i j hij => ?_) ?_ (fun ω => ?_)
  · have h2 := smul_right_injective _ (T.stage n).h_pos.ne' hij
    refine T.inj n (funext fun l => ?_)
    have := congrArg (fun v : E => v l) h2
    simpa [zE] using this
  · exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hfd.integrable
  · show 0 < φ₀ e _
    rw [← T.base n e he]; exact Real.exp_pos _

/-- A factor `W` with `WWᵀ = Σ_h(ϑ₀,η₁)`. -/
def fac (n : ℕ) {e : P3Vec r} (he : e ∈ H') : Matrix (Fin (N n)) (Fin (N n)) ℝ := (exists_factor_of_posDef _ (T.posDef n he)).choose

theorem fac_unit (n : ℕ) {e : P3Vec r} (he : e ∈ H') : IsUnit (T.fac n he).det := (exists_factor_of_posDef _ (T.posDef n he)).choose_spec.1

theorem fac_mul (n : ℕ) {e : P3Vec r} (he : e ∈ H') :
    T.fac n he * (T.fac n he)ᵀ = specCov (volume.restrict (Ch (h n))) (pts h m n) (foldE (h n) (φ₀ e)) :=
  (exists_factor_of_posDef _ (T.posDef n he)).choose_spec.2

theorem fac_whiten (n : ℕ) {e : P3Vec r} (he : e ∈ H') :
    (T.fac n he)⁻¹ * specCov (volume.restrict (Ch (h n))) (pts h m n) (foldE (h n) (φ₀ e)) * ((T.fac n he)⁻¹)ᵀ = 1 := by
  rw [← T.fac_mul n he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (T.fac_unit n he), Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (T.fac_unit n he), Matrix.transpose_one]

/-- **The folded representation at the base point `(ϑ₀,η₁)`.** -/
def nuisRep_58a {η₁ : P3Vec r} (hη₁ : η₁ ∈ H') (C₁ : ℝ) : L2Rep q (P3Vec r) N (E × Fin 2) where
  ν n := csMeas (volume.restrict (Ch (h n)))
  φ n := csBasis (foldE (h n) (φ₀ η₁)) (pts h m n) (T.fac n hη₁)⁻¹
  ortho n := l2Ortho_csBasis (fun ω => (T.fold_pos n hη₁ _).le) (T.foldE_meas (T.foldDens_base n hη₁))
    (T.foldDens_base n hη₁).integrableOn_foldE _ _ (T.fac_whiten n hη₁)
  η₀ := η₁
  r n u η x := rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) u η
  r_zero n x := by
    show foldSum (h n) _ _ / _ - 1 = 0
    rw [show (fun ξ => Real.exp (ℓ n 0 η₁ ξ)) = φ₀ η₁ from funext (T.base n η₁ hη₁), div_self (T.fold_pos n hη₁ _).ne', sub_self]
  Dr n u η x := fderiv ℝ (fun v => rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) v η) u
  D2r n a u η x := fderiv ℝ (fun v => fderiv ℝ (fun v' =>
    rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) v' η) v (Pi.single a 1)) u
  M n a x := C₁ * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1))
  ρ := l2RhoD h

end NuisSeq_58a

end MLEJets.Bridge
