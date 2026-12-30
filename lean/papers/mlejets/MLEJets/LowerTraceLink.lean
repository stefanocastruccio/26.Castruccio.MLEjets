import MLEJets.LowerHilbert
import MLEJets.Bridge.P1L2Lik
import GaussianLean.Traces.SubdesignMono
import GaussianLean.Traces.SpecCovLinear

/-!
# `gd-thm:lower`: the trace link on the concrete Gaussian information of an arbitrary design

For the Part 1 covariance data on an arbitrary design (`P1CovData`, `Σₙ = specCov(f₀)`, `Σ'ₐ = specCov(∂ₐr·f₀)`)
and the concrete information `Iₙ = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)` (`(C.toCovData …).info n η₀`):

* `P1CovData.sub`: the sub-design `T' = {x_{n,e_n(i)}}` (same family); `sub_inj`;
* `dSigE_comb`: `∑ v_a Σ'ₐ = specCov(s_v f₀)`, `s_v = ∂r(·)v`;
* `quad_info_eq_trace`: `vᵀIₙv = ½tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v)`;
* `quad_info_nonneg`: `0 ≤ vᵀIₙv`;
* `quad_info_sub_le`: **`vᵀI_{T'}v ≤ vᵀI_{T_n}v`** (a sub-design has less information; `trace_info_submatrix_le`);
* `quad_info_eq_hs`: **`vᵀI_Tv = ½tr(ΠS_vΠS_v) = ½‖ΠS_vΠ‖²_HS`** in the `L²(f₀dω)` representation `csBasis`
  (`l2Mat_csBasis`, `Σ⁻¹ = W⁻ᵀW⁻¹`);
* `SubHSLowerHyp`: the test-vector lower bound (`lem:tv-sum`(d) on Construction 2, `gd-lem:close`, `gd-lem:lpr`)
  for `½‖Π'S_vΠ'‖²_HS` on a sub-design; `traceLinkHyp_of_sub`: it gives `TraceLinkHyp` for the concrete information;
* `gd_thm_lower_of_boundary`: `gd-thm:lower` from `BoundaryScoreAss` (via `lowerStepInputs_of_boundary`), the
  design inputs and `TraceLinkHyp` for every `(m, j, η, R)` (the `hsteps` wiring); `gd_thm_lower_P1`: the same
  for the concrete information with `SubHSLowerHyp` on sub-designs.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1CovData

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.L2CosSin GaussianLean.L2Compression

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (C : P1CovData q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The sub-design** `T' = {x_{n,e_n(i)}}` with the same family of spectral densities. -/
def sub (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) : P1CovData q N d :=
  { C with K := k, x := fun n => C.x n ∘ e n }

lemma sub_pos {k : ℕ → ℕ} {e : ∀ n, Fin (k n) → Fin (C.K n)} (hpos : ∀ n u η ω, 0 < C.F n u η ω) :
    ∀ n u η ω, 0 < (C.sub k e).F n u η ω := hpos

lemma sub_inj {k : ℕ → ℕ} {e : ∀ n, Fin (k n) → Fin (C.K n)} (hx : ∀ n, Function.Injective (C.x n))
    (he : ∀ n, Function.Injective (e n)) : ∀ n, Function.Injective ((C.sub k e).x n) :=
  fun n => (hx n).comp (he n)

/-- `s_v(ω) = ∂r_{0,η}(ω)v`. -/
def sv (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ) (η : N) (v : Fin q → ℝ) (ω : E) : ℝ :=
  DrE n 0 η ω v

lemma sv_eq_sum (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ) (η : N) (v : Fin q → ℝ)
    (ω : E) : sv DrE n η v ω = ∑ a, v a * DrE n 0 η ω (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [sv, hv]
  simp [map_sum, map_smul]

variable {C}

/-- `∑ v_a Σ'ₐ = specCov(s_v f₀)`. -/
lemma dSigE_comb {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (n : ℕ) (η : N)
    (v : Fin q → ℝ) :
    ∑ a, v a • C.dSigE DrE n η a = specCov volume (C.x n) (fun ω => sv DrE n η v ω * C.f0 ω) := by
  simp only [dSigE]
  rw [← specCov_finsetSum _ _ _ _ (fun a _ => hdri n η a)]
  congr 1; funext ω
  rw [sv_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **The quadratic form of the information**: `vᵀIₙv = ½tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v)`, `Σ = specCov(f₀)`,
`Σ'_v = specCov(s_v f₀)`. -/
theorem quad_info_eq_trace (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (n : ℕ) (v : Fin q → ℝ) :
    v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v) =
      ((specCov volume (C.x n) C.f0)⁻¹ * specCov volume (C.x n) (fun ω => sv DrE n C.η0 v ω * C.f0 ω) *
        (specCov volume (C.x n) C.f0)⁻¹ * specCov volume (C.x n) (fun ω => sv DrE n C.η0 v ω * C.f0 ω)).trace / 2 := by
  change v ⬝ᵥ ((Matrix.of fun a b => ((C.Sig n 0 C.η0)⁻¹ * C.dSigE DrE n C.η0 a * (C.Sig n 0 C.η0)⁻¹ *
    C.dSigE DrE n C.η0 b).trace / 2) *ᵥ v) = _
  rw [quad_info_eq, dSigE_comb hdri, Sig, C.F_zero n]

lemma Sig0_posDef (hx : ∀ n, Function.Injective (C.x n)) (n : ℕ) : (specCov volume (C.x n) C.f0).PosDef :=
  specCov_posDef (hx n) C.f0_int C.f0_pos

/-- **The information is positive semidefinite**: `0 ≤ vᵀIₙv`. -/
theorem quad_info_nonneg (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (n : ℕ) (v : Fin q → ℝ) :
    0 ≤ v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v) := by
  rw [quad_info_eq_trace hx hpos hdri]
  exact div_nonneg (trace_inv_mul_inv_self_nonneg _ _ (Sig0_posDef hx n) (specCov_symm _ _)) (by norm_num)

/-- **A sub-design has less information**: `vᵀI_{T'}v ≤ vᵀI_{T_n}v`. -/
theorem quad_info_sub_le (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {k : ℕ → ℕ} {e : ∀ n, Fin (k n) → Fin (C.K n)} (he : ∀ n, Function.Injective (e n)) (n : ℕ)
    (v : Fin q → ℝ) :
    v ⬝ᵥ (((C.sub k e).toCovData (C.sub_inj hx he) (C.sub_pos hpos) DrE).info n C.η0 *ᵥ v) ≤
      v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v) := by
  have h1 := quad_info_eq_trace (C := C.sub k e) (C.sub_inj hx he) (C.sub_pos hpos) (DrE := DrE) hdri n v
  refine (le_of_eq h1).trans ?_
  rw [quad_info_eq_trace hx hpos hdri]
  change ((specCov volume (C.x n ∘ e n) C.f0)⁻¹ *
      specCov volume (C.x n ∘ e n) (fun ω => sv DrE n C.η0 v ω * C.f0 ω) *
      (specCov volume (C.x n ∘ e n) C.f0)⁻¹ *
      specCov volume (C.x n ∘ e n) (fun ω => sv DrE n C.η0 v ω * C.f0 ω)).trace / 2 ≤ _
  rw [specCov_comp, specCov_comp]
  exact div_le_div_of_nonneg_right
    (trace_info_submatrix_le _ _ (Sig0_posDef hx n) (specCov_symm _ _) (e n) (he n)) (by norm_num)

/-- `tr(G⁻¹BG⁻¹B)/2 = ½∑ᵢₗ M_{il}²` for `G⁻¹ = W⁻ᵀW⁻¹`, `M = W⁻¹BW⁻ᵀ` symmetric. -/
lemma trace_whiten_sq {k : ℕ} (Gi Wi B Mt : Matrix (Fin k) (Fin k) ℝ) (hG : Gi = Wiᵀ * Wi)
    (hM : Mt = Wi * B * Wiᵀ) (hMt : Mtᵀ = Mt) :
    (Gi * B * Gi * B).trace / 2 = (1 / 2) * ∑ i, ∑ l, Mt i l ^ 2 := by
  have htr : (Gi * B * Gi * B).trace = (Mt * Mt).trace := by
    rw [hG, hM]
    have : Wiᵀ * Wi * B * (Wiᵀ * Wi) * B = Wiᵀ * (Wi * B * Wiᵀ * Wi * B) := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hs : (Mt * Mt).trace = ∑ i, ∑ l, Mt i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have : Mt l i = Mt i l := by rw [← Matrix.transpose_apply Mt i l, hMt]
    rw [this]; ring
  rw [htr, hs]; ring

/-- **The `L²` representation of the information**: `vᵀIₙv = ½tr(ΠS_vΠS_v) = ½∑ᵢₗ(ΠS_vΠ)ᵢₗ²` in the
coordinates `csBasis f₀ xₙ W⁻¹` of `L²(f₀dω)` (any whitening `WWᵀ = Σₙ`). -/
theorem quad_info_eq_hs (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) (Wh : C.Whitening) (n : ℕ)
    (v : Fin q → ℝ) :
    v ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ v) =
      (1 / 2) * ∑ i, ∑ l, l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹)
        (fun p => sv DrE n C.η0 v p.1) i l ^ 2 := by
  rw [quad_info_eq_trace hx hpos hdri]
  set B := specCov volume (C.x n) (fun ω => sv DrE n C.η0 v ω * C.f0 ω)
  set Wi := (Wh.W n)⁻¹
  have hsm : Measurable (sv DrE n C.η0 v) := by
    have : sv DrE n C.η0 v = fun ω => ∑ a, v a * DrE n 0 C.η0 ω (Pi.single a 1) :=
      funext (sv_eq_sum DrE n C.η0 v)
    rw [this]
    exact Finset.measurable_sum _ fun a _ => (hdrm n C.η0 a).const_mul _
  have hsi : Integrable fun ω => sv DrE n C.η0 v ω * C.f0 ω := by
    have : (fun ω => sv DrE n C.η0 v ω * C.f0 ω) =
        fun ω => ∑ a, v a * (DrE n 0 C.η0 ω (Pi.single a 1) * C.f0 ω) := by
      funext ω; rw [sv_eq_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun a _ => (hdri n C.η0 a).const_mul _
  have hM : l2Mat (csMeas volume) (csBasis C.f0 (C.x n) Wi) (fun p => sv DrE n C.η0 v p.1) = Wi * B * Wiᵀ :=
    l2Mat_csBasis (fun ω => (C.f0_pos ω).le) C.f0_meas hsm.aestronglyMeasurable hsi (C.x n) Wi
  have hGinv : (specCov volume (C.x n) C.f0)⁻¹ = Wiᵀ * Wi := by
    rw [← Wh.eq_f0 n, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  exact trace_whiten_sq _ _ _ _ hGinv hM (l2Mat_transpose _ _)

end MLEJets.Bridge.P1CovData

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.L2CosSin
  GaussianLean.L2Compression MLEJets.Bridge

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **The test-vector lower bound on a sub-design** (`gd-thm:lower` Step 1 after the reduction to `T'`:
`lem:tv-sum`(d) for Construction 2 on the separated subset `T'` with the weights of `gd-lem:lpr`, `gd-lem:close`,
`kappaU_cell_asymp`): eventually, for every `v` with `v_J = 1`,
`X_j(1−a'−o_T){(1−η)(∫_{ρ≤|ω|≤K}s_v² − E_lat) − η⁻¹E_diag} ≤ ½‖Π'S_vΠ'‖²_HS`, with `Π'S_vΠ'` the compression of
`s_v = ∂r(·)v` in the `L²(f₀dω)` coordinates of the sub-design `T' = C.sub k e` (whitening `Wh'`). -/
def SubHSLowerHyp (C : P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (Cc Cd C₀ r R τ a' Xj η : ℝ)
    (K ρ ε' : ℕ → ℝ) : Prop :=
  ∃ oT : ℕ → ℝ, Tendsto oT atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
    Xj * (1 - a' - oT n) * ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
        (∑ b, v b * s b ω) ^ 2) -
      ElatC d Cc r (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) -
      η⁻¹ * EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)) ≤
      (1 / 2) * ∑ i, ∑ l, l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
        (fun p => P1CovData.sv DrE n C.η0 v p.1) i l ^ 2

/-- **The trace link for the concrete information**: the test-vector bound on a sub-design `T'`
(`SubHSLowerHyp`), `vᵀI_{T'}v = ½‖Π'S_vΠ'‖²_HS` (`quad_info_eq_hs`) and `I_{T'} ⪯ I_{T_n}` (`quad_info_sub_le`)
give `TraceLinkHyp` for `Iₙ = (C.toCovData …).info n η₀`. -/
theorem traceLinkHyp_of_sub (C : P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {k : ℕ → ℕ} {e : ∀ n, Fin (k n) → Fin (C.K n)} (he : ∀ n, Function.Injective (e n))
    (Wh' : (C.sub k e).Whitening) (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ)
    (Cc Cd C₀ r R τ a' Xj η : ℝ) (K ρ ε' : ℕ → ℝ)
    (hT : SubHSLowerHyp C k e Wh' DrE J s γ Cc Cd C₀ r R τ a' Xj η K ρ ε') :
    TraceLinkHyp (fun n => (C.toCovData hx hpos DrE).info n C.η0) J s γ Cc Cd C₀ r R τ a' Xj η K ρ ε' := by
  obtain ⟨oT, hoT, hn⟩ := hT
  refine ⟨oT, hoT, ?_⟩
  filter_upwards [hn] with n hn v hv
  have hs := P1CovData.quad_info_eq_hs (C := C.sub k e) (C.sub_inj hx he) (C.sub_pos hpos) (DrE := DrE)
    hdrm hdri Wh' n v
  have hm := P1CovData.quad_info_sub_le hx hpos hdri he n v
  exact (hn v hv).trans ((le_of_eq hs.symm).trans hm)

/-- **`gd-thm:lower` from `ass:boundary` and the trace link** (the `hsteps` wiring of `gd_thm_lower` through
`lowerStepInputs_of_boundary`, `H = L²(ℝ^d)`, `A' = A·d|B₁|`, `q_c = q`, `C_R = C'R²·2d|B₁|`,
`C_τ = C'max(2Vd, c_b⁻¹)`): if for every `m, j, η ∈ (0,1], R ≥ 1` there are the design inputs
(`K = h^{-(1-a_m)}`, `log(1/h) ≥ (1/d − o)log n`, `ρ → ∞`, `log ρ = o(log n)`, `ε' → 0`) and the trace link
`TraceLinkHyp` (with `τ = τ(R)`, `X = X_j`, `a' = 0`), and `Iₙ ⪰ 0`, then for every `ε > 0`, eventually
`wᵀIₙw ≥ (1−ε)(X∞A|S^{d-1}|/d)log n` for all `w_J = 1`, and the efficient information is at least this. -/
theorem gd_thm_lower_of_boundary (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {C Cd C₀ : ℝ} (hC : 0 ≤ C)
    (hCd : 0 ≤ Cd) (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (hPSD : ∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : Tendsto τ atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (h K ρ ε' oh : ℕ → ℝ), 0 ≤ r ∧
      (∀ n, 0 < h n) ∧ (∀ n, K n = h n ^ (-(1 - a m))) ∧ Tendsto oh atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) ∧ (∀ n, 1 ≤ ρ n) ∧
      Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ TraceLinkHyp I J s γ C Cd C₀ r R (τ R) 0 (X j) η K ρ ε') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤ w ⬝ᵥ (I n *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤ GaussianLean.Skeleton.P2effInfo (I n) J := by
  obtain ⟨c₁, hc₁, C', hC', cb, hcb, hL⟩ := lowerStepInputs_of_boundary (C₀ := C₀) hd J hB hA hC hCd
  have hVd := Vd_pos hd
  refine gd_thm_lower I J (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (d := (d : ℝ))
    (A' := A * Vd d) (qc := q) (Cτ := C' * max (2 * Vd d) cb⁻¹)
    (CR := fun R => C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)))
    (by exact_mod_cast hd) (mul_pos hA hVd) hc₁ (Nat.cast_nonneg q)
    (mul_nonneg hC' ((by positivity : (0 : ℝ) ≤ 2 * Vd d).trans (le_max_left _ _))) hXinf ha hX hτ ?_
  intro m j η hη hη1 R hR
  obtain ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', htr⟩ := hin m j η hη hη1 R hR
  exact hL I (a m) 0 (X j) η R (τ R) r h K ρ ε' oh (ha1 m) (by norm_num) (hX0 j) hr hh hKh hoh hdes hρ1 hρ
    hρlog hε' hPSD htr

/-- **`gd-thm:lower` for the concrete Gaussian information of an arbitrary design** (`P1CovData`,
`Iₙ = ½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)`): from `ass:boundary`, the design inputs and, for every `(m, j, η, R)`, a sub-design
`T' = C.sub k e` with a whitening on which the test-vector bound `SubHSLowerHyp` holds. Positivity `Iₙ ⪰ 0` and
the reduction `I_{T'} ⪯ I_{T_n}`, `vᵀI_{T'}v = ½‖Π'S_vΠ'‖²_HS` are proved. -/
theorem gd_thm_lower_P1 (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℝ} (hC : 0 ≤ Cc)
    (hCd : 0 ≤ Cd) (C : P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : Tendsto τ atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (h K ρ ε' oh : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      0 ≤ r ∧ (∀ n, 0 < h n) ∧ (∀ n, K n = h n ^ (-(1 - a m))) ∧ Tendsto oh atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) ∧ (∀ n, 1 ≤ ρ n) ∧
      Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ SubHSLowerHyp C k e Wh' DrE J s γ Cc Cd C₀ r R (τ R) 0 (X j) η K ρ ε') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  refine gd_thm_lower_of_boundary (C₀ := C₀) hd J hB hA hC hCd (fun n => (C.toCovData hx hpos DrE).info n C.η0)
    (fun n v => P1CovData.quad_info_nonneg hx hpos hdri n v) hXinf ha ha1 hX hX0 hτ ?_
  intro m j η hη hη1 R hR
  obtain ⟨r, h, K, ρ, ε', oh, k, e, he, Wh', hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε', hT⟩ :=
    hin m j η hη hη1 R hR
  exact ⟨r, h, K, ρ, ε', oh, hr, hh, hKh, hoh, hdes, hρ1, hρ, hρlog, hε',
    traceLinkHyp_of_sub C hx hpos hdrm hdri he Wh' J s γ _ _ _ _ _ _ _ _ _ _ _ _ hT⟩

/-! ### `ass:design` -/

/-- The fill distance `h(K, T) = sup_{z∈K} min_i |z − y_i|` of the points `y` on `K`. -/
def fillDist (K : Set (EuclideanSpace ℝ (Fin d))) {k : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun z => ⨅ i, dist z (y i)) '' K)

/-- **`ass:design`**: for every compact `K ⊆ D°`, `h_n(K) = sup_{x∈K}min_{t∈T_n}|x − t| ≤ n^{-1/d+o(1)}`. -/
def AssDesign (D : Set (EuclideanSpace ℝ (Fin d))) {k : ℕ → ℕ} (x : ∀ n, Fin (k n) → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ interior D → ∃ oh : ℕ → ℝ, Tendsto oh atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, fillDist K (x n) ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n)

/-- `h ≤ n^{-1/d+o}` and `h > 0` give `log(1/h) ≥ (1/d − o)log n`. -/
lemma log_inv_ge_of_fill {h oh : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hf : ∀ᶠ n in atTop, h n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + oh n)) :
    ∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n) := by
  filter_upwards [hf, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have := Real.log_le_log (hh n) hn
  rw [Real.log_rpow hn0] at this
  have e : Real.log (1 / h n) = -Real.log (h n) := by rw [one_div, Real.log_inv]
  rw [e]
  linarith

/-- **`gd-thm:lower` for the concrete information under `ass:design`**: as `gd_thm_lower_P1`, with
`h = h_n(K₂)` the fill distance of the design on a compact `K₂ ⊆ D°` (positive), `K = h^{-(1-a_m)}`, and the
bound `log(1/h) ≥ (1/d − o)log n` derived from `AssDesign`. -/
theorem gd_thm_lower_P1_design (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) {Cc Cd C₀ : ℝ} (hC : 0 ≤ Cc)
    (hCd : 0 ≤ Cd) (C : P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {D K₂ : Set (EuclideanSpace ℝ (Fin d))} (hdes : AssDesign D C.x) (hK₂ : IsCompact K₂)
    (hK₂D : K₂ ⊆ interior D) (hh : ∀ n, 0 < fillDist K₂ (C.x n)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} {τ : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j) (hτ : Tendsto τ atTop (𝓝 0))
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (r : ℝ) (ρ ε' : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      0 ≤ r ∧ (∀ n, 1 ≤ ρ n) ∧ Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ SubHSLowerHyp C k e Wh' DrE J s γ Cc Cd C₀ r R (τ R) 0 (X j) η
        (fun n => fillDist K₂ (C.x n) ^ (-(1 - a m))) ρ ε') :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  obtain ⟨oh, hoh, hf⟩ := hdes K₂ hK₂ hK₂D
  refine gd_thm_lower_P1 (C₀ := C₀) hd J hB hA hC hCd C hx hpos hdrm hdri hXinf ha ha1 hX hX0 hτ ?_
  intro m j η hη hη1 R hR
  obtain ⟨r, ρ, ε', k, e, he, Wh', hr, hρ1, hρ, hρlog, hε', hT⟩ := hin m j η hη hη1 R hR
  exact ⟨r, fun n => fillDist K₂ (C.x n), _, ρ, ε', oh, k, e, he, Wh', hr, hh, fun _ => rfl, hoh,
    log_inv_ge_of_fill hh hf, hρ1, hρ, hρlog, hε', hT⟩

end MLEJets.Part1Lower
