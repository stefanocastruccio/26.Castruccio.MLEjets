import MLEJets.Bridge.P3InfoS
import GaussianLean.Traces.SpecCovLinear

/-!
# `thm:infoS`: `I_h = A_hᵀI_h^{raw}A_h`

Paper: `supp/part3.tex`, Section `sec:unknown` (paragraph before `thm:infoS`: `I_h` is the Fisher information of the
grid data at `ϑ^c_0` in the centred parametrisation, `I_h = A_hᵀI_h^{raw}A_h`, `A_h = ∂ϑ/∂ϑ^c`).

* `centA h`: the matrix of `A_h` (column `a` = coordinates of `A_he_a`, indexing `jetOf`);
* `rawScore`, `rawDSig`: the folded raw scores `(e^{L(ϑ₀)}∂_kL(ϑ₀))_h` and `∂_kΣ = Σ[(f∂_kL)_h·1_{C_h}]`
  (`k ∈ {τ, θ_1, …, θ_p, β}`), `rawInfo`: `I^{raw}_{kl} = ½tr(Σ⁻¹∂_kΣΣ⁻¹∂_lΣ)`;
* `centModel_dSig_eq`: `∂_aΣ^c = ∑_k (A_h)_{ka}∂_kΣ` (chain rule, linearity of folding and of `Σ[·]`);
* `centModel_Info_eq`: **`I_h = A_hᵀI_h^{raw}A_h`** for the information `Info` of the centred model.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `jetOf` as a linear map. -/
noncomputable def jetOfL : P3Vec (p + 2) →ₗ[ℝ] Jet p where
  toFun := jetOf
  map_add' v w := by simpa using jetOf_add_smul v w 1
  map_smul' t w := by
    have h0 : jetOf (0 : P3Vec (p + 2)) = 0 := by simp only [jetOf]; ext <;> simp
    simpa [h0] using jetOf_add_smul 0 w t

lemma jet_eq_sum (x : Jet p) :
    x = ∑ k, (ofJet x) k • jetOf (EuclideanSpace.single k (1 : ℝ) : P3Vec (p + 2)) := by
  have e : ofJet x = ∑ k, (ofJet x) k • (EuclideanSpace.single k (1 : ℝ) : P3Vec (p + 2)) := by
    ext i; simp [Pi.single_apply, mul_ite]
  conv_lhs => rw [← jetOf_ofJet x, e]
  exact map_sum (jetOfL (p := p)) _ _ |>.trans (by simp [jetOfL])

/-- The matrix of `A_h = ∂ϑ/∂ϑ^c`. -/
noncomputable def centA (h : ℝ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  Matrix.of fun k a => ofJet (centLin h (EuclideanSpace.single a (1 : ℝ))) k

lemma centLin_one (v : P3Vec (p + 2)) : centLin 1 v = jetOf v := by
  simp [centLin]

/-- The chain rule for the log-scores: `∂_{A_he_a}L = ∑_k (A_h)_{ka}∂_kL`. -/
lemma pd_centLin_eq_sum {L : Jet p → (Fin d → ℝ) → ℝ} {x : Jet p} {ω : Fin d → ℝ}
    (hd : DifferentiableAt ℝ (fun y => L y ω) x) (h : ℝ) (a : Fin (p + 2)) :
    pd L x (centLin h (EuclideanSpace.single a 1)) ω =
      ∑ k, centA h k a * pd L x (jetOf (EuclideanSpace.single k (1 : ℝ) : P3Vec (p + 2))) ω := by
  simp only [pd_eq_fderiv hd]
  conv_lhs => rw [jet_eq_sum (centLin h (EuclideanSpace.single a 1))]
  simp [map_sum, map_smul, centA]

lemma continuous_pd_x0 {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (w : Jet p) : Continuous (fun ω => pd L x₀ w ω) := by
  have e : (fun ω => pd L x₀ w ω) = fun ω => w.1 * pd L x₀ eTau ω + ∑ j, w.2.1 j * pd L x₀ (eTh j) ω +
      w.2.2 * pd L x₀ eBe ω := funext fun ω =>
    pd_eq_comb (((hF.smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)) w
  obtain ⟨-, r1, r2, r3⟩ := hF.regular
  rw [e]
  exact ((continuous_const.mul r1.continuous).add (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (r2 j).continuous)).add (continuous_const.mul r3.continuous)

/-- The raw score densities `e^{L(ϑ₀)}∂_kL(ϑ₀)`. -/
noncomputable def rawScore (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (k : Fin (p + 2)) (η : Fin d → ℝ) : ℝ :=
  Real.exp (L x₀ η) * pd L x₀ (jetOf (EuclideanSpace.single k (1 : ℝ) : P3Vec (p + 2))) η

/-- Power bounds for the raw score densities (from the centred model at `h = 1`, where `A_1 = I`). -/
lemma rawScore_bound {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ B s : ℝ, (d : ℝ) < s ∧ ∀ k η, |rawScore L x₀ k η| ≤ B * (1 + ‖η‖) ^ (-s) := by
  set M := centModel (r := 0) hE hF hU hUc hx₀ hLS (fun _ => 0) 0 (fun _ _ => 1) none (fun _ => 1)
    (fun _ => Fin.elim0) (fun _ _ => one_pos) (fun _ => one_pos) (fun _ => le_rfl)
    (fun _ => Function.injective_of_subsingleton _)
  refine ⟨M.B 0, M.s 0, M.s_gt 0, fun k η => ?_⟩
  have := M.dhi 0 M.ϑ0 (M.mem0 0) k η
  have e : M.dθ 0 M.ϑ0 k η = rawScore L x₀ k η := by
    show Real.exp (L (cent x₀.2.2 1 (ofJet x₀)) η) *
      pd L (cent x₀.2.2 1 (ofJet x₀)) (centLin 1 (EuclideanSpace.single k 1)) η = _
    rw [cent_ofJet, centLin_one]; rfl
  rwa [e] at this

lemma continuous_rawScore {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (k : Fin (p + 2)) : Continuous (rawScore L x₀ k) :=
  (hF.regular.1.continuous.rexp).mul (continuous_pd_x0 hF hU hx₀ _)

/-- Folding is linear on power-bounded densities. -/
lemma foldSum_finsetSum {ι : Type*} (s : Finset ι) {h : ℝ} (c : ι → ℝ) (g : ι → (Fin d → ℝ) → ℝ)
    (hg : ∀ i ∈ s, ∀ ω, Summable fun q : Fin d → ℤ => g i (ω + (2 * π / h) • intVec q)) (ω : Fin d → ℝ) :
    foldSum h (fun η => ∑ i ∈ s, c i * g i η) ω = ∑ i ∈ s, c i * foldSum h (g i) ω := by
  unfold foldSum
  rw [Summable.tsum_finsetSum fun i hi => (hg i hi ω).mul_left (c i)]
  exact Finset.sum_congr rfl fun i _ => tsum_mul_left

/-- The raw derivative matrices `∂_kΣ = Σ[(e^{L(ϑ₀)}∂_kL(ϑ₀))_h·1_{C_h}]`. -/
noncomputable def rawDSig {N : ℕ} (x : Fin N → E) (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℝ)
    (k : Fin (p + 2)) : Matrix (Fin N) (Fin N) ℝ :=
  specCov volume x ((Ch h : Set E).indicator (foldE h (rawScore L x₀ k)))

section chain

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **Chain rule for the covariance derivatives**: `∂_aΣ^c = ∑_k (A_h)_{ka}∂_kΣ`. -/
theorem centModel_dSig_eq (n : ℕ) (a : Fin (p + 2)) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.dSig n η0 a =
      ∑ k, centA (h n) k a • rawDSig ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.x n)
        L x₀ (h n) k := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨B, s, hs, hB⟩ := rawScore_bound hE hF hU hUc hx₀ hLS
  have hsum : ∀ k ω, Summable fun q : Fin d → ℤ => rawScore L x₀ k (ω + (2 * π / h n) • intVec q) := by
    intro k ω
    refine summable_abs_iff.1 (summable_fold_of_le (hh n) hs (g := fun η => |rawScore L x₀ k η|)
      (fun η => abs_nonneg _) (hB k) ω)
  have hpt : ∀ ω : E, (Ch (h n) : Set E).indicator (M.toFoldCov.dF n η0 a) ω =
      ∑ k, centA (h n) k a * (Ch (h n) : Set E).indicator (foldE (h n) (rawScore L x₀ k)) ω := by
    intro ω
    rw [centModel_dF]
    by_cases hω : ω ∈ (Ch (h n) : Set E)
    · simp only [Set.indicator_of_mem hω, foldE]
      rw [← foldSum_finsetSum _ _ _ fun k _ => hsum k]
      congr 1; funext η
      rw [pd_centLin_eq_sum (((hF.smooth η).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold rawScore; ring
    · simp [Set.indicator_of_notMem hω]
  have hint : ∀ k, Integrable ((Ch (h n) : Set E).indicator (foldE (h n) (rawScore L x₀ k))) := by
    intro k
    refine (integrable_indicator_iff (measurableSet_Ch _)).2 ?_
    refine Measure.integrableOn_of_bounded (M := B * foldOneConst 1 s d) (volume_Ch_ne_top _)
      (P3FoldModelN.foldE_meas (continuous_rawScore hF hU hx₀ k).measurable _).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) ((hB k 0).trans (by simp))
    exact (abs_foldSum_le hs (hh n) (hB k) _).trans
      (mul_le_mul_of_nonneg_left (foldSum_wpow_le hs (hh n) (hh1 n) _) hB0)
  show specCov volume _ ((Ch (h n) : Set E).indicator (M.toFoldCov.dF n η0 a)) = _
  rw [show (Ch (h n) : Set E).indicator (M.toFoldCov.dF n η0 a) = fun ω => ∑ k, centA (h n) k a *
      (Ch (h n) : Set E).indicator (foldE (h n) (rawScore L x₀ k)) ω from funext hpt]
  exact specCov_finsetSum _ _ _ _ fun k _ => hint k

/-- The raw information `I^{raw}_{kl} = ½tr(Σ⁻¹∂_kΣΣ⁻¹∂_lΣ)` at the truth. -/
noncomputable def rawInfo (n : ℕ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  let D := (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov
  Matrix.of fun k l => ((D.Sig n 0 η0)⁻¹ * rawDSig (D.x n) L x₀ (h n) k *
    (D.Sig n 0 η0)⁻¹ * rawDSig (D.x n) L x₀ (h n) l).trace / 2

/-- **`I_h = A_hᵀI_h^{raw}A_h`**: the Fisher information of the grid data in the centred coordinates (`Info` of the
centred model, any `P3Atoms`) is the raw information transformed by `A_h = ∂ϑ/∂ϑ^c`. -/
theorem centModel_Info_eq (Aₜ : P3Atoms (p + 2) r
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.N) (n : ℕ) :
    let Mo := (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel Aₜ
    Mo.Info n 0 Mo.η0 = (centA (h n))ᵀ * rawInfo hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n *
      centA (h n) := by
  intro Mo
  set D := (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData
  ext a b
  show D.infoU n 0 η0 a b / (D.Δ n a * D.Δ n b) = _
  have ha := (D.Δ_pos n a).ne'
  have hb := (D.Δ_pos n b).ne'
  rw [D.infoU_zero]
  have e : ((D.Sig n 0 η0)⁻¹ * (D.Δ n a • D.dSig n η0 a) * (D.Sig n 0 η0)⁻¹ * (D.Δ n b • D.dSig n η0 b)).trace / 2 /
      (D.Δ n a * D.Δ n b) = ((D.Sig n 0 η0)⁻¹ * D.dSig n η0 a * (D.Sig n 0 η0)⁻¹ * D.dSig n η0 b).trace / 2 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    field_simp
  rw [e]
  exact trace_info_finsetSum (D.Sig n 0 η0)⁻¹ _ _ (fun a => D.dSig n η0 a)
    (fun a => centModel_dSig_eq hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n a) a b

end chain

/-- **`thm:infoS` in the paper's form** `Δ_h(A_hᵀI_h^{raw}A_h - J_h)Δ_h → 0`, `Δ_h = diag(J_h)^{-1/2}`, under
Assumptions E, F, the first part of G, the log-scale structure and the setting (see `P3_thm_infoS'`). -/
theorem P3_thm_infoS_raw {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      ((centA (h n))ᵀ * rawInfo hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
          (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm n * centA (h n) -
        p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
  let Aₜ : P3Atoms (p + 2) r M.toFoldCov.toCovData.N :=
    ⟨fun _ _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ => True,
      fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True,
      fun _ _ _ => True, fun _ => True⟩
  have := P3_thm_infoS' hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG Aₜ
  refine this.congr fun n => ?_
  rw [centModel_Info_eq hE hF hU hUc hx₀ hLS N η0 _ noise h m _ hh hh1 hm Aₜ n]
  rfl

end MLEJets.Bridge
