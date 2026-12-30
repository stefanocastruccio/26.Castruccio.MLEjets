import MLEJets.LowerTestVec
import MLEJets.GramTransfer
import GaussianLean.Matrices.RealGramPair
import MLEJets.LowerEnvSys

/-!
# `gd-thm:lower` Step 1 with complex Construction 2 test vectors (realification)

The paper's test vectors `U_k = 𝓜(χe^{-i⟨k,·⟩})` have complex coefficients and Gram matrix `G̃_{kl}` (complex), and
`lem:lower` is a statement on the complex Hilbert space `L²(f₀)`. The real `csBasis` coordinates of the design span
`ℝ^{T'}` represent only the Hermitian functions (real coefficients). The faithful real form uses the realification
`ℂ^{T'} ≅ ℝ^{T'} ⊕ ℝ^{T'}`, on which `M_v` acts as `M_v ⊕ M_v` (`realify`), the trace doubles, and the complex test
vector family `u_k` becomes the real family `u_k, i u_k` indexed by `𝒦 × Fin 2` with Gram matrix
`Re(conj(ι_a) ι_b G̃_{kl})` (`ι = (1, i)`). Each `k` then counts twice in the Riemann sum, which cancels the factor 2
of the trace. (The real-only family indexed by `𝒦` with Gram `Re G̃` loses this factor 2; the earlier `Constr2Hyp`,
asking for such a family inside `ℝ^{T'}`, is not what Construction 2 produces.)

* `lem_tv_sum_d_paper_unif_pair`: `lem:tv-sum`(d) for test vectors indexed by `𝒦 × Fin 2`;
* `hGt_pair_of_gram_op_asymp`: `gd-lem:taperc`(3) (`gram_op_asymp`) for the realified family;
* `Constr2HypC`: the Construction 2 data with complex vectors `u_k ∈ ℂ^{T'}`;
* **`subHSLowerHyp_of_constr2C`**, **`gd_thm_lower_P1_constr2C`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression
open scoped Classical

section Blocks

variable {ι γ β : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]

/-- The complexified block `M ⊕ 0`. -/
def cBlock (M : Matrix ι ι ℝ) : Matrix (ι ⊕ γ) (ι ⊕ γ) ℂ := (fromBlocks M 0 0 0).map (fun x : ℝ => (x : ℂ))

lemma cBlock_conjTranspose (M : Matrix ι ι ℝ) (hM : Mᵀ = M) : (cBlock (γ := γ) M)ᴴ = cBlock M := by
  have h : ∀ i j, M j i = M i j := fun i j => by rw [← transpose_apply M i j, hM]
  ext (i | i) (j | j) <;> simp [cBlock, conjTranspose_apply, h]

lemma realify_cBlock_transpose (M : Matrix ι ι ℝ) (hM : Mᵀ = M) :
    (realify (cBlock (γ := γ) M))ᵀ = realify (cBlock M) := by
  rw [← realify_conjTranspose, cBlock_conjTranspose M hM]

/-- `tr{1(g_p⊕0)1(g_p⊕0)} = 2tr(M²)` for `g_p = realify(M ⊕ 0)`. -/
lemma trace_realify_blockOne_sq (M : Matrix ι ι ℝ) :
    ((1 : Matrix (((ι ⊕ γ) ⊕ (ι ⊕ γ)) ⊕ β) (((ι ⊕ γ) ⊕ (ι ⊕ γ)) ⊕ β) ℝ) *
      fromBlocks (realify (cBlock (γ := γ) M)) 0 0 0 * 1 * fromBlocks (realify (cBlock (γ := γ) M)) 0 0 0).trace =
      2 * (M * M).trace := by
  simp only [Matrix.one_mul, Matrix.mul_one, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    trace_fromBlocks, trace_zero]
  rw [← realify_mul, trace_realify]
  have : cBlock (γ := γ) M * cBlock M = cBlock (M * M) := by
    simp only [cBlock]
    rw [show (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealHom from rfl, ← Matrix.map_mul]
    congr 1; simp [fromBlocks_multiply]
  rw [this]
  simp [cBlock, Matrix.trace, Complex.re_sum]

lemma star_inl_dot (u : ι → ℂ) (w : ι ⊕ γ → ℂ) :
    star (Sum.elim u (0 : γ → ℂ)) ⬝ᵥ w = star u ⬝ᵥ (fun i => w (Sum.inl i)) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- `rvec(ι_a(u,0)) · realify(M⊕0) rvec(ι_a(u,0)) = Re(u*Mu)`. -/
lemma rayleigh_realify_blockOne (M : Matrix ι ι ℝ) (u : ι → ℂ) (a : Fin 2) :
    rvec (unitTwo a • (Sum.elim u (0 : γ → ℂ))) ⬝ᵥ
        (realify (cBlock (γ := γ) M) *ᵥ rvec (unitTwo a • (Sum.elim u (0 : γ → ℂ)))) =
      (star u ⬝ᵥ (M.map (fun x : ℝ => (x : ℂ)) *ᵥ u)).re := by
  rw [realify_mulVec, rvec_dot, mulVec_smul, star_smul_dot_smul, star_unitTwo_mul_self, one_mul, star_inl_dot]
  congr 2
  funext i
  simp [cBlock, mulVec, dotProduct, Fintype.sum_sum_type]

lemma dot_realify_unit (u : ι → ℂ) (a : Fin 2) :
    rvec (unitTwo a • (Sum.elim u (0 : γ → ℂ))) ⬝ᵥ rvec (unitTwo a • (Sum.elim u (0 : γ → ℂ))) =
      (star u ⬝ᵥ u).re := by
  rw [rvec_dot, star_smul_dot_smul, star_unitTwo_mul_self, one_mul, star_inl_dot]
  rfl

end Blocks

end MLEJets.Part1Lower

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression
open scoped Classical

variable {d : ℕ}

/-- **`gd-lem:taperc`(3) for the realified family**: real vectors `ũ_{(k,a)}`, `k ∈ 𝒦`, `a ∈ Fin 2`, with Gram entries
`Re(conj(ι_a)ι_b G̃_{kl})` (the family `ũ_k, iũ_k` of the complex model vectors) have quadratic form bounded by
`L^dB²/∫χ² + η` once `𝒦 ⊂ {|k| ≥ ρ(η)}`. -/
theorem hGt_pair_of_gram_op_asymp {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η' > 0, ∃ ρ₀ : ℝ, ∀ (ρ Kb : ℝ), ρ₀ ≤ ρ → ∀ {α : Type} [Fintype α]
      (ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → α → ℝ),
      (∀ p p', ut p ⬝ᵥ ut p' =
        ((star (unitTwo p.2) * unitTwo p'.2) * TaperGrid.gramT f χ (lat L p.1.1) (lat L p'.1.1)).re) →
      ∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ, (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η') * ∑ p, c p ^ 2 := by
  intro η' hη'
  obtain ⟨ρ₀, hρ₀⟩ := TaperGrid.gram_op_asymp hf hii hχ hne c0 hL hsupp η' hη'
  refine ⟨ρ₀, fun ρ Kb hρ α _ ut hut c => ?_⟩
  have ha : 0 < 2 * Real.pi / L := by positivity
  refine real_quad_le_of_complex_pair ut (fun k l => TaperGrid.gramT f χ (lat L k.1) (lat L l.1)) hut
    (fun z => ?_) c
  have hS : ∀ n ∈ (annIdx d (2 * Real.pi / L) ρ Kb), ρ₀ ≤ ‖lat L n‖ := fun n hn => by
    rw [lat_eq_lcPt]; exact hρ.trans ((mem_annIdx ha n).1 hn).1
  let z' : (Fin d → ℤ) → ℂ := fun n => if h : n ∈ (annIdx d (2 * Real.pi / L) ρ Kb) then z ⟨n, h⟩ else 0
  have hz : ∀ k : ↥(annIdx d (2 * Real.pi / L) ρ Kb), z' k.1 = z k := fun k => by simp only [z', dite_eq_left k.2]
  have h := hρ₀ (annIdx d (2 * Real.pi / L) ρ Kb) hS B hB z'
  have e1 : ∑ k ∈ (annIdx d (2 * Real.pi / L) ρ Kb), ∑ l ∈ (annIdx d (2 * Real.pi / L) ρ Kb), (starRingEnd ℂ) (z' k) * z' l * TaperGrid.gramT f χ (lat L k) (lat L l) =
      ∑ k : ↥(annIdx d (2 * Real.pi / L) ρ Kb), ∑ l : ↥(annIdx d (2 * Real.pi / L) ρ Kb), (starRingEnd ℂ) (z k) * z l * TaperGrid.gramT f χ (lat L k.1) (lat L l.1) := by
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb) (fun k => ∑ l ∈ (annIdx d (2 * Real.pi / L) ρ Kb), (starRingEnd ℂ) (z' k) * z' l *
      TaperGrid.gramT f χ (lat L k) (lat L l))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb) (fun l => (starRingEnd ℂ) (z' k.1) * z' l *
      TaperGrid.gramT f χ (lat L k.1) (lat L l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hz, hz]
  have e2 : ∑ n ∈ (annIdx d (2 * Real.pi / L) ρ Kb), ‖z' n‖ ^ 2 = ∑ k : ↥(annIdx d (2 * Real.pi / L) ρ Kb), ‖z k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb) (fun n => ‖z' n‖ ^ 2)]
    exact Finset.sum_congr rfl fun k _ => by rw [hz]
  rw [e1, e2] at h
  exact h

/-- **`lem:tv-sum`(d) for test vectors indexed by `𝒦 × Fin 2`** (constants first): each `k ∈ 𝒦` carries two test
vectors (the realification `u_k, iu_k` of a complex test vector), both with Rayleigh quotient close to `c + g'(k)`.
The Riemann sum then counts `∫ (c+g')²` twice: `2κ_Uϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr{Π(g_p⊕0)Π(g_p⊕0)}`. -/
theorem lem_tv_sum_d_paper_unif_pair {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ), Pi * Pi = Pi → Piᵀ = Pi →
      ∀ (gp : Matrix α α ℝ), gpᵀ = gp → ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ)
        (u ut : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → α → ℝ)
        (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → β → ℝ) (εW εU γt : ℝ),
      (∀ k, 0 < r k) → (∀ k, r k ≤ 1) → (∀ k, u k ⬝ᵥ u k = 1) →
      (∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1) →
      (∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤ εW ^ 2 * ∑ k, c k ^ 2) →
      0 ≤ εW → 0 ≤ εU → 0 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / L) ρ Kb) × Fin 2 → ℝ,
        (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2) →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ Kb, dk k ≤ ε' * m k) →
      (∀ p, |u p ⬝ᵥ (gp *ᵥ u p) - (c + g' (lcPt d (2 * Real.pi / L) p.1.1))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) p.1.1) + dk (lcPt d (2 * Real.pi / L) p.1.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      2 * (kappaU εW εU γt * ((2 * Real.pi / L) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o)) ≤
        (Pi * Matrix.fromBlocks gp 0 0 0 * Pi * Matrix.fromBlocks gp 0 0 0).trace := by
  obtain ⟨Cb, hCb, hb⟩ := lem_tv_sum_b hf hχ hne ha Cs
  obtain ⟨Cc, hCc, hc⟩ := lem_tv_sum_c (d := d) Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun {α β} _ _ _ _ ρ Kb R hR hRρ hrρ hρ1 Pi hP hPt gp hgp r u ut w εW εU γt hr0 hr1 hu
    hU hV hW hεW hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hσ η hη0 hη1 => ?_⟩
  have hb2 : ∀ a : Fin 2, (2 * Real.pi / L) ^ d * ∑ k : ↥(annIdx d (2 * Real.pi / L) ρ Kb),
      (u (k, a) ⬝ᵥ (gp *ᵥ u (k, a)) - (c + g' (lcPt d (2 * Real.pi / L) k.1))) ^ 2 ≤
      EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o := by
    intro a
    have hb' := hb L ρ Kb R hL hR hRρ hrρ hρ1 c g' m o hmm hom henv
      (fun n => if h : n ∈ annIdx d (2 * Real.pi / L) ρ Kb then u (⟨n, h⟩, a) ⬝ᵥ (gp *ᵥ u (⟨n, h⟩, a)) else 0)
      dk ε' (fun n hn => by rw [dite_eq_left hn]; exact hσ (⟨n, hn⟩, a)) hdk
    rw [EdiagC]
    refine le_trans (le_of_eq ?_) hb'
    congr 1
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left k.2]
  have hc' := hc ρ Kb hrρ hρ1 c g' m o hgm hmm hom henv
  have hc2 : (∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) - ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o ≤
      (2 * Real.pi / L) ^ d * ∑ k : ↥(annIdx d (2 * Real.pi / L) ρ Kb),
        (c + g' (lcPt d (2 * Real.pi / L) k.1)) ^ 2 := by
    rw [ElatC, latN]
    refine le_trans hc' (le_of_eq ?_)
    congr 1
    exact (Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)
      fun n => (c + g' (lcPt d (2 * Real.pi / L) n)) ^ 2).symm
  have h := tv_sum_d Pi hP hPt gp hgp r u ut w εW εU γt hr0 hr1 hu hU hV hW hεW hεU hγt hGt hUt
    (fun p => c + g' (lcPt d (2 * Real.pi / L) p.1.1)) η hη0 hη1 ((2 * Real.pi / L) ^ d)
    (2 * ∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) (2 * ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o)
    (2 * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) (by positivity) ?_ ?_
  · refine le_trans (le_of_eq ?_) h
    ring
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two, mul_add]
    linarith [hb2 0, hb2 1]
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rw [Finset.sum_congr rfl fun k _ => (two_mul ((c + g' (lcPt d (2 * Real.pi / L) k.1)) ^ 2)).symm,
      ← Finset.mul_sum]
    linarith

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Construction 2 on the sub-design `T'`, complex form** (`gd-thm:lower` "Test vectors": `gd-lem:lpr`,
`gd-lem:close`, `lem:tv-close`(a); `sec:tv-lpr`): eventually in `n` there are complex unit vectors
`u_k ∈ ℂ^{T'}` (the coefficients, in the `csBasis` coordinates of `T' = C.sub k e` with whitening `Wh'`, of
`U_k = 𝓜(χe^{-i⟨k,·⟩})/‖·‖`), indexed by `𝒦 = (2π/L)ℤ^d ∩ {ρ ≤ |k| ≤ K}`, and complex model vectors
`ũ_k ∈ ℂ^{T'} ⊕ ℂ^{M'}` with Gram matrix `⟨ũ_k, ũ_l⟩ = G̃_{kl}` (the normalized taper Gram matrix of `f₀`,
`gramT`), with `‖∑c_k((u_k,0) − ũ_k)‖² ≤ ε_U²∑|c_k|²` for complex `c` (`ε_U = ‖U − Ũ‖_op`), and, for every `v` with
`v_J = 1`, `|⟨M_vu_k, u_k⟩ − s_v(k)| ≤ e_k(s_v) + ε'm(k)` (`d_k ≤ ε'm(k)`, `m = C₀∑|v_a|w_{γ_a}`), where
`M_v = Π'S_vΠ'` is the (real symmetric) compression of `s_v = ∂r(·)v`. -/
def Constr2HypC (C : Bridge.P1CovData q N d) (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n))
    (Wh' : (C.sub k e).Whitening) (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (K ρ ε' εU : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (M' : ℕ) (u : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → Fin (k n) → ℂ)
      (ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → (Fin (k n) ⊕ Fin M') → ℂ),
    (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
    (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)) ∧
    (∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) → ℂ,
      (star (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
        (∑ i, c i • ((Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ) - ut i))).re ≤ εU n ^ 2 * ∑ i, ‖c i‖ ^ 2) ∧
    ∀ v : Fin q → ℝ, v J = 1 → ∀ i,
      |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1)).map (fun x : ℝ => (x : ℂ)) *ᵥ u i)).re -
        ∑ b, v b * s b (lcPt d (2 * Real.pi / L) i.1)| ≤
      ekC C.f0 χ (fun ω => ∑ b, v b * s b ω) (lcPt d (2 * Real.pi / L) i.1) +
        ε' n * powM C₀ (fun b => |v b|) γ (lcPt d (2 * Real.pi / L) i.1)

/-- **`SubHSLowerHyp` from the complex Construction 2 data** (`gd-thm:lower`, "Trace bound", `pa-eq:trace`): as
`subHSLowerHyp_of_constr2`, with `Constr2HypC` (complex test vectors, the paper's Construction 2) in place of the real
`Constr2Hyp`. Proof: realification. `lem_tv_sum_d_paper_unif_pair` on `α = ℝ^{T'⊕M'} ⊕ ℝ^{T'⊕M'}`, `β = ∅`, `Π = 1`,
`g_p = realify(M_v ⊕ 0)` (trace `2tr(M_v²)`), with the `2#𝒦` real test vectors `rvec(u_k), rvec(iu_k)`;
`hGt_pair_of_gram_op_asymp` for their Gram bound; `kappaU_cell_asymp` (applied to `rvec ũ_k`, Gram `Re G̃`) for
`κ_Uϖ⁻¹ ≥ 2X_j(1 − Cε_U − C√η')`; `η'_n → 0` by a diagonal choice. -/
theorem subHSLowerHyp_of_constr2C (C : Bridge.P1CovData q N d)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (J : Fin q) (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ : Fin q → ℝ) (C₀ : ℝ)
    (hsm : ∀ b, Measurable (s b))
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (c0 : Fin d → ℝ) {L : ℝ}
    (hL : 0 < L) (hsupp : Function.support χ ⊆ cube c0 L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (Wh' : (C.sub k e).Whitening)
      (R η Xj : ℝ) (K ρ ε' εU : ℕ → ℝ), 0 ≤ R → 0 < η → η ≤ 1 → 0 ≤ Xj →
      Xj ≤ (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2) / 2 →
      Tendsto ρ atTop atTop → (∀ n, 0 ≤ εU n) → Tendsto εU atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 → EnvSys (latK d (2 * Real.pi / L) (ρ n) (K n))
        (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs) →
      Constr2HypC C k e Wh' DrE J s γ C₀ χ L K ρ ε' εU →
      SubHSLowerHyp C k e Wh' DrE J s γ Cc Cb C₀ (√d * (2 * Real.pi / L)) R (tauR (angFT (cplx χ)) aτ R) 0 Xj η
        K ρ ε' := by
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := lem_tv_sum_d_paper_unif_pair hf hχ hne ha Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, fun k e Wh' R η Xj K ρ ε' εU hR hη0 hη1 hXj0 hXj hρ hεU0 hεU henv hC2 => ?_⟩
  set γ₀ : ℝ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := div_nonneg (by have := (abs_nonneg _).trans (hB 0); positivity)
    (integral_nonneg fun x => sq_nonneg _)
  set c₁ : ℝ := 2 + 2 / Real.sqrt γ₀
  set c₂ : ℝ := 2 / Real.sqrt γ₀
  set X2 : ℝ := (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * B ^ 2)
  have hkey : ∀ η' > 0, ∀ᶠ n in atTop, c₁ * εU n + c₂ * Real.sqrt η' ≤ 1 → ∀ v : Fin q → ℝ, v J = 1 →
      Xj * (1 - (c₁ * εU n + c₂ * Real.sqrt η')) *
        ((1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
            (∑ b, v b * s b ω) ^ 2) -
          ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ)) ≤
        (1 / 2) * ∑ i, ∑ l, l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
          (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) i l ^ 2 := by
    intro η' hη'
    obtain ⟨ρ₀, hρ₀⟩ := kappaU_cell_asymp hf hii hχ hne c0 hL hsupp hB η' hη'
    obtain ⟨ρ₁, hρ₁⟩ := hGt_pair_of_gram_op_asymp hf hii hχ hne c0 hL hsupp hB η' hη'
    filter_upwards [hC2, henv, hρ.eventually_ge_atTop
      (max (max (max ρ₀ ρ₁) (2 * R)) (max (2 * (√d * (2 * Real.pi / L))) 1))] with n hn hen hρn hθ v hv
    obtain ⟨M', u, ut, hu1, hgram, hclose, hray⟩ := hn
    have h1 := (le_max_left _ _).trans hρn
    have h2 := (le_max_right _ _).trans hρn
    have h0 := (le_max_left _ _).trans h1
    set U : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
      fun p => rvec (unitTwo p.2 • (Sum.elim (u p.1) 0 : Fin (k n) ⊕ Fin M' → ℂ)) with hUdef
    set Ut : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) × Fin 2 → (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M') → ℝ :=
      fun p => rvec (unitTwo p.2 • ut p.1) with hUtdef
    have hgramR : ∀ p p', Ut p ⬝ᵥ Ut p' =
        ((star (unitTwo p.2) * unitTwo p'.2) * TaperGrid.gramT C.f0 χ (lat L p.1.1) (lat L p'.1.1)).re := by
      intro p p'
      simp only [Ut, rvec_dot, star_smul_dot_smul, hgram]
    have hgram0 : ∀ i l, Ut (i, 0) ⬝ᵥ Ut (l, 0) = (TaperGrid.gramT C.f0 χ (lat L i.1) (lat L l.1)).re := by
      intro i l
      rw [hgramR]; simp [unitTwo]
    obtain ⟨-, hκ⟩ := hρ₀ (ρ n) (K n) ((le_max_left _ _).trans h0) (fun i => Ut (i, 0)) hgram0
    have hκ' := hκ 0 (εU n) le_rfl (hεU0 n)
    have hGt := hρ₁ (ρ n) (K n) ((le_max_right _ _).trans h0) Ut hgramR
    set M : Matrix (Fin (k n)) (Fin (k n)) ℝ := l2Mat (csMeas volume) (csBasis C.f0 ((C.sub k e).x n) (Wh'.W n)⁻¹)
      (fun p => Bridge.P1CovData.sv DrE n C.η0 v p.1) with hMdef
    have hMt : Mᵀ = M := l2Mat_transpose _ _
    have hUu : ∀ p, U p ⬝ᵥ U p = 1 := fun p => by
      simp only [U, dot_realify_unit, hu1 p.1, Complex.one_re]
    have hclR : ∀ c : ↥(annIdx d (2 * Real.pi / L) (ρ n) (K n)) × Fin 2 → ℝ,
        (∑ p, c p • (U p - Ut p)) ⬝ᵥ (∑ p, c p • (U p - Ut p)) ≤ εU n ^ 2 * ∑ p, c p ^ 2 := by
      intro c
      have := rvec_pair_close c (fun i => (Sum.elim (u i) 0 : Fin (k n) ⊕ Fin M' → ℂ)) ut
      simp only [U, Ut]
      rw [this, ← sum_norm_sq_pair]
      exact hclose _
    have h := hT (α := (Fin (k n) ⊕ Fin M') ⊕ (Fin (k n) ⊕ Fin M')) (β := Fin 0) (ρ n) (K n) R hR
      ((le_max_right _ _).trans h1) ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) 1 (by simp)
      (by simp) (realify (cBlock M)) (realify_cBlock_transpose M hMt) (fun _ => 1) U Ut (fun _ => 0) 0 (εU n)
      (γ₀ + η') (fun _ => one_pos) (fun _ => le_rfl) hUu (fun p => by rw [testVec_blockOne]; exact hUu p)
      (fun p => by simp) (fun c => by simp) le_rfl (hεU0 n) (add_nonneg hγ₀0 hη'.le) hGt hclR 0 (ε' n)
      (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ)
      (fun ω => ε' n * powM C₀ (fun b => |v b|) γ ω)
      (Finset.measurable_sum _ fun b _ => (hsm b).const_mul _) (continuous_powM _ _ _).measurable
      (continuous_powO _ _ _).measurable (hen v hv) (fun _ _ => le_rfl)
      (fun p => by
        simp only [U]
        rw [rayleigh_realify_blockOne]
        simp only [zero_add]
        exact hray v hv p.1) η hη0 hη1
    rw [trace_realify_blockOne_sq, trace_mul_self_eq_sum_sq M hMt] at h
    simp only [zero_add] at h
    set Br := (1 - η) * ((∫ ω in (closedAnnulus (ρ n) (K n) : Set (EuclideanSpace ℝ (Fin d))),
            (∑ b, v b * s b ω) ^ 2) -
          ElatC d Cc (√d * (2 * Real.pi / L)) (ρ n) (K n) 0 (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ)) -
          η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) (ε' n) (ρ n) (K n) (powM C₀ (fun b => |v b|) γ)
            (powO C₀ (fun b => |v b|) γ) with hBr
    set S := ∑ i, ∑ l, M i l ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    set κ := kappaU 0 (εU n) (γ₀ + η') * ((2 * Real.pi / L) ^ d)⁻¹
    have hκS : κ * Br ≤ S := by linarith
    show Xj * (1 - (c₁ * εU n + c₂ * Real.sqrt η')) * Br ≤ 1 / 2 * S
    have hXκ : X2 * (1 - (c₁ * εU n + c₂ * Real.sqrt η')) ≤ κ := by
      refine le_trans (le_of_eq ?_) (hκ'.trans (le_of_eq ?_))
      · simp only [X2, c₁, c₂]; ring
      · simp only [κ]; ring
    have hθ0 : 0 ≤ 1 - (c₁ * εU n + c₂ * Real.sqrt η') := by linarith
    set θ := c₁ * εU n + c₂ * Real.sqrt η'
    rcases le_or_gt 0 Br with hB0 | hB0
    · have e1 : Xj * (1 - θ) ≤ X2 / 2 * (1 - θ) := mul_le_mul_of_nonneg_right hXj hθ0
      have e2 : X2 / 2 * (1 - θ) ≤ κ / 2 := by linarith
      have e3 : Xj * (1 - θ) * Br ≤ κ / 2 * Br := mul_le_mul_of_nonneg_right (e1.trans e2) hB0
      linarith
    · have : Xj * (1 - θ) * Br ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hXj0 hθ0) hB0.le
      linarith
  obtain ⟨eη, heη0, heη, hev⟩ := exists_seq_tendsto_zero_of_forall_eventually _ hkey
  have hoT : Tendsto (fun n => c₁ * εU n + c₂ * Real.sqrt (eη n)) atTop (𝓝 0) := by
    have := (hεU.const_mul c₁).add ((heη.sqrt).const_mul c₂)
    simpa using this
  refine ⟨fun n => c₁ * εU n + c₂ * Real.sqrt (eη n), hoT, ?_⟩
  filter_upwards [hev, hoT.eventually (ge_mem_nhds one_pos)] with n hn h1 v hv
  have := hn h1 v hv
  refine le_trans (le_of_eq ?_) this
  ring

/-- **`gd-thm:lower` for the concrete information, with Step 1 reduced to the complex Construction 2 data**
(`Constr2HypC`, the paper's complex test vectors; supersedes `gd_thm_lower_P1_constr2`):
`gd_thm_lower_P1_design'` with `SubHSLowerHyp` derived by `subHSLowerHyp_of_constr2C`. Inputs: `ass:boundary` (score
part, `BoundaryScoreAss`, `A > 0`), `DensityRatio f₀` and `SlowVar f₀` (`ass:tr-density`(i),(ii)), `ass:design`
(`AssDesign`, `h = h_n(K₂) > 0`), tapers `χ_j` (`|χ_j| ≤ B_j`, support in a cube of side `L_j`) with
`X_j ≤ ∫χ_j²/{2(2π)^dB_j²}`, `X_j → X∞`, `a_m → 0`, and, for each `(m, j, η, R)`, a sub-design `T'` with
`ρ → ∞`, `log ρ = o(log n)`, `ε' → 0`, `ε_U → 0`, the power envelope system of `s_v` on `𝒦` and `Constr2Hyp`.
The constants of `lem:tv-sum` and `τ_R = τ_R(𝓕χ_j)` depend on `j` (paper's order of limits, `gd_thm_lower_gen'`). -/
theorem gd_thm_lower_P1_constr2C (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A) (hsm : ∀ b, Measurable (s b))
    (C : Bridge.P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {Cf Mf : ℝ} (hf : DensityRatio C.f0 Cf Mf) (hii : SlowVar C.f0)
    {D K₂ : Set (EuclideanSpace ℝ (Fin d))} (hdes : AssDesign D C.x) (hK₂ : IsCompact K₂)
    (hK₂D : K₂ ⊆ interior D) (hh : ∀ n, 0 < fillDist K₂ (C.x n)) {Xinf : ℝ}
    (hXinf : 0 < Xinf) {a X : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha1 : ∀ m, a m < 1)
    (hX : Tendsto X atTop (𝓝 Xinf)) (hX0 : ∀ j, 0 ≤ X j)
    (χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ∀ j, IsTaper (χ j)) (hne : ∀ j, ∃ x, χ j x ≠ 0)
    (c0 : ℕ → Fin d → ℝ) (Lc : ℕ → ℝ) (hL : ∀ j, 0 < Lc j)
    (hsupp : ∀ j, Function.support (χ j) ⊆ cube (c0 j) (Lc j)) (Bχ : ℕ → ℝ) (hBχ : ∀ j x, |χ j x| ≤ Bχ j)
    (hXχ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / ((2 * Real.pi) ^ d * Bχ j ^ 2) / 2)
    {aτ : ℝ} (haτ : Mf + (d : ℝ) / 2 ≤ aτ) (C₀ Cs : ℝ)
    (hin : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (ρ ε' εU : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      (∀ n, 1 ≤ ρ n) ∧ Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
        EnvSys (latK d (2 * Real.pi / Lc j) (ρ n) (fillDist K₂ (C.x n) ^ (-(1 - a m))))
          (fun ω => ∑ b, v b * s b ω) (powM C₀ (fun b => |v b|) γ) (powO C₀ (fun b => |v b|) γ) Cs) ∧
      Constr2HypC C k e Wh' DrE J s γ C₀ (χ j) (Lc j) (fun n => fillDist K₂ (C.x n) ^ (-(1 - a m))) ρ ε' εU) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  choose Cb Cc hCb hCc hsub using fun j => subHSLowerHyp_of_constr2C C DrE J s γ C₀ hsm hf hii (hχ j) (hne j)
    (c0 j) (hL j) (hsupp j) (hBχ j) haτ Cs
  refine gd_thm_lower_P1_design' (Cc := fun _ j => Cc j) (Cd := fun _ j => Cb j) (C₀ := fun _ _ => C₀)
    (τ := fun _ j R => tauR (angFT (cplx (χ j))) aτ R) hd J hB hA (fun _ j => hCc j) (fun _ j => hCb j) C hx hpos
    hdrm hdri hdes hK₂ hK₂D hh hXinf ha ha1 hX hX0 (fun _ j => tauR_taper_tendsto (hχ j) aτ) ?_
  intro m j η hη hη1 R hR
  obtain ⟨ρ, ε', εU, k, e, he, Wh', hρ1, hρ, hρlog, hε', hεU0, hεU, henv, hC2⟩ := hin m j η hη hη1 R hR
  exact ⟨√d * (2 * Real.pi / Lc j), ρ, ε', k, e, he, Wh', by have := hL j; positivity, hρ1, hρ, hρlog, hε',
    hsub j k e Wh' R η (X j) _ ρ ε' εU (by linarith) hη hη1 (hX0 j) (hXχ j) hρ hεU0 hεU henv hC2⟩

/-- **`gd-thm:lower` on the concrete information from `gd-ass:boundary`, `ass:design` and Construction 2**: as
`gd_thm_lower_P1_constr2C`, with `DensityRatio f₀` (`BoundaryDensityAss.densityRatio`, `P1CovData.f0_meas`),
`SlowVar f₀` (`BoundaryDensityAss.slowVar`), the measurability of `s` (from differentiability) and the power envelope
system of `s_v` (`BoundaryScoreAss.envSys_pow`) all derived. The envelope constant `C₀` is produced from
`BoundaryScoreAss`; the remaining per-`(m, j, η, R)` input is the sub-design `T'` with `ρ → ∞`, `log ρ = o(log n)`,
`ε' → 0`, `ε_U → 0` and the complex Construction 2 data `Constr2HypC` (with `m = C₀∑|v_a|w_{γ_a}`). -/
theorem gd_thm_lower_P1_boundary (hd : 0 < d) (J : Fin q) {s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : Fin q → ℝ} {A : ℝ} (hB : BoundaryScoreAss d q J s γ A) (hA : 0 < A)
    (C : Bridge.P1CovData q N d) {β : ℝ} (hDen : BoundaryDensityAss d C.f0 β) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (_ : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (_ : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    {D K₂ : Set (EuclideanSpace ℝ (Fin d))} (_ : AssDesign D C.x) (_ : IsCompact K₂)
    (_ : K₂ ⊆ interior D) (_ : ∀ n, 0 < fillDist K₂ (C.x n)) {Xinf : ℝ}
    (_ : 0 < Xinf) {a X : ℕ → ℝ} (_ : Tendsto a atTop (𝓝 0)) (_ : ∀ m, a m < 1)
    (_ : Tendsto X atTop (𝓝 Xinf)) (_ : ∀ j, 0 ≤ X j)
    (χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (_ : ∀ j, IsTaper (χ j)) (_ : ∀ j, ∃ x, χ j x ≠ 0)
    (c0 : ℕ → Fin d → ℝ) (Lc : ℕ → ℝ) (_ : ∀ j, 0 < Lc j)
    (_ : ∀ j, Function.support (χ j) ⊆ cube (c0 j) (Lc j)) (Bχ : ℕ → ℝ) (_ : ∀ j x, |χ j x| ≤ Bχ j)
    (_ : ∀ j, X j ≤ (∫ x, χ j x ^ 2) / ((2 * Real.pi) ^ d * Bχ j ^ 2) / 2)
    (_ : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ R : ℝ, 1 ≤ R → ∃ (ρ ε' εU : ℕ → ℝ) (k : ℕ → ℕ)
      (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n)) (Wh' : (C.sub k e).Whitening),
      (∀ n, 1 ≤ ρ n) ∧ Tendsto ρ atTop atTop ∧ Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) ∧
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧
      Constr2HypC C k e Wh' DrE J s γ C₀ (χ j) (Lc j) (fun n => fillDist K₂ (C.x n) ^ (-(1 - a m))) ρ ε' εU),
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        w ⬝ᵥ ((C.toCovData hx hpos DrE).info n C.η0 *ᵥ w)) ∧
      (1 - ε) * (Xinf * (A * Vd d) / d * Real.log n) ≤
        GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) J := by
  obtain ⟨C₀, Cs, hC₀, henv⟩ := hB.envSys_pow
  obtain ⟨Cf, hf⟩ := hDen.densityRatio C.f0_meas
  refine ⟨C₀, hC₀, fun hx hpos DrE hdrm hdri D K₂ hdes hK₂ hK₂D hh Xinf hXinf a X ha ha1 hX hX0 χ hχ hne c0 Lc hL
    hsupp Bχ hBχ hXχ hin => ?_⟩
  refine gd_thm_lower_P1_constr2C hd J hB hA (fun b => (hB.diff b).continuous.measurable) C hx hpos hdrm hdri hf
    hDen.slowVar hdes hK₂ hK₂D hh hXinf ha ha1 hX hX0 χ hχ hne c0 Lc hL hsupp Bχ hBχ hXχ
    (aτ := 2 * β + (d : ℝ) / 2) le_rfl C₀ Cs ?_
  intro m j η hη hη1 R hR
  obtain ⟨ρ, ε', εU, k, e, he, Wh', hρ1, hρ, hρlog, hε', hεU0, hεU, hC2⟩ := hin m j η hη hη1 R hR
  exact ⟨ρ, ε', εU, k, e, he, Wh', hρ1, hρ, hρlog, hε', hεU0, hεU,
    Eventually.of_forall fun n v _ => henv _ v, hC2⟩

end MLEJets.Part1Lower
