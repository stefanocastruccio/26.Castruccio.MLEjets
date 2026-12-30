import MLEJets.Bridge.NuisBase_58a
import MLEJets.Bridge.NuisSettings_58g

/-!
# `lem:pc-nuis` (58a)

`lem_pc_nuis_known_58a` (smoothness known: Assumptions A–B, H and the first part of C) and `lem_pc_nuis_unknown_58a`
(smoothness unknown: E–F, H and the first part of G); `lem_pc_nuis_paper_58a` is the pair.

`R = T.nuisRep_58a _ C₁` is the folded representation at `(ϑ₀,η₀)` (`NuisSeq_58a.lean`): `r_{u,η}(ω) = f_{ϑ(u),η,h}(ω)/f_{ϑ₀,η₀,h}(ω) - 1`
for every `(u,η)`, `M_a = C₁Δ_aaM^h_a`, `w' = m_{γ'}`; `Leta = ∂_ηr`. `SigLe_58a ν φ g B`: `σ(g) = ‖gΠ‖ ≤ B`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b
open scoped Matrix.Norms.L2Operator

variable {p q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section clauses

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
  {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {A : ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ} {c C s : ℝ}

/-- **Clause (i)** of `lem:pc-nuis` on `𝒰 × K`, `Cb` the constant of the bounds, `C₁` that of the envelopes. -/
structure ClauseI_58a (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) (𝒰 : ℕ → Set (Fin q → ℝ)) (K : Set (P3Vec r))
    (Cb C₁ : ℝ) : Prop where
  /-- `1 + r_{u,η} ∈ [c,C]` -/
  range : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x, Cb⁻¹ ≤ 1 + (T.nuisRep_58a (T.stage 0).η0_mem' C₁).r n u e x ∧
    1 + (T.nuisRep_58a (T.stage 0).η0_mem' C₁).r n u e x ≤ Cb
  /-- (F1): the spectrum of `I + E_{u,η}` lies in `[Cb⁻¹,Cb]` -/
  F1_spec : (T.nuisRep_58a (T.stage 0).η0_mem' C₁).SpecOn 𝒰 K Cb⁻¹ Cb
  /-- (F1): `σ(R_{u,η}) ≤ Cb` -/
  F1_sigma : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, SigLe_58a ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).ν n)
    ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).φ n) ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).r n u e) Cb
  /-- `|∂_{u_a}r| ≤ M_a` -/
  du : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x,
    HasFDerivAt (fun v => (T.nuisRep_58a (T.stage 0).η0_mem' C₁).r n v e x) ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).Dr n u e x) u ∧
    ∀ a, |(T.nuisRep_58a (T.stage 0).η0_mem' C₁).dr n a u e x| ≤ (T.nuisRep_58a (T.stage 0).η0_mem' C₁).M n a x
  /-- (F2): `sup σ(∂_{u_a}R) → 0`, even over all of `𝒰ₙ × K` -/
  F2 : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ a, SigLe_58a ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).ν n)
    ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).φ n) ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).dr n a u e) ε
  /-- (F2) on balls, when `𝒰ₙ` contains them -/
  F2_ball : (∀ t : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) t ⊆ 𝒰 n) → (T.nuisRep_58a (T.stage 0).η0_mem' C₁).HF2 K
  /-- first-order bounds of (N): `|∂_ηr| ≤ Cb·w'`, `|∂_{u_a}∂_ηr| ≤ M_aw'` -/
  N1 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x,
    HasFDerivAt (fun e' => (T.nuisRep_58a (T.stage 0).η0_mem' C₁).r n u e' x) (T.Leta (T.stage 0).η0_mem' C₁ n u e x) e ∧
    ‖T.Leta (T.stage 0).η0_mem' C₁ n u e x‖ ≤ Cb * wN γ' ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).ρ n x) ∧
    ∃ Lm : (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ, HasFDerivAt (fun v => T.Leta (T.stage 0).η0_mem' C₁ n v e x) Lm u ∧
      ∀ a, ‖Lm (Pi.single a 1)‖ ≤ (T.nuisRep_58a (T.stage 0).η0_mem' C₁).M n a x * wN γ' ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).ρ n x)

/-- **Clause (iii)** of `lem:pc-nuis` on `𝒰 × K`: (E) and (N). -/
structure ClauseIII_58a (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) (𝒰 : ℕ → Set (Fin q → ℝ)) (K : Set (P3Vec r))
    (Cb C₁ : ℝ) : Prop where
  /-- (E): `|∂_{u_a}r| ≤ M_a`, `|∂_{u_a}∂_{u_b}r| ≤ M_aM_b` -/
  env : (T.nuisRep_58a (T.stage 0).η0_mem' C₁).HE 𝒰 K
  /-- (E): `r` is `C²` in `(u,η)` on `𝒰ₙ × K` (derivatives within `K`) -/
  smooth : ∀ᶠ n in atTop, ∀ x, ContDiffOn ℝ 2 (fun z : (Fin q → ℝ) × P3Vec r => (T.nuisRep_58a (T.stage 0).η0_mem' C₁).r n z.1 z.2 x) (𝒰 n ×ˢ K)
  /-- (N): `|∂_ηr| ≤ Cw'` -/
  N1 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x,
    ‖T.Leta (T.stage 0).η0_mem' C₁ n u e x‖ ≤ Cb * wN γ' ((T.nuisRep_58a (T.stage 0).η0_mem' C₁).ρ n x)
  /-- (N): `|∂_{u_a}∂_ηr| ≤ M_aw'` -/
  Nmix : (T.nuisRep_58a (T.stage 0).η0_mem' C₁).HNmixOn (wN γ') 𝒰 K (T.Leta (T.stage 0).η0_mem' C₁)
  /-- (N): `|∂²_ηr| ≤ Cw'` -/
  N2 : (T.nuisRep_58a (T.stage 0).η0_mem' C₁).HN2on (wN γ') 𝒰 K (T.Leta (T.stage 0).η0_mem' C₁)

/-- The representation is that of the grid data: `W⁻¹Σ_h(ϑ(u),η)W⁻ᵀ = I + E_{u,η}` on `𝒰ₙ × H'`, `WWᵀ = Σ_h(ϑ₀,η₀)`. -/
def Whitens_58a (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) (𝒰 : ℕ → Set (Fin q → ℝ)) (C₁ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ H', IsUnit (T.fac n (T.stage 0).η0_mem').det ∧
    T.fac n (T.stage 0).η0_mem' * (T.fac n (T.stage 0).η0_mem')ᵀ = gridSig_56a h m (φ₀ η₀) n ∧
    (T.fac n (T.stage 0).η0_mem')⁻¹ * gridSig_56a h m (fun ξ => Real.exp (ℓ n u e ξ)) n * ((T.fac n (T.stage 0).η0_mem')⁻¹)ᵀ =
      1 + (T.nuisRep_58a (T.stage 0).η0_mem' C₁).Eη n u e

/-- The three clauses, from the abstract sequence of stages. -/
theorem nuis_clauses_58a (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s) (hHc : IsCompact H) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) g k a) (fun n => δ n a) Aex)
    {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) (hgrid : ∀ n j, h n • (zE (m n j) : E) ∈ D)
    {C₀' κ' : ℝ} (hC₀' : 0 ≤ C₀') (hκ' : 0 ≤ κ') (hball : ∀ t : ℝ, NearSets_58a h ℓ S η₀ φ₀ c C s C₀' κ' (fun _ => Metric.closedBall 0 t))
    {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ) {𝒰 : ℕ → Set (Fin q → ℝ)} (hU : NearSets_58a h ℓ S η₀ φ₀ c C s C₀ κ 𝒰)
    {K : Set (P3Vec r)} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKH' : K ⊆ H') :
    ∃ Cb C₁₀ : ℝ, ∀ C₁, C₁₀ ≤ C₁ → Whitens_58a T 𝒰 C₁ ∧ ClauseI_58a T 𝒰 K Cb C₁ ∧ (∃ C₂, BaseB_58a T C₁ C₂) ∧
      (K ⊆ H → (∀ n, NuisSecond_58a (ℓ n) (S n) H' γ' A) → ClauseIII_58a T 𝒰 K Cb C₁) := by
  have hbd : ∀ {X : Set (P3Vec r)}, IsCompact X → ∃ D₀, 0 ≤ D₀ ∧ ∀ e ∈ X, ‖e - η₀‖ ≤ D₀ := fun {X} hX => by
    obtain ⟨D₀, hD₀⟩ := hX.isBounded.subset_closedBall η₀
    exact ⟨max D₀ 0, le_max_right _ _, fun e he => (mem_closedBall_iff_norm.1 (hD₀ he)).trans (le_max_left _ _)⟩
  obtain ⟨DK, hDK, hKD⟩ := hbd hKc
  obtain ⟨DH, hDH, hHD⟩ := hbd hHc
  obtain ⟨Ci, hCi, hi⟩ := T.clause_i hC₀ hκ hDK hKH' hKD hU hES
  obtain ⟨Cii, hCii, hii⟩ := T.clause_ii hC₀' hκ' hDH hHD hball hES hD hD0 hgrid
  have hw : ∀ C₁, Whitens_58a T 𝒰 C₁ := fun C₁ => (T.dec hU).mono fun n hn u hu e he =>
    T.whitens (T.stage 0).η0_mem' C₁ (T.foldDens (hn u hu).1 he ((hn u hu).2 e he))
  by_cases h3 : K ⊆ H ∧ ∀ n, NuisSecond_58a (ℓ n) (S n) H' γ' A
  · obtain ⟨C3, hC3, hiii⟩ := T.clause_iii h3.2 hC₀ hκ hDK hKv h3.1 hKD hU
    -- one constant for (i) and (iii)
    refine ⟨max Ci C3, max (max Ci C3) Cii, fun C₁ hC₁ => ?_⟩
    have h1 : max Ci C3 ≤ C₁ := (le_max_left _ _).trans hC₁
    obtain ⟨a1, ⟨a2, a3⟩, a4, ⟨a5, a6⟩, a7⟩ := hi C₁ ((le_max_left _ _).trans h1)
    obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hiii C₁ ((le_max_right _ _).trans h1)
    have hl : Ci ≤ max Ci C3 := le_max_left _ _
    have hinv : (max Ci C3)⁻¹ ≤ Ci⁻¹ := inv_anti₀ (by linarith) hl
    refine ⟨hw C₁, ⟨?_, ?_, ?_, a4, a5, a6, ?_⟩, hii C₁ ((le_max_right _ _).trans hC₁), fun _ _ => ⟨b1, b2, ?_, b4, b5⟩⟩
    · exact a1.mono fun n hn u hu e he x => ⟨hinv.trans (hn u hu e he x).1, (hn u hu e he x).2.trans hl⟩
    · exact a2.mono fun n hn u hu e he i => ⟨hinv.trans (hn u hu e he i).1, (hn u hu e he i).2.trans hl⟩
    · exact a3.mono fun n hn u hu e he c' => (hn u hu e he c').trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) hl 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact a7.mono fun n hn u hu e he x => ⟨(hn u hu e he x).1,
        (hn u hu e he x).2.1.trans (mul_le_mul_of_nonneg_right hl (wN_nonneg _ _)), (hn u hu e he x).2.2⟩
    · exact b3.mono fun n hn u hu e he x => (hn u hu e he x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (wN_nonneg _ _))
  · refine ⟨Ci, max Ci Cii, fun C₁ hC₁ => ?_⟩
    obtain ⟨a1, ⟨a2, a3⟩, a4, ⟨a5, a6⟩, a7⟩ := hi C₁ ((le_max_left _ _).trans hC₁)
    exact ⟨hw C₁, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hii C₁ ((le_max_right _ _).trans hC₁), fun x y => absurd ⟨x, y⟩ h3⟩

end clauses

/-! ### Smoothness known -/

/-- The score symbol `s_j = (∂_jf_{θ₀})_h/f_{θ₀,h}`. -/
def scoreK_58a (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ₀ : P3Vec q) (h : ℝ) (j : Fin q) (ω : Fin d → ℝ) : ℝ :=
  foldSum h (fun ξ => dirD_56a (fun θ => f θ ξ) θ₀ (EuclideanSpace.single j 1)) ω / foldSum h (f θ₀) ω

/-- The diagonal Whittle information `Ĩ_{h,jj} = |D|/(2(2π)^d) ∫_{C_h}s_j²`. -/
def infoK_58a (D : Set E) (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ₀ : P3Vec q) (h : ℝ) (j : Fin q) : ℝ :=
  (volume (closure D)).toReal / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) h 0, scoreK_58a f θ₀ h j ω * scoreK_58a f θ₀ h j ω

/-- `Δ_{h,jj} = Ĩ_{h,jj}^{-1/2}`. -/
def deltaK_58a (D : Set E) (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ₀ : P3Vec q) (h : ℕ → ℝ) (n : ℕ) (j : Fin q) : ℝ :=
  infoK_58a D f θ₀ (h n) j ^ (-(1 : ℝ) / 2)

lemma envM_zero_58a {h γ : ℝ} : mEnv (d := d) h γ 0 = 1 := by
  have hm : (0 : Fin d → ℝ) ∈ dualLattice h := ⟨0, by funext i; simp [intVec]⟩
  unfold mEnv
  rw [Metric.infDist_zero_of_mem hm, add_zero, one_rpow]

/-- **`lem:pc-env`** with the paper's norming. -/
theorem env_known_58a (hd : 1 ≤ d) {D : Set E} {f : P3Vec q → (Fin d → ℝ) → ℝ} {θ₀ : P3Vec q} {γ : Fin q → ℝ} {h : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ d / 2) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0))
    (hC1 : ∃ C, ∀ n j, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ j) ω ^ 2 ≤ C * infoK_58a D f θ₀ (h n) j) :
    (∀ n j, 0 < deltaK_58a D f θ₀ h n j) ∧
      ∀ j, GridEnvSys (d := d) h (fun n => envM_58a (h n) γ (fun _ => 0) j) (fun n => deltaK_58a D f θ₀ h n j) (∑ b, γ b) := by
  obtain ⟨C, hC⟩ := hC1
  have hJ0 : ∀ n j, 0 ≤ infoK_58a D f θ₀ (h n) j := fun n j =>
    mul_nonneg (by positivity) (setIntegral_nonneg (gridCube_measurable _ _) fun ω _ => mul_self_nonneg _)
  have hJ : ∀ n j, 0 < infoK_58a D f θ₀ (h n) j := fun n j => by
    have hI : 0 < ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ j) ω ^ 2 :=
      lt_of_lt_of_le (by have := hh n; have := pi_pos; positivity) (integral_mEnv_sq_lower hd (hh n) (hh1 n) (hγ j).1)
    rcases (hJ0 n j).lt_or_eq with h1 | h1
    · exact h1
    · have := hC n j; rw [← h1, mul_zero] at this; linarith
  have hΔ : ∀ n j, 0 < deltaK_58a D f θ₀ h n j := fun n j => Real.rpow_pos_of_pos (hJ n j) _
  refine ⟨hΔ, fun j => ?_⟩
  have e1 : (fun n => envM_58a (d := d) (h n) γ (fun _ => 0) j) = fun n => mEnv (h n) (γ j) := by
    funext n ω; simp [envM_58a]
  rw [e1]
  refine pc_env hd (hγ j).1 (Finset.single_le_sum (fun b _ => (hγ b).1) (Finset.mem_univ j)) hh hh1 (fun n => hΔ n j) (C := C)
    (fun n => ?_) (tendsto_integral_mEnv_sq hd (hγ j).1 (by linarith [(hγ j).2]) hh hh1 h0)
  have : deltaK_58a D f θ₀ h n j ^ 2 = (infoK_58a D f θ₀ (h n) j)⁻¹ := by
    unfold deltaK_58a
    rw [← rpow_natCast, ← rpow_mul (hJ n j).le]; norm_num; exact rpow_neg_one _
  rw [this, inv_mul_le_iff₀ (hJ n j), mul_comm]
  exact hC n j

/-- `ϑ(u) = θ₀ + Δ_hu`. -/
abbrev ptK_58a (θ₀ : P3Vec q) (δ : Fin q → ℝ) (u : Fin q → ℝ) : P3Vec q := θ₀ + WithLp.toLp 2 (fun b => δ b * u b)

lemma ptK_zero_58a (θ₀ : P3Vec q) (δ : Fin q → ℝ) : ptK_58a θ₀ δ 0 = θ₀ := by
  ext b; simp [ptK_58a]

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-nuis`, smoothness known.** `f_{θ,η} = exp(L η θ ·)`. Assumption H: `hH` ((i), on `Θ' × H'`), `hAB` ((ii): A–B at every
`η ∈ H` with common constants), `hC1` (the first part of Assumption C at `η₀`); `Δ_h` is the paper's norming at `(θ₀,η₀)`.
`hdens`: `f_{θ,η}` is the spectral density of a real field. `𝒰`: any sets with `θ₀ + Δ_hu ∈ Θ'` (there `lem:pc-symb`(a) applies and
gives `1 + r_{u,η₀} ∈ [c,C]`). `K ⊆ H'` compact convex (`η₀ ∈ K` is not needed). The constants are chosen before `C₁`, and (B) has one constant and one
first `n` for all `η₁ ∈ H`. -/
theorem lem_pc_nuis_known_58a {L : P3Vec r → P3Vec q → (Fin d → ℝ) → ℝ} {Θ' : Set (P3Vec q)} {H H' : Set (P3Vec r)}
    {η₀ : P3Vec r} {γ : Fin q → ℝ} {γ' CN c C β : ℝ} (hH : AssHi_56a L Θ' H H' η₀ γ γ' CN)
    (hAB : ∀ e ∈ H, AssAB_56a Θ' (fun θ ω => Real.exp (L e θ ω)) γ c C β)
    (hdens : ∀ θ ∈ Θ', ∀ e ∈ H', Measurable (fun ω => Real.exp (L e θ ω)) ∧ ∀ ω, Real.exp (L e θ (-ω)) = Real.exp (L e θ ω))
    {θ₀ : P3Vec q} (hθ₀ : θ₀ ∈ Θ') (hd : 1 ≤ d) {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0)) (hm : ∀ n, Function.Injective (m n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hgrid : ∀ n j, h n • (zE (m n j) : EuclideanSpace ℝ (Fin d)) ∈ D)
    (hC1 : ∃ C, ∀ n j, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ j) ω ^ 2 ≤
      C * infoK_58a D (fun θ ω => Real.exp (L η₀ θ ω)) θ₀ (h n) j)
    {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hU : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ptK_58a θ₀ (deltaK_58a D (fun θ ω => Real.exp (L η₀ θ ω)) θ₀ h n) u ∈ Θ')
    {K : Set (P3Vec r)} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKH' : K ⊆ H') :
    ∃ (A c' : ℝ) (T : NuisSeq_58a N h m
        (fun n u e ω => L e (ptK_58a θ₀ (deltaK_58a D (fun θ ω => Real.exp (L η₀ θ ω)) θ₀ h n) u) ω)
        (fun n => {u | ptK_58a θ₀ (deltaK_58a D (fun θ ω => Real.exp (L η₀ θ ω)) θ₀ h n) u ∈ Θ'}) H H' η₀ γ (fun _ => 0) γ'
        (deltaK_58a D (fun θ ω => Real.exp (L η₀ θ ω)) θ₀ h) A (fun e ω => Real.exp (L e θ₀ ω)) c' C (2 * β)) (Cb C₁₀ : ℝ),
      ∀ C₁, C₁₀ ≤ C₁ → Whitens_58a T 𝒰 C₁ ∧ ClauseI_58a T 𝒰 K Cb C₁ ∧ (∃ C₂, BaseB_58a T C₁ C₂) ∧
        (K ⊆ H → (∀ θ ∈ Θ', ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => L e θ ω)) e‖ ≤ CN * Partials19b.wEnv γ' ω) →
          ClauseIII_58a T 𝒰 K Cb C₁) := by
  set f : P3Vec q → (Fin d → ℝ) → ℝ := fun θ ω => Real.exp (L η₀ θ ω) with hf
  set Δ := deltaK_58a D f θ₀ h
  have hAB0 := hAB η₀ hH.η0_mem
  have hC := hAB0.C_pos hθ₀
  obtain ⟨hΔ, hES⟩ := env_known_58a (f := f) (θ₀ := θ₀) (D := D) hd hAB0.order hh hh1 h0 hC1
  obtain ⟨A, hA, hst⟩ := nuisStage_known_58g hH hAB
  have hst' := fun n => hst θ₀ (Δ n) (fun a => (hΔ n a).le) (h n) (hh n) (hh1 n)
  have hs0 : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans hAB0.decay.le
  have hsup := sup_bounds_56a hAB0.c_pos hC.le hs0 (hAB0.bounds θ₀ hθ₀)
  have T : NuisSeq_58a N h m (fun n u e ω => L e (ptK_58a θ₀ (Δ n) u) ω) (fun n => {u | ptK_58a θ₀ (Δ n) u ∈ Θ'}) H H' η₀ γ
      (fun _ => 0) γ' Δ A (fun e ω => Real.exp (L e θ₀ ω)) (c * (√d + 1) ^ (-(2 * β))) C (2 * β) :=
    { stage := fun n => (hst' n).1
      inj := hm
      zero_mem := fun n => by show ptK_58a θ₀ (Δ n) 0 ∈ Θ'; rw [ptK_zero_58a]; exact hθ₀
      base := fun n e _ ξ => by show Real.exp (L e (ptK_58a θ₀ (Δ n) 0) ξ) = _; rw [ptK_zero_58a]
      c_pos := mul_pos hAB0.c_pos (Real.rpow_pos_of_pos (by positivity) _)
      C_nonneg := hC.le
      s_gt := hAB0.decay
      lo := fun ξ => (hsup ξ).1
      hi := fun ξ => (hsup ξ).2
      dens := fun n u hu e he => hdens _ hu e he }
  have hcC : 0 ≤ Real.log (C / c) := Real.log_nonneg (by
    rw [le_div_iff₀ hAB0.c_pos, one_mul]
    have h1 := (hAB0.bounds θ₀ hθ₀ 0).1.trans (hAB0.bounds θ₀ hθ₀ 0).2
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos (by linarith [eNorm_nonneg (0 : Fin d → ℝ)]) _))
  have hnear : ∀ 𝒱 : ℕ → Set (Fin q → ℝ), (∀ᶠ n in atTop, ∀ u ∈ 𝒱 n, ptK_58a θ₀ (Δ n) u ∈ Θ') →
      NearSets_58a h (fun n u e ω => L e (ptK_58a θ₀ (Δ n) u) ω) (fun n => {u | ptK_58a θ₀ (Δ n) u ∈ Θ'}) η₀
        (fun e ω => Real.exp (L e θ₀ ω)) (c * (√d + 1) ^ (-(2 * β))) C (2 * β) (Real.log (C / c)) 0 𝒱 := fun 𝒱 h𝒱 =>
    ⟨fun _ => 0, tendsto_const_nhds, h𝒱.mono fun n hn u hu => ⟨hn u hu, hAB0.near (hn u hu) hθ₀ (hh n) (hh1 n)⟩⟩
  -- balls
  have hball : ∀ t : ℝ, ∀ᶠ n in atTop, ∀ u ∈ (fun _ : ℕ => Metric.closedBall (0 : Fin q → ℝ) t) n, ptK_58a θ₀ (Δ n) u ∈ Θ' := fun t => by
    have hcont : Continuous fun x : Fin q → ℝ => θ₀ + (WithLp.toLp 2 x : P3Vec q) :=
      continuous_const.add (PiLp.continuous_toLp 2 _)
    have hO : IsOpen ((fun x : Fin q → ℝ => θ₀ + (WithLp.toLp 2 x : P3Vec q)) ⁻¹' Θ') := hH.Θ_open.preimage hcont
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO 0 (by show θ₀ + WithLp.toLp 2 0 ∈ Θ'; simpa using hθ₀)
    have hsm : ∀ᶠ n in atTop, ∀ a, Δ n a ≤ ρ / (2 * (|t| + 1)) := eventually_all.2 fun a => by
      filter_upwards [(hES a).e3b (ρ / (2 * (|t| + 1))) (by positivity)] with n hn
      have := hn 0
      simpa [envM_58a, envM_zero_58a] using this
    filter_upwards [hsm] with n hn u hu
    refine hsub (mem_ball_zero_iff.2 ?_)
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ ρ / 2 by positivity)).2 fun b => ?_) (by linarith)
    have hu1 : |u b| ≤ |t| := ((norm_le_pi_norm u b).trans (mem_closedBall_zero_iff.1 hu)).trans (le_abs_self t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hΔ n b)]
    calc Δ n b * |u b| ≤ ρ / (2 * (|t| + 1)) * (|t| + 1) := mul_le_mul (hn b) (by linarith) (abs_nonneg _) (by positivity)
      _ = ρ / 2 := by field_simp
  obtain ⟨Cb, C₁₀, hmain⟩ := nuis_clauses_58a T hH.H_compact hES hD hD0 hgrid hcC le_rfl (fun t => hnear _ (hball t)) hcC le_rfl
    (hnear 𝒰 hU) hKc hKv hKH'
  refine ⟨A, _, T, Cb, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hmain C₁ hC₁
  exact ⟨a1, a2, a3, fun h1 h2 => a4 h1 fun n => (hst' n).2 h2⟩

/-! ### Smoothness unknown -/

/-- `ϑ(u)`: the raw jet with `ϑ(u)ᶜ = ϑ₀ᶜ + Δ_hu`. -/
abbrev ptU_58a (x₀ : Jet p) (h : ℝ) (δ : Fin (p + 2) → ℝ) (u : Fin (p + 2) → ℝ) : Jet p :=
  cent x₀.2.2 h (ofJet x₀ + WithLp.toLp 2 (fun b => δ b * u b))

lemma ptU_zero_58a (x₀ : Jet p) (h : ℝ) (δ : Fin (p + 2) → ℝ) : ptU_58a x₀ h δ 0 = x₀ := by
  have h1 : (WithLp.toLp 2 (fun b => δ b * (0 : Fin (p + 2) → ℝ) b) : P3Vec (p + 2)) = 0 := by ext b; simp
  show cent x₀.2.2 h (ofJet x₀ + _) = x₀
  rw [h1, add_zero, cent_ofJet]

/-- **The sets `N_h` of `lem:foldS`**, for the points `ϑ(u)`, `u ∈ 𝒰ₙ`, and large `n`: raw points in `U`, `|β-β₀| ≤ ε_n`, `ε_n → 0`,
`ε_nlog(1/h_n) ≤ B`, `|log(F^c(·;ϑ^c)/F^c(·;ϑ₀^c))| ≤ B + Bε_nΛ_h` for the model at `η₀`. -/
def CentSets_58a (L₀ : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (h : ℕ → ℝ) (δ : ℕ → Fin (p + 2) → ℝ)
    (𝒰 : ℕ → Set (Fin (p + 2) → ℝ)) : Prop :=
  ∃ (B : ℝ) (ε : ℕ → ℝ), 0 ≤ B ∧ (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ᶠ n in atTop, ε n * Real.log (1 / h n) ≤ B) ∧
    ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ptU_58a x₀ (h n) (δ n) u ∈ U ∧ |(ptU_58a x₀ (h n) (δ n) u).2.2 - x₀.2.2| ≤ ε n ∧
      ∀ ω, |Real.log (Real.exp (L₀ (ptU_58a x₀ (h n) (δ n) u) ω) / Real.exp (L₀ x₀ ω))| ≤ B + B * ε n * lamH (h n) ω

/-- The sets `𝒰ₙ` of `lem:pc-near`, `{u : ϑ(u) ∈ U, |β-β₀| < B₀/log(1/h)}`, are such sets under Assumption K(i). -/
theorem centSets_near_58a {L₀ : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ} (hE : AssE L₀ x₀ U)
    (hK : centAssKi L₀ U γ) (hx₀ : x₀ ∈ U) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0))
    (δ : ℕ → Fin (p + 2) → ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    CentSets_58a L₀ x₀ U h δ (fun n => {u | ptU_58a x₀ (h n) (δ n) u ∈ U ∧
      |(ptU_58a x₀ (h n) (δ n) u).2.2 - x₀.2.2| < B₀ / Real.log (1 / h n)}) := by
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U (d := d) B₀ hK hx₀
  have hlog := tendsto_log_inv_atTop hh h0
  have hL : ∀ n, 0 ≤ Real.log (1 / h n) := fun n => Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hε : Tendsto (fun n => B₀ / Real.log (1 / h n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  refine ⟨|C₀| + 2 + B₀, fun n => B₀ / Real.log (1 / h n), by positivity, fun n => div_nonneg hB₀ (hL n), hε, ?_, ?_⟩
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']; linarith [abs_nonneg C₀]
  · filter_upwards [hlog.eventually_gt_atTop 0, hε.eventually (gt_mem_nhds (show 0 < cmEps d x₀ / 2 by linarith))] with n hn hs u hu
    refine ⟨hu.1, hu.2.le, fun ω => ?_⟩
    have h1 := hC₀ (h n) (hh n) (hh1 n) (ofJet x₀ + WithLp.toLp 2 (fun b => δ n b * u b)) hu.1
      (by have h3 : |(ptU_58a x₀ (h n) (δ n) u).2.2 - x₀.2.2| ≤ cmEps d x₀ / 2 := (hu.2.trans hs).le
          show 2 * |(ptU_58a x₀ (h n) (δ n) u).2.2 - x₀.2.2| ≤ _
          linarith) ((lt_div_iff₀ hn).1 hu.2).le ω
    have hl := one_le_lamH (h n) ω
    refine h1.trans (add_le_add (by linarith [le_abs_self C₀]) (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    have h2 : |(ptU_58a x₀ (h n) (δ n) u).2.2 - x₀.2.2| ≤ B₀ / Real.log (1 / h n) := hu.2.le
    have h4 : 0 ≤ B₀ / Real.log (1 / h n) := div_nonneg hB₀ hn.le
    show 2 * |(ptU_58a x₀ (h n) (δ n) u).2.2 - x₀.2.2| ≤ _
    nlinarith [abs_nonneg C₀]

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-nuis`, smoothness unknown** (centred coordinates). `f_{ϑ,η} = exp(L η ϑ ·)`. Assumption H: `hHU` ((i) on `U × H'`; (ii): E–F
at every `η ∈ H` with common constants), `hLS`: the model is `e^τg_{θ,β,η}`; `hG`: the first part of Assumption G at `η₀`;
`Δ_h = centDelta` is the paper's norming at `(ϑ₀,η₀)`. `𝒰`: sets on which `lem:pc-symb`(b) applies (`CentSets_58a`). The rest as in
`lem_pc_nuis_known_58a`. -/
theorem lem_pc_nuis_unknown_58a {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η₀ : P3Vec r} {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hHU : AssHSU L x₀ U γ H H' η₀ γ' CN dηL dηpd)
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hLS : ∀ e ∈ H', ∀ x ω, L e x ω = x.1 + L e (0, x.2) ω)
    (hdens : ∀ x ∈ U, ∀ e ∈ H', Measurable (fun ω => Real.exp (L e x ω)) ∧ ∀ ω, Real.exp (L e x (-ω)) = Real.exp (L e x ω))
    (hd : 1 ≤ d) {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0)) (hm : ∀ n, Function.Injective (m n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hgrid : ∀ n j, h n • (zE (m n j) : EuclideanSpace ℝ (Fin d)) ∈ D)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure D)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η₀) x₀ (h n) a ω * centSym (L η₀) x₀ (h n) a ω))
    {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)} (hU : CentSets_58a (L η₀) x₀ U h (centDelta D (L η₀) x₀ h) 𝒰)
    {K : Set (P3Vec r)} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKH' : K ⊆ H') :
    ∃ (A c' C' : ℝ) (T : NuisSeq_58a N h m (fun n u e ω => L e (ptU_58a x₀ (h n) (centDelta D (L η₀) x₀ h n) u) ω)
        (fun n => {u | ptU_58a x₀ (h n) (centDelta D (L η₀) x₀ h n) u ∈ U}) H H' η₀ (cgam γ) ck γ' (centDelta D (L η₀) x₀ h) A
        (fun e ω => Real.exp (L e x₀ ω)) c' C' (2 * x₀.2.2)) (Cb C₁₀ : ℝ),
      ∀ C₁, C₁₀ ≤ C₁ → Whitens_58a T 𝒰 C₁ ∧ ClauseI_58a T 𝒰 K Cb C₁ ∧ (∃ C₂, BaseB_58a T C₁ C₂) ∧
        (K ⊆ H → (∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => L e x ω)) e‖ ≤ CN * Partials19b.wEnv γ' ω) →
          ClauseIII_58a T 𝒰 K Cb C₁) := by
  have hH := hHU.toAssHS
  have hE0 := hH.E η₀ hH.η0_mem
  have hF0 := hH.F η₀ hH.η0_mem
  set Δ := centDelta D (L η₀) x₀ h with hΔd
  have hΔ : ∀ n a, 0 < Δ n a := centDelta_pos hF0 hd hh hh1 hD0 hG
  have hcD : 0 < (volume (closure D)).toReal / (2 * π) ^ d := div_pos hD0 (pow_pos (by positivity) _)
  have hES0 := centEnv_gridEnvSys_of_assF hF0 hd hh hh1 h0 hΔ hcD (fun n a => rfl) hG.choose_spec
  have hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) (cgam γ) ck a) (fun n => Δ n a) (max 1 ((d : ℝ) / 2)) := fun a => by
    have e1 : (fun n => envM_58a (d := d) (h n) (cgam γ) ck a) = fun n => centEnv γ (h n) a := by
      funext n ω; rw [centEnv_eq]; rfl
    rw [e1]; exact hES0 a
  obtain ⟨A, hA, hst⟩ := nuisStage_unknown_58g hHU hUo hLS
  have hst' := fun n => hst (Δ n) (fun a => (hΔ n a).le) (h n) (hh n) (hh1 n)
  obtain ⟨c₁, C₁', hc₁, hC₁, hb⟩ := assE_sup hE0
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE0.decay]
  have T : NuisSeq_58a N h m (fun n u e ω => L e (ptU_58a x₀ (h n) (Δ n) u) ω) (fun n => {u | ptU_58a x₀ (h n) (Δ n) u ∈ U}) H H' η₀
      (cgam γ) ck γ' Δ A (fun e ω => Real.exp (L e x₀ ω)) c₁ C₁' (2 * x₀.2.2) :=
    { stage := fun n => (hst' n).1
      inj := hm
      zero_mem := fun n => by show ptU_58a x₀ (h n) (Δ n) 0 ∈ U; rw [ptU_zero_58a]; exact hx₀
      base := fun n e _ ξ => by show Real.exp (L e (ptU_58a x₀ (h n) (Δ n) 0) ξ) = _; rw [ptU_zero_58a]
      c_pos := hc₁
      C_nonneg := hC₁.le
      s_gt := hs
      lo := fun ξ => (hb ξ).1
      hi := fun ξ => (hb ξ).2
      dens := fun n u hu e he => hdens _ hu e he }
  -- balls
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K (d := d) 1 hF0 hUo hUc hx₀ (hLS η₀ (hH.H_sub hH.η0_mem))
  have hball : ∀ t : ℝ, NearSets_58a h (fun n u e ω => L e (ptU_58a x₀ (h n) (Δ n) u) ω) (fun n => {u | ptU_58a x₀ (h n) (Δ n) u ∈ U}) η₀
      (fun e ω => Real.exp (L e x₀ ω)) c₁ C₁' (2 * x₀.2.2) |C₀| 2 (fun _ => Metric.closedBall 0 t) := fun t => by
    have hK := centK_tendsto hF0 h hh hh1 hΔ hd hD0 hG h0
    have hlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES0
    have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔ n a).le) hES0 (Fin.succ (Fin.last p))
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
    have he : 0 < cmEps d x₀ := by have := hE0.decay; unfold cmEps; linarith
    set κ := min (min ρ 1) (cmEps d x₀ / 2)
    have hκ : 0 < κ := lt_min (lt_min hρ one_pos) (by linarith)
    have hT : 0 < |t| + 1 := by positivity
    refine ⟨fun n => 2 * (Δ n (Fin.succ (Fin.last p)) * (|t| + 1)), by simpa using (hΔ0.mul_const (|t| + 1)).const_mul 2, ?_⟩
    filter_upwards [hK.eventually (gt_mem_nhds (div_pos hκ hT)), hlog.eventually (gt_mem_nhds (div_pos one_pos hT))] with n h1 h2 u hu
    have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
    have hw : ∀ a, |(WithLp.toLp 2 u : P3Vec (p + 2)) a| ≤ |t| + 1 := fun a => by
      have h3 := (norm_le_pi_norm u a).trans (mem_closedBall_zero_iff.1 hu)
      rw [Real.norm_eq_abs] at h3
      show |u a| ≤ _
      linarith [le_abs_self t]
    have hdist := centMap_dist_le x₀ hL (fun a => (hΔ n a).le) 0 (WithLp.toLp 2 u) hw
    rw [zero_add, centMap_zero] at hdist
    have hd1 : dist (ptU_58a x₀ (h n) (Δ n) u) x₀ < κ := lt_of_le_of_lt hdist (by rwa [lt_div_iff₀ hT] at h1)
    have hβ : (ptU_58a x₀ (h n) (Δ n) u).2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
      show (ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * u b) : P3Vec (p + 2)) (iBeta p) - _ = _
      rw [PiLp.add_apply, ofJet_beta, add_sub_cancel_left]
    have hβt : |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| ≤ Δ n (Fin.succ (Fin.last p)) * (|t| + 1) := by
      rw [abs_mul, abs_of_pos (hΔ n _)]; exact mul_le_mul_of_nonneg_left (hw _) (hΔ n _).le
    have hβd : |(ptU_58a x₀ (h n) (Δ n) u).2.2 - x₀.2.2| ≤ dist (ptU_58a x₀ (h n) (Δ n) u) x₀ := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hlt : Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) * (|t| + 1) < 1 := by rwa [lt_div_iff₀ hT] at h2
    have hmem : ptU_58a x₀ (h n) (Δ n) u ∈ U := hsub (hd1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hlogβ : |(ptU_58a x₀ (h n) (Δ n) u).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 1 := by
      rw [hβ]
      have := mul_le_mul_of_nonneg_right hβt hL
      linarith
    have hrat := hC₀ (h n) (hh n) (hh1 n) (ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * u b))
      ⟨⟨hmem, Metric.mem_ball.2 (hd1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩,
        hβd.trans_lt (hd1.trans_le (min_le_right _ _))⟩ hlogβ
    refine ⟨hmem, ⟨hh n, hh1 n, by have := hΔ n (Fin.succ (Fin.last p)); positivity, by linarith, fun ξ => (hb ξ).1, fun ξ => (hb ξ).2,
      fun ξ => Real.exp_pos _, fun ξ => (hrat ξ).trans ?_⟩⟩
    have hl := one_le_lamH (h n) ξ
    have h5 : |(ptU_58a x₀ (h n) (Δ n) u).2.2 - x₀.2.2| ≤ Δ n (Fin.succ (Fin.last p)) * (|t| + 1) := by rw [hβ]; exact hβt
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (zero_le_two (α := ℝ))) (show 0 ≤ lamH (h n) ξ by linarith)
    exact add_le_add (le_abs_self _) h6
  -- the given sets
  obtain ⟨B, ε, hB, hε0, hεt, hεl, hev⟩ := hU
  have hnear : NearSets_58a h (fun n u e ω => L e (ptU_58a x₀ (h n) (Δ n) u) ω) (fun n => {u | ptU_58a x₀ (h n) (Δ n) u ∈ U}) η₀
      (fun e ω => Real.exp (L e x₀ ω)) c₁ C₁' (2 * x₀.2.2) B (B * B) 𝒰 := by
    refine ⟨fun n => B * ε n, by simpa using hεt.const_mul B, ?_⟩
    filter_upwards [hev, hεl] with n hn hl u hu
    obtain ⟨h1, -, h2⟩ := hn u hu
    exact ⟨h1, ⟨hh n, hh1 n, mul_nonneg hB (hε0 n), by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hB,
      fun ξ => (hb ξ).1, fun ξ => (hb ξ).2, fun ξ => Real.exp_pos _, h2⟩⟩
  obtain ⟨Cb, C₁₀, hmain⟩ := nuis_clauses_58a T hH.H_compact hES hD hD0 hgrid (abs_nonneg C₀) zero_le_two hball hB (mul_nonneg hB hB)
    hnear hKc hKv hKH'
  refine ⟨A, _, _, T, Cb, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hmain C₁ hC₁
  exact ⟨a1, a2, a3, fun h1 h2 => a4 h1 fun n => (hst' n).2 h2⟩

/-- **`lem:pc-nuis`**, both smoothness settings. -/
theorem lem_pc_nuis_paper_58a : (type_of% @lem_pc_nuis_known_58a) ∧ (type_of% @lem_pc_nuis_unknown_58a) :=
  ⟨@lem_pc_nuis_known_58a, @lem_pc_nuis_unknown_58a⟩

end MLEJets.Bridge
