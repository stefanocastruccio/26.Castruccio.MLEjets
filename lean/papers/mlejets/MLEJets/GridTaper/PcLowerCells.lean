import MLEJets.GridTaper.PcLower
import GaussianLean.Lattice.BoxCells

/-!
# `lem:pc-lower` on the concrete lattice cells

`pc_lower_cells`: `MLEJets.PcLower.pc_lower` with the lattice cells of the paper: `Λ = aℤ^d` (`a = 2π/L`),
`K = Λ ∩ C_h^δ \ B(0,ρ)` (`GaussianLean.boxIdx d a ρ ((1-δ)π/h)`), cells `Q_k = k + a[-½,½)^d` of volume
`ν = ϖ = a^d`, `r_L = √d a`, the remainder `N = (C_h ∩ B(0,ρ+r_L)) ∪ (C_h^δ \ C_h^{δ+ah/2π})` and
`E_ρ = ∫_{C_h∩B(0,ρ+r_L)}(s² + m̄_v²)` as in the paper. The cell hypotheses of `pc_lower` (disjoint measurable cells
inside `C_h` for small `h`, volume, diameter, centres in `C_h^δ`, cover of `C_h^δ \ B(0,ρ)` up to `N`,
`∫_N m̄_v² ≤ E_ρ + C_N|v|²h` by (e4) and the slab volume `O(h^{1-d})`) are discharged; the term `C₂²C_Nh` is absorbed
into `ε_h`. Needs `δ ≤ 1/4` (as in the paper: the slab lies in `C_h \ C_h^{2δ}` and (e4) is used at `2δ ≤ 1/2`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace MLEJets.PcLower
open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Taper Matrix
open scoped Real
set_option autoImplicit false

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:pc-lower` on the lattice cells** of `Λ ∩ C_h^δ \ B(0,ρ)`. -/
theorem pc_lower_cells {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∃ Cδ, 0 ≤ Cδ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∀ a : ℝ, 0 < a → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R CR Cr η : ℝ), 0 ≤ R → 0 ≤ CR → 0 ≤ Cr → 0 < η → η ≤ 1 →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (ρ : ℝ)
        (σ : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)) → ℝ) (κ Tr : ℝ), 0 ≤ κ →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (Sinf : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)), ∀ ξ : E, ‖ξ‖ ≤ R →
            |s (lcPt d a k.1 + ξ) - s (lcPt d a k.1)| ≤
            CR * (envBar (fun a => Me a n) (fun a => Δ a n) v (lcPt d a k.1) *
              mEnv (hs n) 1 (WithLp.ofLp (lcPt d a k.1)))) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)), ∀ ξ : E, ‖ξ‖ ≤ √d * a →
            |s (lcPt d a k.1 + ξ) - s (lcPt d a k.1)| ≤
            Cr * (envBar (fun a => Me a n) (fun a => Δ a n) v (lcPt d a k.1) *
              mEnv (hs n) 1 (WithLp.ofLp (lcPt d a k.1)))) →
          (∀ k : ↥(boxIdx d a ρ ((1 - δ) * π / hs n)),
            σ k = sQ (F (hs n)) s (hs n) χ (lcPt d a k.1) / Nk (F (hs n)) (hs n) χ (lcPt d a k.1)) →
          GaussianLean.R1.TraceLowerBound κ (a ^ d) η Tr σ →
          κ *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * (∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) (ρ + √d * a),
                (s ω ^ 2 + envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2)) -
              η⁻¹ * (3 * (a ^ d * (boxIdx d a ρ ((1 - δ) * π / hs n)).card * (CM * Sinf * hs n ^ Mx) ^ 2))) ≤ Tr := by
  have hp := Real.pi_pos
  obtain ⟨Cδ, hCδ, H⟩ := pc_lower hF hχ hne hA hpos hlim henv hM0 hMc hΔ0 hC2
  refine ⟨Cδ, hCδ, fun δ hδ hδ4 a ha => ?_⟩
  have hsq := Real.sqrt_nonneg (d : ℝ)
  set rL := √d * a with hrL_def
  have hrL0 : 0 ≤ rL := by positivity
  obtain ⟨Cτ, hCτ, H2⟩ := H δ hδ (by linarith) rL hrL0
  refine ⟨Cτ, hCτ, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, H3⟩ := H2 Mx hMx
  refine ⟨CM, hCM, fun R CR Cr η hR hCR hCr hη hη1 => ?_⟩
  obtain ⟨ε, hε, H4⟩ := H3 R CR Cr η hR hCR hCr hη hη1
  -- the (e4) constants and `C_N`
  choose Ce4 hCe4 using fun b => (henv b).e4
  set Ce4s := ∑ b, |Ce4 b|
  have hCe4s : 0 ≤ Ce4s := Finset.sum_nonneg fun b _ => abs_nonneg _
  set CN := q * Ce4s ^ 2 * (d * a * (2 * π) ^ (d - 1))
  have hCN : 0 ≤ CN := by positivity
  refine ⟨fun n => C2 ^ 2 * CN * hs n + ε n, ?_, ?_⟩
  · simpa using (hlim.const_mul (C2 ^ 2 * CN)).add hε
  have hpos' : 0 < 2 * δ * π / a := by positivity
  filter_upwards [H4, hlim (Iic_mem_nhds hpos')] with n H5 hn
  set h := hs n
  have hh := hpos n
  set T := (1 - δ) * π / h with hT_def
  have hha : a / 2 ≤ δ * π / h := by
    have h1 : h ≤ 2 * δ * π / a := hn
    rw [le_div_iff₀ ha] at h1
    rw [le_div_iff₀ hh]; linarith
  have hT0 : 0 ≤ T := by
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have hTh : T + a / 2 ≤ π / h := by
    have e : π / h = T + δ * π / h := by simp only [T]; field_simp; ring
    linarith
  intro ρ σ κ Tr hκ0 v s Sinf hs_meas hsm hsinf hoscR hoscr hσ hTr
  set eb := envBar (fun b => Me b n) (fun b => Δ b n) v
  have heb0 : ∀ ω, 0 ≤ eb ω := envBar_nonneg (fun b => hM0 b n) (fun b => hΔ0 b n) v
  have hebc : Continuous eb := continuous_envBar (fun b => hMc b n) _ v
  set V := ∑ b, v b ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hcpt := isCompact_Ch (d := d) h
  have hChs : (Ch h : Set E) = sbox d (π / h) := rfl
  have hChds : (Chd h δ : Set E) = sbox d T := rfl
  -- the remainder set
  set N1 : Set E := Ch h ∩ Metric.ball (0 : E) (ρ + rL)
  set N2 : Set E := sbox d T \ sbox d (T - a / 2)
  set N := N1 ∪ N2
  have hN1m : MeasurableSet N1 := (measurableSet_Ch h).inter Metric.isOpen_ball.measurableSet
  have hN2m : MeasurableSet N2 := (sbox_measurableSet _).diff (sbox_measurableSet _)
  have hN2Ch : N2 ⊆ Ch h := fun ω hω => by
    rw [hChs]; exact sbox_mono (by linarith) hω.1
  have hNCh : N ⊆ Ch h := union_subset inter_subset_left hN2Ch
  -- integrability
  have hs2i : IntegrableOn (fun ω => s ω ^ 2) (Ch h) := by
    refine (integrableOn_const (C := Sinf ^ 2) hcpt.measure_lt_top.ne).mono'
      (hs_meas.pow_const 2).aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsinf ω) 2
  have heb2i : IntegrableOn (fun ω => eb ω ^ 2) (Ch h) := (hebc.pow 2).continuousOn.integrableOn_compact hcpt
  set Eρ := ∫ ω in N1, (s ω ^ 2 + eb ω ^ 2)
  have hsei : IntegrableOn (fun ω => s ω ^ 2 + eb ω ^ 2) N1 :=
    (hs2i.add heb2i).mono_set inter_subset_left
  have hEρ0 : 0 ≤ Eρ := setIntegral_nonneg hN1m fun ω _ => by positivity
  -- `∫_{C_h ∩ B(0,ρ)} s² ≤ E_ρ`
  have hρint : ∫ ω in Ch h ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ Eρ := by
    have hsub : Ch h ∩ Metric.ball (0 : E) ρ ⊆ N1 :=
      inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith))
    calc ∫ ω in Ch h ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ ∫ ω in N1, s ω ^ 2 :=
          setIntegral_mono_set (hs2i.mono_set inter_subset_left) (Eventually.of_forall fun ω => sq_nonneg _)
            (Eventually.of_forall hsub)
      _ ≤ Eρ := setIntegral_mono_on (hs2i.mono_set inter_subset_left) hsei hN1m fun ω _ => by
            have := sq_nonneg (eb ω); linarith
  -- `∫_N m̄_v² ≤ E_ρ + C_N|v|²h`
  have hNint : ∫ ω in N, eb ω ^ 2 ≤ Eρ + CN * V * h := by
    have hi1 : IntegrableOn (fun ω => eb ω ^ 2) N1 := heb2i.mono_set inter_subset_left
    have hi2 : IntegrableOn (fun ω => eb ω ^ 2) N2 := heb2i.mono_set hN2Ch
    have hU : ∫ ω in N, eb ω ^ 2 ≤ (∫ ω in N1, eb ω ^ 2) + ∫ ω in N2, eb ω ^ 2 := by
      rw [← integral_add_measure hi1 hi2]
      exact integral_mono_measure (Measure.restrict_union_le _ _) (Eventually.of_forall fun ω => sq_nonneg _)
        (hi1.integrable.add_measure hi2)
    have h1 : ∫ ω in N1, eb ω ^ 2 ≤ Eρ :=
      setIntegral_mono_on hi1 hsei hN1m fun ω _ => by have := sq_nonneg (s ω); linarith
    -- on the slab, (e4) at `2δ`
    have hbd : ∀ ω ∈ N2, eb ω ^ 2 ≤ q * V * Ce4s ^ 2 * h ^ d := by
      intro ω hω
      have hω' : WithLp.ofLp ω ∈ gridCube (d := d) h 0 \ gridCube h (2 * δ) := by
        have hm : ω ∈ (Ch h : Set E) \ Chd h (2 * δ) := by
          refine ⟨hN2Ch hω, fun h2 => hω.2 fun i => (h2 i).trans ?_⟩
          have e : (1 - 2 * δ) * π / h = T - δ * π / h := by simp only [T]; ring
          rw [e]; linarith
        rw [Ch_eq_preimage hh, Chd_eq_preimage hh] at hm; exact hm
      have heb : eb ω ≤ (∑ b, |v b|) * (Ce4s * h ^ ((d : ℝ) / 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hCe4 b (2 * δ) (by positivity) (by linarith) n _ hω').trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |Ce4 c|) (fun c _ => abs_nonneg _)
          (Finset.mem_univ b))
      have hcs : (∑ b, |v b|) ^ 2 ≤ q * V := by
        have := sq_sum_abs_mul_le v (fun _ => (1 : ℝ)); simpa using this
      have hhd : (h ^ ((d : ℝ) / 2)) ^ 2 = h ^ d := by
        rw [← Real.rpow_natCast (h ^ ((d : ℝ) / 2)), ← Real.rpow_mul hh.le,
          show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) by push_cast; ring, Real.rpow_natCast]
      calc eb ω ^ 2 ≤ ((∑ b, |v b|) * (Ce4s * h ^ ((d : ℝ) / 2))) ^ 2 :=
            pow_le_pow_left₀ (heb0 ω) heb 2
        _ = (∑ b, |v b|) ^ 2 * Ce4s ^ 2 * (h ^ ((d : ℝ) / 2)) ^ 2 := by ring
        _ ≤ q * V * Ce4s ^ 2 * h ^ d := by rw [hhd]; gcongr
    have hvol : volume.real N2 ≤ d * a * (2 * π / h) ^ (d - 1) := by
      have := volume_sbox_diff_le (d := d) (T := T) (b := a / 2) (by positivity) (by
        have : a / 2 ≤ δ * π / h := hha
        have e : T = (1 - δ) * π / h := rfl
        have : δ * π / h ≤ (1 - δ) * π / h := by
          apply div_le_div_of_nonneg_right _ hh.le; nlinarith
        linarith)
      refine this.trans ?_
      have hT2 : 2 * T ≤ 2 * π / h := by
        have : T ≤ π / h := by linarith
        have e : 2 * π / h = 2 * (π / h) := by ring
        linarith
      have := pow_le_pow_left₀ (by positivity) hT2 (d - 1)
      have e : 2 * (d : ℝ) * (a / 2) = d * a := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hfin2 : volume N2 ≠ ⊤ := (measure_mono hN2Ch).trans_lt hcpt.measure_lt_top |>.ne
    have h2 : ∫ ω in N2, eb ω ^ 2 ≤ CN * V * h := by
      calc ∫ ω in N2, eb ω ^ 2 ≤ ∫ ω in N2, q * V * Ce4s ^ 2 * h ^ d :=
            setIntegral_mono_on hi2 (integrableOn_const hfin2) hN2m hbd
        _ = volume.real N2 * (q * V * Ce4s ^ 2 * h ^ d) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ d * a * (2 * π / h) ^ (d - 1) * (q * V * Ce4s ^ 2 * h ^ d) :=
            mul_le_mul_of_nonneg_right hvol (by positivity)
        _ = CN * V * h := by
            simp only [CN]
            rcases Nat.eq_zero_or_pos d with hd | hd
            · subst hd; simp
            · have e : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd]
              rw [e, div_pow]
              have : h ^ (d - 1) ≠ 0 := by positivity
              field_simp
    linarith
  -- cells
  have hrL : a * √d / 2 ≤ rL := by simp only [rL]; nlinarith
  have hcov : (Chd h δ \ Metric.ball (0 : E) ρ) ⊆ (⋃ k : (boxIdx d a ρ T), latticeCell d a k.1) ∪ N := by
    intro ω hω
    have hωCh : ω ∈ (Ch h : Set E) := Chd_subset_Ch hh hδ.le hω.1
    rw [hChds] at hω
    rcases sbox_subset_cells (ρ := ρ) ha hrL hω with h1 | h1 | h1
    · obtain ⟨m, hm, hωm⟩ := mem_iUnion₂.1 h1
      exact Or.inl (mem_iUnion.2 ⟨⟨m, hm⟩, hωm⟩)
    · exact Or.inr (Or.inl ⟨hωCh, h1⟩)
    · exact Or.inr (Or.inr h1)
  have hcard : Fintype.card (boxIdx d a ρ T) = (boxIdx d a ρ T).card := Fintype.card_coe (boxIdx d a ρ T)
  have H6 := H5 (K := (boxIdx d a ρ T)) σ κ Tr hκ0 (fun k => latticeCell d a k.1)
    (fun k => lcPt d a k.1) (a ^ d) ρ N (fun k => latticeCell_measurableSet a _)
    (fun k _ l _ hkl => latticeCell_disjoint ha fun e => hkl (Subtype.ext e))
    (fun k => (cell_subset_sbox ha k.2).trans (by rw [hChs]; exact sbox_mono hTh)) (by positivity)
    (fun k => latticeCell_real_volume ha _) (fun k => latticeCell_volume_lt_top ha _)
    (fun k => by rw [hChds]; exact ((mem_boxIdx ha _).1 k.2).1)
    (fun k ω hω => (norm_sub_lcPt_le ha hω).trans hrL) (hN1m.union hN2m) hNCh hcov v s Sinf Eρ CN hs_meas hsm
    hsinf hoscR hoscr hσ hCN hNint hEρ0 hρint hTr
  rw [hcard] at H6
  refine le_trans (le_of_eq ?_) H6
  ring

end MLEJets.PcLower
