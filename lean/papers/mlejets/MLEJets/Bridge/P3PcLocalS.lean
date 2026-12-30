import MLEJets.Bridge.P3CentLocalM
import MLEJets.Bridge.P3L2LocalFull
import GaussianLean.Lattice.FoldRatioTwoSided
import GaussianLean.Lattice.LogIntegrals

/-!
# `lem:pc-local`, E–G case (unknown smoothness), in paper form

Paper: `supp/part3.tex`, `lem:pc-local`, branch "Assumptions E–G in centred coordinates".

* `centDelta_beta_le_rpow`, `centDelta_beta_log_sq_tendsto_zero`: from the envelope system (`GridEnvSys`, clause
  `e4` at a point of the boundary layer, `Λ̄_h ≥ 1`) `Δ_ββ ≤ Ch^{d/2}`, hence `Δ_ββ log²(1/h) → 0` (`d ≥ 1`).
* `ThG`, `tendsto_ThG`: `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)} → ∞` for any positive `Δₙ → 0`.
* `centModel_l2Rep_range`: two-sided bounds `c ≤ f_{u,h}/f_{0,h} ≤ C` for the centred model whenever
  `|Δ_ββu_β|log(1/h) ≤ 1` (`abs_log_centRatio_le`, `foldRatio_two_sided`).
* `hypF1_l2Spec_of_range`: (F1) for the spectral atoms read on an `L²` representation from such a range bound.
* `l2Rep_vol_norm`, `centModel_l2Rep_hF5`: (F5) for the `L²(C_h)` representation of `centModel` with radius
  `ρ = |ω|_∞` (Christoffel bound `Π ≤ C₀` and `νₙ{|ω|_∞ ≤ A} ≤ 2(2A)^d`).
* `P3_lem_pc_local_S`: **`lem:pc-local`, E–G case**: (P), (F1) on `𝒰_h = {|u| ≤ T_h}` and, under the proviso
  `Γₙ → Γ ≻ 0`, (F2)–(F4), (E), (F5), (B) at `η₀`, for a suitable `C_1`, from Assumptions E, F, G (first part), the
  log-scale structure and the setting.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.TaperGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### `Δ_ββ ≤ Ch^{d/2}` from the envelope system -/

/-- `Δ_ββ ≤ Ch^{d/2}` (`e4` of the envelope system of `Λ̄_h`, at `ω = (π/h,…,π/h)`; `Λ̄_h ≥ 1`). -/
theorem centDelta_beta_le_rpow {γ : Fin p → ℝ} {h : ℕ → ℝ} (hd : 1 ≤ d) (hh : ∀ n, 0 < h n)
    {Δ : ℕ → Fin (p + 2) → ℝ} {A : ℝ} (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) A) :
    ∃ C, ∀ n, Δ n (Fin.succ (Fin.last p)) ≤ C * h n ^ ((d : ℝ) / 2) := by
  obtain ⟨C, hC⟩ := (hES (Fin.succ (Fin.last p))).e4
  refine ⟨C, fun n => ?_⟩
  have hpi : 0 < π / h n := div_pos pi_pos (hh n)
  have hmem : (fun _ : Fin d => π / h n) ∈ gridCube (d := d) (h n) 0 \ gridCube (h n) (1 / 2) := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun hm => ?_⟩
    · simp only [sub_zero, one_mul]; linarith
    · simp only [sub_zero, one_mul]; exact le_rfl
    · have := hm.2 ⟨0, hd⟩
      simp only at this
      have : π / h n ≤ (1 - 1 / 2) * π / h n := this
      rw [mul_div_assoc] at this
      linarith
  have h1 := hC (1 / 2) (by norm_num) le_rfl n _ hmem
  simp only [centEnv_beta] at h1
  have hL := one_le_LambdaBar (h n) (dualLattice (d := d) (h n)) (fun _ => π / h n)
  nlinarith [hΔ0 n (Fin.succ (Fin.last p))]

/-- `Δ_ββ log²(1/h) → 0` (`d ≥ 1`, `h → 0`). -/
theorem centDelta_beta_log_sq_tendsto_zero {γ : Fin p → ℝ} {h : ℕ → ℝ} (hd : 1 ≤ d) (hh : ∀ n, 0 < h n)
    (htend : Tendsto h atTop (𝓝 0)) {Δ : ℕ → Fin (p + 2) → ℝ} {A : ℝ} (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) A) :
    Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := centDelta_beta_le_rpow hd hh hΔ0 hES
  have hh' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlim := ((tendsto_rpow_mul_log_sq hd2).comp hh').const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => mul_nonneg (hΔ0 n _) (sq_nonneg _)) (fun n => ?_) hlim
  have e : Real.log (1 / h n) ^ 2 = Real.log (h n) ^ 2 := by
    rw [one_div, Real.log_inv, neg_sq]
  rw [e]
  simp only [Function.comp]
  calc Δ n (Fin.succ (Fin.last p)) * Real.log (h n) ^ 2 ≤ C * h n ^ ((d : ℝ) / 2) * Real.log (h n) ^ 2 :=
        mul_le_mul_of_nonneg_right (hC n) (sq_nonneg _)
    _ = C * (h n ^ ((d : ℝ) / 2) * Real.log (h n) ^ 2) := by ring

/-! ### `T_h` -/

/-- `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)}`. -/
noncomputable def ThG {q : ℕ} (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  min ((⨆ a, Δ n a) ^ (-(1 : ℝ) / 2)) (Real.log (1 / h n))

/-- `T_h → ∞` when `hₙ → 0` and `0 < Δₙ → 0` (`q ≥ 1`). -/
lemma tendsto_ThG {q : ℕ} (hq : 0 < q) {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} (hΔp : ∀ n a, 0 < Δ n a)
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) :
    Tendsto (ThG Δ h) atTop atTop := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsup : Tendsto (fun n => ⨆ a, Δ n a) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      (hΔp n ⟨0, hq⟩).trans_le (le_ciSup (Set.finite_range _).bddAbove _)⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun a =>
      (hΔ a).eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
    refine ⟨N, fun n hn => ?_⟩
    have hle : (⨆ a, Δ n a) ≤ ε / 2 := ciSup_le fun a => hN n hn a
    have hpos : 0 < ⨆ a, Δ n a := (hΔp n ⟨0, hq⟩).trans_le (le_ciSup (Set.finite_range _).bddAbove _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  have h1 : Tendsto (fun n => (⨆ a, Δ n a) ^ (-(1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 : ℝ) / 2 < 0)).comp hsup
  have hh' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hh⟩
  have h2 : Tendsto (fun n => Real.log (1 / h n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')
  exact tendsto_atTop.2 fun b => ((h1.eventually_ge_atTop b).and (h2.eventually_ge_atTop b)).mono
    fun n h => le_min h.1 h.2

/-- On `{|u| ≤ T_h}`: `|Δ_ββu_β|log(1/h) ≤ 1` eventually (from `Δ_ββ log²(1/h) → 0`, `T_h ≤ log(1/h)`). -/
lemma ThG_beta_small {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {Δ : ℕ → Fin (p + 2) → ℝ}
    (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hlim : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : P3Vec (p + 2)) (ThG Δ h n),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 := by
  filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with n hn u hu
  rw [mem_closedBall_zero_iff] at hu
  have hl : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  have hT : ThG Δ h n ≤ Real.log (1 / h n) := min_le_right _ _
  have hub : |u (Fin.succ (Fin.last p))| ≤ Real.log (1 / h n) := by
    have := PiLp.norm_apply_le u (Fin.succ (Fin.last p))
    rw [Real.norm_eq_abs] at this
    linarith
  rw [abs_mul, abs_of_nonneg (hΔ0 n _)]
  have hΔ := hΔ0 n (Fin.succ (Fin.last p))
  calc Δ n (Fin.succ (Fin.last p)) * |u (Fin.succ (Fin.last p))| * Real.log (1 / h n)
      ≤ Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) * Real.log (1 / h n) := by gcongr
    _ = Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) ^ 2 := by ring
    _ ≤ 1 := hn

/-! ### (F1) for the spectral atoms read on an `L²` representation -/

/-- **(F1)** on `Sₙ` at `H = {η₀}` for the spectral atoms read on `R`, from a two-sided range bound for
`1 + r_{u,η₀}` on `Sₙ` (`Nₙ > 0`). -/
theorem hypF1_l2Spec_of_range {q r : ℕ} {X : Type*} [MeasurableSpace X] {D : P3CovData q r}
    (hN : ∀ n, 0 < D.N n) (A : P3Atoms q r D.N) (R : L2Rep q (P3Vec r) D.N X) (dl : ℕ)
    (Sig : ∀ n, (Fin q → ℝ) → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) (S : ℕ → Set (P3Vec q))
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n))
    (hr : ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ x, c ≤ 1 + R.r n u.ofLp D.η0 x ∧ 1 + R.r n u.ofLp D.η0 x ≤ C) :
    (D.toModel ((A.withL2Spec R).withL2Local R dl Sig)).HypF1 S {D.η0} := by
  obtain ⟨hspec, hnorm⟩ := R.specOn_of_range (𝒰 := fun n => {v | WithLp.toLp 2 v ∈ S n}) (H := {D.η0}) hcC hrm
    (hr.mono fun n hn v hv η hη x => by rw [Set.mem_singleton_iff.1 hη]; exact hn _ hv x)
  refine ⟨c, max C (max (C - 1) (1 - c)), hc, ?_⟩
  filter_upwards [hspec, hnorm] with n hs hn u hu η hη
  have : Nonempty (Fin (D.N n)) := ⟨⟨0, hN n⟩⟩
  have hs' := hs u.ofLp hu η hη
  refine ⟨le_ciInf fun i => (hs' i).1, ciSup_le fun i => (hs' i).2.trans (le_max_left _ _),
    (hn u.ofLp hu η hη).trans (le_max_right _ _)⟩

/-! ### The centred model: range, measurability, (F5) -/

/-- `νₙ{|ω|_∞ ≤ A} ≤ 2(2A)^d` for the `L²(C_h)` representation of a `P3FoldModelN` with radius `|ω|_∞`. -/
lemma P3FoldModelN.l2Rep_vol_norm {q r : ℕ} (M : P3FoldModelN q r d) (Dr D2r Me) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (M.l2Rep Dr D2r Me (fun _ x => ‖WithLp.ofLp x.1‖)).ν n
        {x | (M.l2Rep Dr D2r Me (fun _ x => ‖WithLp.ofLp x.1‖)).ρ n x ≤ A} ≤
      ENNReal.ofReal (2 * 2 ^ d * A ^ d) := by
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hS : MeasurableSet {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} := measurableSet_le hof.norm measurable_const
  show csMeas (volume.restrict (Ch (M.h n) : Set E)) {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} ≤ _
  have hpre : ∀ i : Fin 2, (fun ω : E => (ω, i)) ⁻¹' {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} =
      WithLp.ofLp ⁻¹' Metric.closedBall (0 : Fin d → ℝ) A := fun i => by
    ext ω; simp
  have hone : ∀ i : Fin 2, (volume.restrict (Ch (M.h n) : Set E)).map (fun ω : E => (ω, i))
      {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} ≤ ENNReal.ofReal ((2 * A) ^ d) := fun i => by
    rw [Measure.map_apply (GaussianLean.L2CosSin.emb i).measurable hS, hpre]
    refine (Measure.restrict_le_self _).trans ?_
    rw [(PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
      Real.volume_pi_closedBall _ hA, Fintype.card_fin]
  unfold csMeas
  rw [FunLike.coe_add, Pi.add_apply]
  calc _ ≤ ENNReal.ofReal ((2 * A) ^ d) + ENNReal.ofReal ((2 * A) ^ d) := add_le_add (hone 0) (hone 1)
    _ = ENNReal.ofReal (2 * 2 ^ d * A ^ d) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_pow]; ring_nf

section centPc

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b in
/-- **`centModel_l2Rep_range` with `|Δ_ββu_β|log(1/h) ≤ K₀`** (any `K₀ ≥ 0`): `c ≤ f_{u,h}/f_{0,h} ≤ C`. -/
theorem centModel_l2Rep_range_K (K0 : ℝ) (hK0 : 0 ≤ K0) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ K0 →
      ∀ Dr D2r Me ρ η x,
      c ≤ 1 + ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).r n u η x ∧
      1 + ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).r n u η x ≤ C := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c0, C0, hc0, -, hb⟩ := assE_sup hE
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K K0 hF hU hUc hx₀ hLS
  have hdec := hE.decay
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - cmEps d x₀ := by unfold cmEps; linarith
  obtain ⟨c, C, hc, hcC, hR⟩ := foldRatio_two_sided (K := 2 * K0) hc0 (fun η => (hb η).1) (fun η => (hb η).2) he₀
    (by linarith) has C₀
  refine ⟨c, C, hc, hcC, fun n u hu Dr D2r Me ρ η x => ?_⟩
  set v := M.ptS n (WithLp.toLp 2 u)
  have hv : v ∈ cmTheta d x₀ U (h n) := M.ptS_mem n _
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ K0 := by
    by_cases hpt : M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n
    · have ev : v = M.pt n (WithLp.toLp 2 u) := ite_eq_left hpt
      have hpt' : ∀ i, WithLp.ofLp (M.pt n (WithLp.toLp 2 u)) i =
          WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) i + Δ n i * u i := fun i => rfl
      have jβ : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) = x₀.2.2 := by simp [ofJet]
      have e3 : (jetOf v).2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
        rw [ev]; simp only [jetOf, hpt', jβ]; ring
      rw [e3]; exact hu
    · have ev : v = M.ϑ0 := ite_eq_right hpt
      have : (jetOf v).2.2 - x₀.2.2 = 0 := by
        rw [ev]; show (jetOf (ofJet x₀)).2.2 - x₀.2.2 = 0; simp
      rw [this, abs_zero, zero_mul]; exact hK0
  set δ := (jetOf v).2.2 - x₀.2.2
  have hδε : |δ| < cmEps d x₀ / 2 := hv.2
  have hlog := hC₀ (h n) (hh n) (hh1 n) v hv hδ
  have hb' := hR (h n) (hh n) (hh1 n) (2 * |δ|) (by positivity) (by linarith) (by linarith)
    (fun η => Real.exp (L (cent x₀.2.2 (h n) v) η)) (fun η => Real.exp_pos _) hlog (WithLp.ofLp x.1)
  have hF0 : M.toFoldCov.F n 0 M.toFoldCov.η0 = foldE (h n) (fun ω => Real.exp (L x₀ ω)) := by
    rw [M.toFoldCov_F_zero]
    congr 1; funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  have e : 1 + (M.l2Rep Dr D2r Me ρ).r n u η x = foldSum (h n) (fun η => Real.exp (L (cent x₀.2.2 (h n) v) η))
      (WithLp.ofLp x.1) / foldSum (h n) (fun ω => Real.exp (L x₀ ω)) (WithLp.ofLp x.1) := by
    show 1 + (M.toFoldCov.F n (WithLp.toLp 2 u) η x.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 - 1) = _
    rw [hF0, add_sub_cancel]
    rfl
  rw [e]; exact hb'

/-- **Two-sided range of `1 + r_u = f_{u,h}/f_{0,h}`** for the centred model whenever `|Δ_ββu_β|log(1/h) ≤ 1`
(the folded form of `|log(F^c(·;ϑ^c)/f)| ≤ C₀ + 2|β-β₀|Λ_h`), one `c, C` for all `n`, `u`, `η`, factors,
envelopes and radii. -/
theorem centModel_l2Rep_range :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 →
      ∀ Dr D2r Me ρ η x,
      c ≤ 1 + ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).r n u η x ∧
      1 + ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).r n u η x ≤ C := by
  apply centModel_l2Rep_range_K (K0 := 1) (hK0 := zero_le_one)

end centPc

/-! ### `lem:pc-local`, E–G case, paper form -/

/-- **`lem:pc-local`, E–G case (unknown smoothness), paper form.** For the centred model `F^c(·;ϑ^c) = f_{A_hϑ^c}`
(`centModel`, no noise coordinate) with the paper's norming `Δ_h = diag(J_h)^{-1/2}` (`centDelta`), base point the
truth with no nuisance (`H = {η₀}`), `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)}`, `𝒰_h = {|u| ≤ T_h}`,
`U_h = {|u| ≤ T_h - √q}`: for a suitable `C_1` (here `max(C_b,1)`, envelopes `M_a = C_1Δ_aaM^h_a`), with the atoms
read on the `L²(C_h)` representation with radius `|ω|_∞`, (P) and (F1) on `𝒰_h` hold, and, under the lemma's
proviso `Γₙ → Γ ≻ 0`, (F2)–(F4), (E), (F5) and (B) at `η₀`. Hypotheses: Assumption E (`hE`), Assumption F (`hF`,
on a convex open `U ∋ ϑ₀`), the first part of Assumption G (`hG`), the log-scale structure (`hLS`), and the setting:
`d ≥ 1`, the grid `x_j = hm_j ∈ D` (`D` bounded, `|D̄| > 0`, `Nₙ > 0`), `0 < h ≤ 1`, `h → 0`. -/
theorem P3_lem_pc_local_S {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ} (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (A : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      let M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) none h m
        (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => max Cb 1 * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let P := M.toFoldCov.toCovData.toModel ((A.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
      P.HypP (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n))
          (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n - √((p + 2 : ℕ) : ℝ))) {P.η0} {P.η0} ∧
        P.HypF1 (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n)) {P.η0} ∧
        (Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) → P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0) := by
  obtain ⟨Cb, hCb, hLoc⟩ := centModel_localM_paper hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hd htend hDd
    hDd0 hgrid hG
  refine ⟨Cb, hCb, ?_⟩
  intro M R P
  have hΔp := centDelta_pos hF hd hh hh1 hDd0 hG
  have hΔ0 : ∀ n a, 0 ≤ centDelta Dd L x₀ h n a := fun n a => (hΔp n a).le
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔp hcD (fun n a => rfl) hCG
  -- (P)
  have hP := hypP_balls P (tendsto_ThG (by omega) hΔp hh htend (centDelta_tendsto_zero hΔ0 hES))
  -- regularity and measurability
  have hMm : ∀ (n : ℕ) (a : Fin (p + 2)), Measurable (fun ω : Fin d → ℝ => centEnv γ (h n) a ω) :=
    fun n a => (continuous_centEnv (hh n) a).measurable
  have hReg : R.Reg := M.l2Rep_reg_env (max Cb 1) hMm (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  -- (F1)
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) none h m
    hΔp hh hh1 hm
  have hF1 : P.HypF1 (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n)) {P.η0} :=
    hypF1_l2Spec_of_range (D := M.toFoldCov.toCovData) hN A R d _ _ hc hcC (fun n u η => hReg.1 n u)
      ((ThG_beta_small hh hh1 hΔ0 (centDelta_beta_log_sq_tendsto_zero hd hh htend hΔ0 hES)).mono
        fun n hn u hu x => hr n u.ofLp (hn u hu) _ _ _ _ _ x)
  refine ⟨hP, hF1, fun hΓn => ?_⟩
  -- (F5)
  obtain ⟨c0, C0, hc0, -, hb⟩ := hE.bounds
  obtain ⟨Aω, hAω, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2Rep_chrW_bounded hf0 hc0 (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hAω (fun η => (hg η).1) (fun η => (hg η).2.2)
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have h5 : R.HF5 (C₀ * max (2 * 2 ^ d) 1) d := R.hF5_of_chrW hC₀ d (fun n => hof.norm)
    (Eventually.of_forall fun n x => hchr _ _ _ _ n x)
    (Eventually.of_forall fun n A hA => M.l2Rep_vol_norm _ _ _ n (zero_le_one.trans hA))
  -- assembly
  have hW : R.WhitensCov M.toFoldCov.toCovData.SigU M.sqrtW :=
    P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
      (hWW := M.sqrtW_mul)
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable
  exact P3CovData.l2Local_of_localM (A.withL2Spec R) rfl rfl hW (hLoc _) hReg hMm' h5 nobs hΓ hΓn

end MLEJets.Bridge
