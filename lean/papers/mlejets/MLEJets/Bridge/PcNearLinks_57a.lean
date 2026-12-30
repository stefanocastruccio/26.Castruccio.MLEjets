import MLEJets.Bridge.PcNearK_57a
import MLEJets.Bridge.GridCentNuisAllHypU_51j

/-!
# `lem:pc-near`: the near-region hypotheses with a general constant `C₀` (57a)

The lemmas behind `centNuis_allHyp_paperU_51j` (there `C₀ = 1` and a `β`-clip on `Θ`, `Θ'`) for every near constant
`K > 0` and with no condition on `β` over `Θ`, `Θ'`: on the near set `|β-β₀| < K/log(1/h) → 0`, so the clip of the
representation holds there for small `h`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnNearK

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

section Dl

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The near region lies in `cnNearU_K K`** for small `h`; the `β`-clip follows from `|β-β₀| < K/log(1/h)`. -/
theorem P3near_sub_cnNear_57a (htend : Tendsto h atTop (𝓝 0)) (K : ℝ) (M : P3Model (p + 2) r) {iβ : Fin (p + 2)}
    (hiβ : iβ = Fin.succ (Fin.last p)) (hMΔ : ∀ n, M.Δ n (Fin.succ (Fin.last p)) = Δ n (Fin.succ (Fin.last p)))
    {Lh : ℕ → ℝ} (hLh : ∀ n, Lh n = Real.log (1 / h n)) (calU : ℕ → Set (P3Vec (p + 2)))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) :
    ∀ᶠ n in atTop, ∀ u ∈ P3near M iβ Lh K calU n,
      u.ofLp ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm K n := by
  subst hiβ
  filter_upwards [hcalU, centClip_ev_57a (hH.E η0 hH.η0_mem) hh htend K,
    (tendsto_log_inv_atTop hh htend).eventually_gt_atTop 0] with n hn hcl hpos u hu
  have h2 : |M.Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < K / Lh n := hu.2
  rw [hMΔ, hLh] at h2
  have h3 : |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ K :=
    ((lt_div_iff₀ hpos).1 h2).le
  exact ⟨hn u hu.1, hcl _ h3, h3⟩

/-- **`P3GridNearLink` for `cnGridU`** on `centU Θ` (`Θ` inside the domain of `centModel`). -/
theorem cnGrid_nearLink_57a (Θ : Set (Jet p))
    (hΘ : ∀ x ∈ Θ, x ∈ U) (A : P3Atoms (p + 2) r N)
    (htend : Tendsto h atTop (𝓝 0))
    (hscale : Tendsto (fun n => Δ n (iBeta p) * Real.log (1 / h n)) atTop (𝓝 0)) :
    P3GridNearLink (cnGridU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Θ A) (iBeta p)
      (fun n => Real.log (1 / h n)) (centU x₀ Θ h Δ) where
  Δ_nonneg n a := (hΔ n a).le
  Lh_pos := by
    filter_upwards [htend.eventually (gt_mem_nhds one_pos)] with n hn
    exact Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  scale := by
    refine hscale.congr fun n => ?_
    show _ = |Δ n (iBeta p)| * _
    rw [abs_of_pos (hΔ n _)]
  Kiii hK C0 hC0 := by
    obtain ⟨c, C1, hc, hev⟩ := hK C0 hC0
    refine ⟨c, C1, hc, ?_⟩
    filter_upwards [hev] with n hn u hu
    obtain ⟨hu, hβ⟩ := hu
    set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
    set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b) with hv
    have hΔp := hΔ n
    have hvb : ∀ b, v b - ofJet x₀ b = Δ n b * u b := fun b => by
      simp [hv]
    have hβ' : |(jetOf v).2.2 - x₀.2.2| ≤ C0 / Real.log (1 / h n) := by
      have e : (jetOf v).2.2 - x₀.2.2 = Δ n (iBeta p) * u (iBeta p) := by
        rw [← hvb, ofJet_beta]; rfl
      rw [e]; exact hβ
    have hcent : cent x₀.2.2 (h n) v ∈ Θ := hu
    have key := hn v hcent hβ'
    have hu' : (WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / Δ n a : P3Vec (p + 2)) = u := by
      ext b
      simp only [PiLp.toLp_apply]
      rw [hvb, mul_div_cancel_left₀ _ (hΔp b).ne']
    rw [hu'] at key
    have hpt : S0.pt n u = v := rfl
    have hmem : S0.pt n u ∈ S0.Θ' n := by
      rw [hpt]
      exact hΘ _ hcent
    show c * ‖u‖ ^ 2 - C1 ≤ p3RInt _ _ n u
    unfold p3RInt
    rw [cnSlice_fuN_of_memU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hmem,
      cnSlice_fuN_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm, hpt]
    exact key

/-- **`P3PcKSpec` (`hspec`) for the centred model with nuisance**: on the near region `|Δ_ββu_β| < 1/log(1/h)`,
`cΣₙ(0,η₀) ≤ Σₙ(u,η₀) ≤ CΣₙ(0,η₀)` (range of `f_{u,h}/f_{0,h}` at `η₀`, `centModel_l2Rep_range`). -/
theorem cnGrid_pcKSpecK_57a {K : ℝ} (hK0 : 0 < K) (Θ : Set (Jet p)) (A : P3Atoms (p + 2) r N) (htend : Tendsto h atTop (𝓝 0))
    (S : ℕ → Set (P3Vec (p + 2))) :
    P3PcKSpec (cnGridU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Θ A)
      (fun n u => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η0)
      (P3near ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) K S) := by
  set M := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0 with hMdef
  intro _
  have he0 := cnH_mem hH.η0_mem η0
  obtain ⟨c, C, hc, hcC, hr⟩ := centModelU_l2Rep_range_K (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0)
    (hKη _ he0) N η0 Δ noise h m hΔ hh hh1 hm K hK0.le
  refine ⟨c, C, hc, ?_⟩
  have he : 0 < cmEps d x₀ := by have := (hH.E η0 hH.η0_mem).decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (2 * K / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu v
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL2 : 2 * K / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨-, hβ⟩ := hu
  have hβL : |Δ n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) ≤ K :=
    ((lt_div_iff₀ hLpos).1 hβ).le
  have hβε : |Δ n (iBeta p) * WithLp.ofLp u (iBeta p)| < cmEps d x₀ / 2 := by
    have h1L : K / Real.log (1 / h n) < cmEps d x₀ / 2 := by
      rw [div_lt_iff₀ hLpos]
      rw [div_lt_iff₀ he] at hL2
      linarith
    have : |Δ n (iBeta p) * WithLp.ofLp u (iBeta p)| < K / Real.log (1 / h n) := by
      have h0 : |Δ n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) < K :=
        (lt_div_iff₀ hLpos).1 hβ
      rw [lt_div_iff₀ hLpos]; exact h0
    linarith
  have hpt : ∀ ω, c * M.toFoldCov.F n 0 η0 ω ≤ M.toFoldCov.F n u η0 ω ∧
      M.toFoldCov.F n u η0 ω ≤ C * M.toFoldCov.F n 0 η0 ω := by
    intro ω
    obtain ⟨h1, h2⟩ := hr n (WithLp.ofLp u) hβε hβL M.DrN (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0)
      (fun _ _ => 0) η0 (ω, 0)
    have hF0 : 0 < M.toFoldCov.F n 0 η0 ω := M.F_zero_pos n ω
    have e : 1 + (M.l2Rep M.DrN (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) = M.toFoldCov.F n u η0 ω / M.toFoldCov.F n 0 η0 ω := by
      show 1 + (M.toFoldCov.F n (WithLp.toLp 2 (WithLp.ofLp u)) η0 ω / M.toFoldCov.F n 0 M.toFoldCov.η0 ω - 1) = _
      rw [WithLp.toLp_ofLp, add_sub_cancel]; rfl
    have h1' : c ≤ 1 + (M.l2Rep M.DrN (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) := h1
    have h2' : 1 + (M.l2Rep M.DrN (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) ≤ C := h2
    rw [e] at h1' h2'
    exact ⟨(le_div_iff₀ hF0).1 h1', (div_le_iff₀ hF0).1 h2'⟩
  have hi : ∀ w, Integrable ((GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
      (M.toFoldCov.F n w η0)) := fun w =>
    (integrable_indicator_iff (GaussianLean.TaperGrid.measurableSet_Ch _)).2 (M.toFoldCov.F_int n w η0)
  have hind : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ), (∀ ω, a ω ≤ k * b ω) → ∀ ω,
      (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator a ω ≤
        k * (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator b ω := fun a b k hab ω => by
    by_cases hω : ω ∈ (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hab ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hind' : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ), (∀ ω, k * b ω ≤ a ω) → ∀ ω,
      k * (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator b ω ≤
        (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator a ω := fun a b k hab ω => by
    by_cases hω : ω ∈ (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hab ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hlo := GaussianLean.dot_specCov_le (M.toFoldCov.x n) ((hi 0).const_mul c) (hi u)
    (hind' _ _ c fun ω => (hpt ω).1) v
  have hhi := GaussianLean.dot_specCov_le (M.toFoldCov.x n) (hi u) ((hi 0).const_mul C)
    (hind _ _ C fun ω => (hpt ω).2) v
  rw [GaussianLean.specCov_const_mul] at hlo hhi
  erw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **`P3PcSymbNear` (`hsymb`) for the centred model with nuisance** on `P3near(2, centU Θ')` (`Θ' ⊆ U ∩ B(ϑ₀,1)`):
`∂_ur_u` at `η₀` exists and `|∂_{u_a}r_u| ≤ C_bΔ_aaM^h_a` (`centModel_ratio_bounds_K` with `K₀ = 2` on the slice at
`η₀`), one `C_b` for all atoms. -/
theorem cnGrid_pcSymbNearK_57a {K : ℝ} (hK0 : 0 < K) (Θ : Set (Jet p)) (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ A : P3Atoms (p + 2) r N,
      P3PcSymbNear (cnGridU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Θ A) h
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).fuN
        (fun n v ω => (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))
        (fun n a ω => centEnv γ (h n) a ω) Cb
        (P3near ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
          (iBeta p) (fun n => Real.log (1 / h n)) K (centU x₀ Θ' h Δ)) := by
  set M := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0 with hMdef
  have he0 := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, hCb, hR⟩ := centModelU_ratio_bounds_K (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 Δ
    noise h m hΔ hh hh1 hm K hK0.le
  refine ⟨Cb, hCb, fun A _ => ?_⟩
  have he : 0 < cmEps d x₀ := by have := (hH.E η0 hH.η0_mem).decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (2 * K / cmEps d x₀))
  filter_upwards [hLev] with n hn ω _
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 2 * K / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨(M.F_zero_pos n (WithLp.toLp 2 ω)).ne', fun v hv => ?_⟩
  obtain ⟨hvU, hvβ⟩ := hv
  have hvβ' : |Δ n (iBeta p) * v (iBeta p)| < K / Real.log (1 / h n) := by
    exact hvβ
  have hβL : |Δ n (iBeta p) * v (iBeta p)| * Real.log (1 / h n) ≤ K :=
    ((lt_div_iff₀ hLpos).1 hvβ').le
  have h2L : K / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  have hmem : M.pt n (WithLp.toLp 2 v) ∈ M.Θ' n := hΘ' _ hvU
  have hvε : |Δ n (iBeta p) * v (iBeta p)| < cmEps d x₀ / 2 := hvβ'.trans h2L
  refine ⟨?_, fun a => (hR n v hmem hvε hβL (WithLp.toLp 2 ω, 0)).1 a⟩
  exact centModelU_r_hasFDerivAt (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 Δ noise h m hΔ hh hh1
    hm (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0) n v hmem (WithLp.toLp 2 ω, 0)

end Dl

section Kl

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

set_option maxHeartbeats 1600000 in
/-- **`hlow` for `centNuisCovU`** normed by `Δ_h` of `L₀ = L η₀` (any grid structure `G`). -/
theorem cnGrid_pcKLowerFromK_57a {K : ℝ} (hK0 : 0 < K) (hUc : Convex ℝ U) {L0 : Jet p → (Fin d → ℝ) → ℝ} (hL0 : L (cnH H η0 η0) = L0)
    (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω))
    (hΔ : ∀ n a, 0 < centDelta Dd L0 x₀ h n a)
    (Θ : Set (Jet p)) (hΘ : Θ ⊆ U) {Cs : ℝ} (hCs : 0 < Cs) (A : P3Atoms (p + 2) r N)
    (G : P3Grid ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel A)) :
    P3PcKLowerFrom G h (centSliceU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm η0).fuN
      (fun n u => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.Sig n u
        (centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.η0)
      (p3mbar ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel A).Δ
        (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) K (centU x₀ Θ h (centDelta Dd L0 x₀ h))) := by
  subst hL0
  have he0 := cnH_mem hH.η0_mem η0
  set S0 := centSliceU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1 hm η0
  let A0 := P3Atoms.triv (p + 2) r N
  have hgrad := centRGradNearK_57a (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 none h m hh
    hh1 hm hΔ Θ A0 hK0 hUc htend hΘ
  have hlow0 := centPcKLowerFromK_57a (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 none h m
    hh hh1 hm hΔ Θ A0 hK0 hUc hd htend hDm hDd hDd0 hDf hgrid hG hΘ hCs hgrad
  unfold P3PcKLowerFrom P3PcKLower at hlow0 ⊢
  intro _ hint _
  have h1 := hlow0 (hKη _ he0)
  set M0 := cgMU (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 none h m hh hh1 hm hΔ
  have eΔ0 : ((M0.toFoldCov.toCovData.toModel A0).Δ) = centDelta Dd (L (cnH H η0 η0)) x₀ h := rfl
  have eΔ1 : ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel
      A).Δ = centDelta Dd (L (cnH H η0 η0)) x₀ h := rfl
  have eU : P3near (M0.toFoldCov.toCovData.toModel A0) (iBeta p) (fun n => Real.log (1 / h n)) K
      (centU x₀ Θ h (centDelta Dd (L (cnH H η0 η0)) x₀ h)) =
      P3near ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel
        A) (iBeta p) (fun n => Real.log (1 / h n)) K (centU x₀ Θ h (centDelta Dd (L (cnH H η0 η0)) x₀ h)) := by
    unfold P3near; rw [eΔ0, eΔ1]
  have eM : p3mbar (d := d) (M0.toFoldCov.toCovData.toModel A0).Δ (fun n a ω => centEnv γ (h n) a ω) Cs =
      p3mbar (d := d) ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1
        hm).toCovData.toModel A).Δ (fun n a ω => centEnv γ (h n) a ω) Cs := by rw [eΔ0, eΔ1]
  have eF : S0.fuN = M0.fuN := rfl
  rw [eU, eM] at h1
  rw [eF] at hint ⊢
  have h2 := h1 hint
  have h3 := h2 (hKη _ he0)
  obtain ⟨κ, hκ, hk⟩ := h3
  refine ⟨κ, hκ, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hk ε hε
  refine ⟨C, hC.mono fun n hn u hu => ?_⟩
  have h4 := hn u hu
  have hS0 : (fun n u => M0.toFoldCov.toCovData.Sig n u η0) = (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) := rfl
  rw [hS0] at h4
  have h4' : κ * (p3RInt h M0.fuN n u - ε * ‖u‖ ^ 2 - C) ≤ p3TrE (N := N) (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) n u := h4
  have hS1 : (fun n u => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1
      hm).toCovData.Sig n u (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1
      hm).toCovData.η0) = (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) := rfl
  rw [hS1]
  exact h4'

end Kl

set_option maxHeartbeats 1600000 in
/-- **`Local nobs` and (F5) for the centred model with nuisance** (atoms `cnJAtoms_KU K … Cr Cn A0`, `Cr ≥ C₀`). -/
theorem cnJ_localF5K_57a {K : ℝ} (hK0 : 0 < K) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) :
    ∃ C₀ : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (Cn : ℝ) (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ),
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU K hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs ∧
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU K hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5 := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C3, hRS⟩ := cnRepJ_remlSideU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨C3, fun Cr hCr Cn A0 nobs => ?_⟩
  have rs := hRS Cr hCr
  obtain ⟨C5, h5, -⟩ := cnRepJ_nuisPack_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm K hK0.le
    (γ := γ) hDd hDd0 hgrid' Cr
  have hΓn := (centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2
    hΓ (cnJAtoms_KU K hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).1
  obtain ⟨hL, hF5, -⟩ := P3CovData.l2Local_of_localM
    (D := (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG))
    ((cnNuisAtoms_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm K (γ := γ) Cr Cn A0).withL2Spec
      (cnJRepU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr))
    (R := cnJRepU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr) (dl := d) rfl rfl
    (centNuisRep_whitensU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
      (DrJ := cnDrU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm)
      (D2rJ := cnD2rU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm)
      (MeJ := cnMe (γ := γ) (centDelta Dd (L ηs) x₀ h) h Cr) (ρJ := l2RhoD h))
    rs.loc rs.reg rs.Mm h5 nobs hΓ hΓn
  exact ⟨hL, hF5⟩


end cnNearK

section allHyp

variable {d q r : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {G : P3Grid M} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- All the hypotheses of `sec:lk-hyp` on the near region (every `C₀ ≥ 1`), from (P), the local hypotheses, (F5), the
global verification and the near-region links (the body of `p3HypPcNear_of_link`). -/
theorem allHyp_near_57a {C0 : ℝ} (hC0 : 1 ≤ C0) {calU U : ℕ → Set (P3Vec q)} (hc : P3IsCovAt M Sig dSig)
    (LN : P3GridNearLink G iβ Lh U) (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) {H H1 : Set (P3Vec r)}
    (hP : M.HypP calU U H H) (hL : M.Local nobs) (hF5 : M.HypF5)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh C0 U)) (hAu : G.AssABunif) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    M.AllHyp nobs (P3near M iβ Lh (2 * C0) calU) (P3near M iβ Lh C0 U) H H1 := by
  have hPn := hypP_near (hP.with_H1 hH1 hcl hne) LN.scale LN.Lh_pos (C0 := C0) (by linarith)
  obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob hAu hH
  exact ⟨hPn, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN,
    hypK_near hc LN LK hP hC0 hsymb hCs henv hraw hlow hspec hAu hKiii, hB⟩

end allHyp

end MLEJets.Bridge
