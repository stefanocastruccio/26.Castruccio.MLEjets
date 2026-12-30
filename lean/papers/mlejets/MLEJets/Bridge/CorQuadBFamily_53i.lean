import Mathlib
import MLEJets.Bridge.CorQuadBStratLower_53i

/-!
# `cor:quad`(b), the every-design upper bound for the family's information, both designs

`cor:quad`(b): "`(I_n)_{jj} ≤ Cn^{1-2γ_j/d}` for every design, so `(I_n)_{jj}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on designs
(I) and (II)", here for the information `I_n = Iθ` of a `P1ScoreFamily` (the model of `cor:verify`, the same object
as in `cor_quad_b_strat_d_53i`), from the Bessel bound `I_{n,aa} ≤ CJ_{n,a}` (`Iθ_diag_le_Jm`, every design in a
bounded `D`) and `J_{n,a} ≤ Cn^{1-2γ_a/d}` (`Jm_le_53i`).

* **`info_upper_any_53i`**: `(I_n)_{aa} ≤ C K_n^{1-2γ_a/d}` for every design sequence in a bounded `D`;
* **`cor_quad_b_upper_designI_fam_53i`**: design (I) (any design sequence of `n` points);
* **`cor_quad_b_upper_strat_fam_53i`**: design (II), every realization (through full design sequences).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set Asymptotics
open scoped Topology

namespace MLEJets.StratInfoR53i

open GaussianLean MLEJets.Bridge AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.QuadCoupR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **`(I_n)_{aa} ≤ C K_n^{1-2γ_a/d}` for every design** of `K_n ≥ 1` distinct points of a bounded `D`. -/
theorem info_upper_any_53i (P : P1ScoreFamily q N d) (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ D)
    (a : Fin q) (hγ : P.γ a < d / 2) :
    ∃ C, ∀ n, 1 ≤ K n → P.Iθ K x hx n a a ≤ C * (K n : ℝ) ^ (1 - 2 * P.γ a / d) := by
  obtain ⟨CI, hCI, hIle⟩ := P.Iθ_diag_le_Jm hd hDb hx hxD
  obtain ⟨CJ, hCJ⟩ := Jm_le_53i P hd a (P.γ_nonneg a) hγ
  refine ⟨CI * max CJ 0, fun n hn => ?_⟩
  have hK0 : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hn
  have h3 : P.Jm K n a ≤ max CJ 0 * (K n : ℝ) ^ (1 - 2 * P.γ a / d) :=
    (hCJ K n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc P.Iθ K x hx n a a ≤ CI * P.Jm K n a := hIle n hn a
    _ ≤ CI * (max CJ 0 * (K n : ℝ) ^ (1 - 2 * P.γ a / d)) := mul_le_mul_of_nonneg_left h3 hCI.le
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), upper bound, design (I), for the family's information**: for every design sequence of `n`
distinct points of `D`, `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, `h = n^{-1/d}`, `N = h^{-a}`. -/
theorem cor_quad_b_upper_designI_fam_53i (P : P1ScoreFamily q N d) {J : ℕ} {b e : Fin (J + 1) → E → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, V n = L ^ (d : ℝ) / (Dvol * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    {D : Set E} (hDb : Bornology.IsBounded D)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n k, x n k ∈ D)
    (bI : Fin q) (hγb : P.γ bI = γ j) :
    ∃ C, ∀ᶠ n : ℕ in atTop, P.Iθ (fun n => n) x hx n bI bI * V n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hh := tendsto_hIid_53e hd
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV
  obtain ⟨Cb, hCb⟩ := info_upper_any_53i P hd hDb hx hxD bI (by rw [hγb]; exact hj)
  have hf : ∀ᶠ n : ℕ in atTop, 0 < (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh self_mem_nhdsWithin] with n hn
    exact rpow_pos_of_pos (rpow_pos_of_pos hn _) _
  have hb := MLEJets.Quad.bounds_of_isEquivalent hKpos hf hV'
  refine ⟨max Cb 0 * (2 * K), ?_⟩
  filter_upwards [hb, hh self_mem_nhdsWithin, eventually_ge_atTop 1] with n hVb hhn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : 0 < ((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a) := rpow_pos_of_pos hhn _
  have hV0 : 0 ≤ V n := le_trans (by positivity) hVb.1
  have h1 := hCb n hn1
  rw [hγb] at h1
  have hIi : P.Iθ (fun n => n) x hx n bI bI ≤ max Cb 0 * (n : ℝ) ^ (1 - 2 * γ j / d) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact MLEJets.Quad.quad_c_upper hn0 hN hdR hV0 (le_max_right _ _) hIi hVb.2

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), upper bound, design (II), for the family's information, every realization**:
`(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, `I_n` the information of `P` on the stratified design. -/
theorem cor_quad_b_upper_strat_fam_53i (P : P1ScoreFamily q N d) {J : ℕ} {b e : Fin (J + 1) → E → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i) (T : ι → (Fin d → ℤ) → E) (hT : ∀ i j, cube (h i) j ⊆ D → T i j ∈ cube (h i) j)
    {V : ι → ℝ} (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j)
    (bI : Fin q) (hγb : P.γ bI = γ j) :
    ∃ C, ∀ᶠ i in l,
      designInfo_53i P (stratDesign_53i D (h i) (T i)) (stratInj_53i hDb hhpos hT i) bI bI * V i ≤
        C * (((stratCells_53i D (h i)).ncard : ℝ) / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  set n : ι → ℕ := fun i => (stratCells_53i D (h i)).ncard
  set y : ∀ i, Fin (n i) → E := fun i => stratDesign_53i D (h i) (T i)
  have hy : ∀ i, Function.Injective (y i) := stratInj_53i hDb hhpos hT
  have hyD : ∀ i k, y i k ∈ D := fun i k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos i)) (hT i) k
  have hfill := assDesignAlong_strat_53i hd hDb hfr hvol hh T hT
  obtain ⟨Cu, hCu⟩ := eventually_le_of_subseq_53i (u := fun i => designInfo_53i P (y i) (hy i) bI bI)
    (g := fun m => (m : ℝ) ^ (1 - 2 * γ j / d)) hn (fun m => by positivity) (by
      intro φ hφ hmono
      obtain ⟨x, hx, hxD, -, hxy⟩ := exists_full_design_53i hd hDb hfr hvol hy hyD hfill hφ hmono
      obtain ⟨Cb, hCb⟩ := info_upper_any_53i P hd hDb hx hxD bI (by rw [hγb]; exact hj)
      refine ⟨Cb, ?_⟩
      filter_upwards [(hn.comp hφ).eventually_ge_atTop 1] with k hk
      have h1 := hCb (n (φ k)) hk
      rw [Iθ_eq_designInfo_53i, designInfo_congr_53i P (hxy k) (hx _) (hy _), hγb] at h1
      exact h1)
  have hf : ∀ᶠ i in l, 0 < (h i ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh self_mem_nhdsWithin] with i hi
    exact rpow_pos_of_pos (rpow_pos_of_pos hi _) _
  have hb := MLEJets.Quad.bounds_of_isEquivalent hKpos hf hV'
  refine ⟨max Cu 0 * (2 * K), ?_⟩
  filter_upwards [hCu, hb, hh self_mem_nhdsWithin, hn.eventually_ge_atTop 1] with i hi hVb hhi hn1
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast hn1
  have hN : 0 < h i ^ (-a) := rpow_pos_of_pos hhi _
  have hV0 : 0 ≤ V i := le_trans (by positivity) hVb.1
  have hIi : designInfo_53i P (y i) (hy i) bI bI ≤ max Cu 0 * (n i : ℝ) ^ (1 - 2 * γ j / d) :=
    hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact MLEJets.Quad.quad_c_upper hn0 hN hdR hV0 (le_max_right _ _) hIi hVb.2

end MLEJets.StratInfoR53i
