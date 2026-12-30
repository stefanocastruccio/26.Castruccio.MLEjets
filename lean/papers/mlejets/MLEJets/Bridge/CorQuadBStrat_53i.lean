import Mathlib
import MLEJets.Bridge.CorQuadStratInfo_53i
import MLEJets.Bridge.CorQuadBDesignI_53e

/-!
# `cor:quad`(b): `(I_n)_{jj}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on designs (I) and (II)

Paper, `cor:quad`(b): "for a coordinate of order `γ_j < d/2`, `(I_n)_{jj} ≤ Cn^{1-2γ_j/d}` for every design, so
`(I_n)_{jj}V_j ≤ C(n/N^d)^{1-2γ_j/d}` on designs (I) and (II)" (proof of `prop:quad`(c), via `gd-cor:rates`(b) =
`designs_paper_F5`(ii)).

* `cdInfoAt_53i`: the information of the model record `C₀` (stage `m`) on one design; `info_withDesign_53i`:
  locality;
* `eventually_le_of_subseq_53i`: an eventual bound `u ≤ C g(n)` along a countably generated filter follows from
  the same along all subsequences with strictly increasing `n`;
* **`cor_quad_b_upper_designI_53i`**: design (I) (in fact any design sequence of `n` points in `D`);
* **`cor_quad_b_upper_strat_53i`**: design (II), every realization of the stratified points.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.StratInfoR53i

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.PolarR53e MLEJets.QuadCoupR53e
open AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The model record `C₀` with one design `y` (of `k` points) at every stage. -/
def withOneDesign_53i {q : ℕ} {N : Type*} (C₀ : MLEJets.Bridge.P1CovData q N d) {k : ℕ} (y : Fin k → E) :
    MLEJets.Bridge.P1CovData q N d :=
  { C₀ with K := fun _ => k, x := fun _ => y }

/-- The information of the model at stage `m` on the design `y`. -/
noncomputable def cdInfoAt_53i {q : ℕ} {N : Type*} (C₀ : MLEJets.Bridge.P1CovData q N d)
    (hpos : ∀ n u η ω, 0 < C₀.F n u η ω) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (m : ℕ)
    {k : ℕ} (y : Fin k → E) (hy : Function.Injective y) : Matrix (Fin q) (Fin q) ℝ :=
  ((withOneDesign_53i C₀ y).toCovData (fun _ => hy) hpos DrE).info m C₀.η0

lemma info_withDesign_53i {q : ℕ} {N : Type*} (C₀ : MLEJets.Bridge.P1CovData q N d)
    (hpos : ∀ n u η ω, 0 < C₀.F n u η ω) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (x : ∀ n, Fin n → E) (hx : ∀ n, Function.Injective (x n)) (m : ℕ) :
    ((withDesign_53e C₀ x).toCovData hx hpos DrE).info m C₀.η0 = cdInfoAt_53i C₀ hpos DrE m (x m) (hx m) :=
  rfl

lemma cdInfoAt_congr_53i {q : ℕ} {N : Type*} (C₀ : MLEJets.Bridge.P1CovData q N d)
    (hpos : ∀ n u η ω, 0 < C₀.F n u η ω) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (m : ℕ)
    {k : ℕ} {y y' : Fin k → E} (h : y = y') (hy : Function.Injective y) (hy' : Function.Injective y') :
    cdInfoAt_53i C₀ hpos DrE m y hy = cdInfoAt_53i C₀ hpos DrE m y' hy' := by
  subst h; rfl

/-- **Eventual bounds through subsequences.** -/
theorem eventually_le_of_subseq_53i {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ}
    (hn : Tendsto n l atTop) {u : ι → ℝ} {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m)
    (H : ∀ φ : ℕ → ι, Tendsto φ atTop l → StrictMono (n ∘ φ) → ∃ C, ∀ᶠ k in atTop, u (φ k) ≤ C * g (n (φ k))) :
    ∃ C, ∀ᶠ i in l, u i ≤ C * g (n i) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  have hpick : ∀ k : ℕ, ∃ i, i ∈ s k ∧ k ≤ n i ∧ (k : ℝ) * g (n i) < u i := fun k => by
    have h1 := hcon k
    have h2 : ∀ᶠ i in l, i ∈ s k ∧ k ≤ n i :=
      (show ∀ᶠ i in l, i ∈ s k from hs.mem k).and (hn.eventually_ge_atTop k)
    obtain ⟨i, hi, hi'⟩ := (h1.and_eventually h2).exists
    exact ⟨i, hi'.1, hi'.2, by simpa using hi⟩
  choose φ hφs hφn hφu using hpick
  have hφl : Tendsto φ atTop l := hs.tendsto hφs
  have hφN : Tendsto (n ∘ φ) atTop atTop := tendsto_atTop_mono hφn tendsto_id
  obtain ⟨ψ, hψ, hmono⟩ := strictMono_subseq_of_tendsto_atTop hφN
  obtain ⟨C, hC⟩ := H (φ ∘ ψ) (hφl.comp hψ.tendsto_atTop) hmono
  obtain ⟨k, hk⟩ := (hC.and ((hψ.tendsto_atTop).eventually_ge_atTop ⌈C⌉₊)).exists
  have h1 := hφu (ψ k)
  have h2 : C ≤ (ψ k : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hk.2)
  have h3 : C * g (n (φ (ψ k))) ≤ (ψ k : ℝ) * g (n (φ (ψ k))) := mul_le_mul_of_nonneg_right h2 (hg _)
  have h4 := hk.1
  simp only [Function.comp_apply] at h4
  linarith

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), upper bound, design (II), every realization**: for a coordinate of order `γ_j < d/2`,
`(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, `n = #{j : Q_j ⊆ D}`, `I_n` the information of the model on the
stratified design `(T j)_{Q_j ⊆ D}`. -/
theorem cor_quad_b_upper_strat_53i {J : ℕ} {b e : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj)
    -- the domain and the cell sizes, one realization
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i) (T : ι → (Fin d → ℤ) → E) (hT : ∀ i j, cube (h i) j ⊆ D → T i j ∈ cube (h i) j)
    {V : ι → ℝ} (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j)
    -- the model (`designs_paper_F5`), coordinate `bI` of order `γ_j`
    {s : Fin q → E → ℝ} {γI Acoef : Fin q → ℝ}
    (C₀ : MLEJets.Bridge.P1CovData q N d) {βI : ℝ} (hE : Part1Lower.AssEllipP d C₀.f0 βI)
    (hS : Part1Lower.AssScoreRegjet d q C₀.f0 s γI Acoef) (hpos : ∀ n u η ω, 0 < C₀.F n u η ω)
    (hFeven : ∀ n u ω, C₀.F n u C₀.η0 (-ω) = C₀.F n u C₀.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C₀.F n (t • Pi.single b 1) C₀.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)} {δU Cs : ℝ} (hδU : 0 < δU)
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δU → ∀ ω,
      HasFDerivAt (fun v => C₀.F n v C₀.η0 ω / C₀.f0 ω - 1) (DrE n u C₀.η0 ω) u)
    (hscb : ∀ n a (t : ℝ), |t| < δU → ∀ ω,
      |DrE n (t • Pi.single a 1) C₀.η0 ω (Pi.single a 1)| * C₀.f0 ω ≤ Cs * C₀.F n (t • Pi.single a 1) C₀.η0 ω)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1) (bI : Fin q) (hγb : γI bI = γ j) :
    ∃ C, ∀ᶠ i in l,
      cdInfoAt_53i C₀ hpos DrE (stratCells_53i D (h i)).ncard (stratDesign_53i D (h i) (T i))
          (stratInj_53i hDb hhpos hT i) bI bI * V i ≤
        C * (((stratCells_53i D (h i)).ncard : ℝ) / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV
  have hp : 0 ≤ 1 - 2 * γ j / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hdR]; linarith
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  set n : ι → ℕ := fun i => (stratCells_53i D (h i)).ncard
  set y : ∀ i, Fin (n i) → E := fun i => stratDesign_53i D (h i) (T i)
  have hy : ∀ i, Function.Injective (y i) := stratInj_53i hDb hhpos hT
  have hyD : ∀ i k, y i k ∈ D := fun i k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos i)) (hT i) k
  have hfill := assDesignAlong_strat_53i hd hDb hfr hvol hh T hT
  -- the information bound `(I_n)_{bb} ≤ C n^{1-2γ_j/d}`, through full design sequences
  obtain ⟨Cu, hCu⟩ := eventually_le_of_subseq_53i (u := fun i => cdInfoAt_53i C₀ hpos DrE (n i) (y i) (hy i) bI bI)
    (g := fun m => (m : ℝ) ^ (1 - 2 * γ j / d)) hn (fun m => by positivity) (by
      intro φ hφ hmono
      obtain ⟨x, hx, hxD, -, hxy⟩ := exists_full_design_53i hd hDb hfr hvol hy hyD hfill hφ hmono
      obtain ⟨-, -, -, hup, -⟩ := Part1Lower.designs_paper_F5 (C := withDesign_53e C₀ x) hd hE hS hx hpos hFeven
        hsD hδU hC1 hscb hDb hfr hvol (fun n => rfl) hxD τ hτ
      have hb : γI bI < (d : ℝ) / 2 := by rw [hγb]; exact hj
      obtain ⟨Cb, hCb⟩ := hup bI hb
      refine ⟨Cb, ?_⟩
      filter_upwards [(hn.comp hφ).eventually_ge_atTop 1] with k hk
      have h1 : cdInfoAt_53i C₀ hpos DrE (n (φ k)) (x (n (φ k))) (hx _) bI bI ≤
          Cb * ((n (φ k) : ℕ) : ℝ) ^ (1 - 2 * γI bI / d) := (hCb (n (φ k)) hk).1
      rw [cdInfoAt_congr_53i C₀ hpos DrE _ (hxy k) (hx _) (hy _), hγb] at h1
      exact h1)
  -- combine with `V_j ∼ K N^{-(d-2γ_j)}`
  have hf : ∀ᶠ i in l, 0 < (h i ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh self_mem_nhdsWithin] with i hi
    exact rpow_pos_of_pos (rpow_pos_of_pos hi _) _
  have hb := MLEJets.Quad.bounds_of_isEquivalent hKpos hf hV'
  refine ⟨max Cu 0 * (2 * K), ?_⟩
  filter_upwards [hCu, hb, hh self_mem_nhdsWithin, hn.eventually_ge_atTop 1] with i hi hVb hhi hn1
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast hn1
  have hN : 0 < h i ^ (-a) := rpow_pos_of_pos hhi _
  have hV0 : 0 ≤ V i := le_trans (by have := hVb.1; nlinarith [hf]) hVb.1
  have hIi : cdInfoAt_53i C₀ hpos DrE (n i) (y i) (hy i) bI bI ≤ max Cu 0 * (n i : ℝ) ^ (1 - 2 * γ j / d) :=
    hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact MLEJets.Quad.quad_c_upper hn0 hN hdR hV0 (le_max_right _ _) hIi hVb.2

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), upper bound, design (I)** — in fact for every design sequence `T_n` of `n` distinct points of
`D` (so for every realization of design (I)): for a coordinate of order `γ_j < d/2`,
`(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, `h = n^{-1/d}`, `N = h^{-a}`. -/
theorem cor_quad_b_upper_designI_53i {J : ℕ} {b e : Fin (J + 1) → E → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, V n = L ^ (d : ℝ) / (Dvol * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n k, x n k ∈ D)
    {s : Fin q → E → ℝ} {γI Acoef : Fin q → ℝ}
    (C₀ : MLEJets.Bridge.P1CovData q N d) {βI : ℝ} (hE : Part1Lower.AssEllipP d C₀.f0 βI)
    (hS : Part1Lower.AssScoreRegjet d q C₀.f0 s γI Acoef) (hpos : ∀ n u η ω, 0 < C₀.F n u η ω)
    (hFeven : ∀ n u ω, C₀.F n u C₀.η0 (-ω) = C₀.F n u C₀.η0 ω)
    (hsD : ∀ n b ω, HasDerivAt (fun t : ℝ => Real.log (C₀.F n (t • Pi.single b 1) C₀.η0 ω)) (s b ω) (0 : ℝ))
    {DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)} {δU Cs : ℝ} (hδU : 0 < δU)
    (hC1 : ∀ n (u : Fin q → ℝ), ‖u‖ < δU → ∀ ω,
      HasFDerivAt (fun v => C₀.F n v C₀.η0 ω / C₀.f0 ω - 1) (DrE n u C₀.η0 ω) u)
    (hscb : ∀ n a (t : ℝ), |t| < δU → ∀ ω,
      |DrE n (t • Pi.single a 1) C₀.η0 ω (Pi.single a 1)| * C₀.f0 ω ≤ Cs * C₀.F n (t • Pi.single a 1) C₀.η0 ω)
    (τ : Fin q) (hτ : ∀ ω, s τ ω = 1) (bI : Fin q) (hγb : γI bI = γ j) :
    ∃ C, ∀ᶠ n : ℕ in atTop,
      ((withDesign_53e C₀ x).toCovData hx hpos DrE).info n C₀.η0 bI bI * V n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hh := tendsto_hIid_53e hd
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV
  obtain ⟨-, -, -, hup, -⟩ := Part1Lower.designs_paper_F5 (C := withDesign_53e C₀ x) hd hE hS hx hpos hFeven
    hsD hδU hC1 hscb hDb hfr hvol (fun n => rfl) hxD τ hτ
  have hb' : γI bI < (d : ℝ) / 2 := by rw [hγb]; exact hj
  obtain ⟨Cb, hCb⟩ := hup bI hb'
  have hf : ∀ᶠ n : ℕ in atTop, 0 < (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh self_mem_nhdsWithin] with n hn
    exact rpow_pos_of_pos (rpow_pos_of_pos hn _) _
  have hb := MLEJets.Quad.bounds_of_isEquivalent hKpos hf hV'
  refine ⟨max Cb 0 * (2 * K), ?_⟩
  filter_upwards [hb, hh self_mem_nhdsWithin, eventually_ge_atTop 1, hf] with n hVb hhn hn1 hfn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : 0 < ((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a) := rpow_pos_of_pos hhn _
  have hV0 : 0 ≤ V n := le_trans (by positivity) hVb.1
  have h1 := (hCb n hn1).1
  rw [hγb] at h1
  have hIi : ((withDesign_53e C₀ x).toCovData hx hpos DrE).info n C₀.η0 bI bI ≤
      max Cb 0 * (n : ℝ) ^ (1 - 2 * γ j / d) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact MLEJets.Quad.quad_c_upper hn0 hN hdR hV0 (le_max_right _ _) hIi hVb.2

end MLEJets.StratInfoR53i
