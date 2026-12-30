import Mathlib
import MLEJets.Bridge.QuadleakIContPath_53e
import MLEJets.Bridge.P1CorVerifyAMulti
import AsymptoticStats.RandomDesignFill

/-!
# Design (I): the random design satisfies the information-side hypotheses almost surely

Paper, proof of `prop:quad`, "Designs" step, design (I): `t₁, t₂, …` i.i.d. with a density bounded below on `D`;
almost surely the points are distinct, lie in `D`, and the fill distance on every compact `K ⊂ D°` is eventually
at most `n^{-1/d+o(1)}` (Borel–Cantelli), which is `ass:design`. Here, on `(ℕ → ℝ^d, ρ^{⊗ℕ})`:

* `iIndepFun_eval_53e`: the coordinates are independent with law `ρ`;
* `ae_injective_firstN_53e`: a.s. the first `n` points are distinct for every `n` (`ρ ≪ vol`);
* `ae_mem_firstN_53e`: a.s. every point lies in `D` (`ρ(Dᶜ) = 0`);
* **`ae_assDesign_53e`**: a.s. `ass:design` (`Part1Lower.AssDesign`) holds for `T_n = {t₁, …, t_n}`, from
  `iid_fill_ae_seq` (Borel–Cantelli) on an exhausting sequence of compacts of `D°` and `log(2r_n)/log n → -1/d`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Set
open scoped Topology

namespace MLEJets.QuadCoupR53e

open GaussianLean AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The coordinates of `ρ^{⊗ℕ}` are independent. -/
lemma iIndepFun_eval_53e (ρ : Measure E) [IsProbabilityMeasure ρ] :
    iIndepFun (fun (i : ℕ) (Θ : ℕ → E) => Function.eval i Θ) (Measure.infinitePi fun _ : ℕ => ρ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  congr
  funext i
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i).map_eq).symm

/-- Two distinct coordinates of `ρ^{⊗ℕ}` differ a.s. when `ρ ≪ vol`. -/
lemma ae_ne_53e (hd : 0 < d) {ρ : Measure E} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume) {i j : ℕ}
    (hij : i ≠ j) : ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), Θ i ≠ Θ j := by
  have := MLEJets.PolarR53e.nontrivial_freq_53e hd
  have hind := (iIndepFun_eval_53e ρ).indepFun hij
  have hmap : (Measure.infinitePi fun _ : ℕ => ρ).map (fun Θ => (Function.eval i Θ, Function.eval j Θ)) =
      ρ.prod ρ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).1 hind,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i).map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j).map_eq]
  have hdiag : (ρ.prod ρ) (diagonal E) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have h0 : ∀ x : E, ρ (Prod.mk x ⁻¹' diagonal E) = 0 := fun x => by
      have hs : Prod.mk x ⁻¹' diagonal E = {x} := by
        ext y; simp [mem_diagonal_iff, eq_comm]
      rw [hs]; exact hρac (measure_singleton x)
    simp [h0]
  have hpre : (Measure.infinitePi fun _ : ℕ => ρ)
      ((fun Θ => (Function.eval i Θ, Function.eval j Θ)) ⁻¹' diagonal E) = 0 := by
    rw [← Measure.map_apply (by fun_prop) measurableSet_diagonal, hmap, hdiag]
  rw [ae_iff]
  refine measure_mono_null (fun Θ hΘ => ?_) hpre
  simp only [mem_ofPred_eq, ne_eq, not_not] at hΘ
  simp [mem_diagonal_iff, Function.eval, hΘ]

/-- **A.s. distinct points**: for every `n`, the first `n` points of `ρ^{⊗ℕ}` are distinct. -/
theorem ae_injective_firstN_53e (hd : 0 < d) {ρ : Measure E} [IsProbabilityMeasure ρ] (hρac : ρ ≪ volume) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ n, Function.Injective (firstN_53e n Θ) := by
  have h : ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ i j : ℕ, i ≠ j → Θ i ≠ Θ j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact (ae_ne_53e hd hρac hij).mono fun Θ h _ => h
  filter_upwards [h] with Θ hΘ n a b hab
  by_contra hne
  exact hΘ a b (fun h => hne (Fin.ext h)) hab

/-- **A.s. points in `D`** when `ρ(Dᶜ) = 0`. -/
theorem ae_mem_firstN_53e {ρ : Measure E} [IsProbabilityMeasure ρ] {D : Set E} (hρD : ρ Dᶜ = 0) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ n (j : Fin n), firstN_53e n Θ j ∈ D := by
  have h : ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ i : ℕ, Θ i ∈ D := by
    rw [ae_all_iff]; intro i
    have hD : ∀ᵐ x ∂ρ, x ∈ D := by rw [ae_iff]; exact hρD
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i).quasiMeasurePreserving.ae hD
  filter_upwards [h] with Θ hΘ n j using hΘ j

/-- The exhausting compacts `K_m = {|x| ≤ m, dist(x, Dᶜ) ≥ 1/(m+1)}` of `D°`. -/
noncomputable def exhaust_53e (D : Set E) (m : ℕ) : Set E :=
  closedBall 0 m ∩ {x | 1 / ((m : ℝ) + 1) ≤ infDist x Dᶜ}

lemma isCompact_exhaust_53e (D : Set E) (m : ℕ) : IsCompact (exhaust_53e D m) :=
  (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))

lemma exhaust_subset_53e {D : Set E} (hDc : Dᶜ.Nonempty) (m : ℕ) : exhaust_53e D m ⊆ interior D := by
  intro x hx
  have hpos : 0 < infDist x Dᶜ := lt_of_lt_of_le (by positivity) hx.2
  have := (infDist_pos_iff_notMem_closure hDc).2 hpos
  rw [closure_compl] at this
  simpa using this

lemma exists_exhaust_53e {D : Set E} (hDc : Dᶜ.Nonempty) {K : Set E} (hK : IsCompact K) (hKD : K ⊆ interior D) :
    ∃ m, K ⊆ exhaust_53e D m := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨0, by simp [hK0]⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt (Dᶜ)).continuousOn
  have hε : 0 < infDist x₀ Dᶜ := by
    refine (infDist_pos_iff_notMem_closure hDc).1 ?_
    rw [closure_compl]; simpa using hKD hx₀
  obtain ⟨m, hm⟩ := exists_nat_ge (max R (1 / infDist x₀ Dᶜ))
  refine ⟨m, fun x hx => ⟨?_, ?_⟩⟩
  · exact closedBall_subset_closedBall (le_trans (le_max_left _ _) hm) (hR hx)
  · have h1 : infDist x₀ Dᶜ ≤ infDist x Dᶜ := hmin hx
    have h2 : 1 / ((m : ℝ) + 1) ≤ infDist x₀ Dᶜ := by
      have h3 : 1 / infDist x₀ Dᶜ ≤ m := le_trans (le_max_right _ _) hm
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h3
      nlinarith
    exact h2.trans h1

/-- The fill distance is at most `r` when every point of `K` is within `r` of the design. -/
lemma fillDist_le_53e {K : Set E} {n : ℕ} {y : Fin n → E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ K, ∃ i : Fin n, dist z (y i) ≤ r) : Part1Lower.fillDist K y ≤ r := by
  refine Real.sSup_le (fun v hv => ?_) hr
  obtain ⟨z, hz, rfl⟩ := hv
  obtain ⟨i, hi⟩ := h z hz
  exact (ciInf_le ⟨0, fun _ ⟨j, hj⟩ => hj ▸ dist_nonneg⟩ i).trans hi

/-- **A.s. `ass:design`** for the i.i.d. design with law `ρ ≥ c·vol|_D`. -/
theorem ae_assDesign_53e (hd : 0 < d) {ρ : Measure E} [IsProbabilityMeasure ρ] {D : Set E}
    (hDb : Bornology.IsBounded D) {c : ℝ} (hc : 0 < c) (hlow : ENNReal.ofReal c • volume.restrict D ≤ ρ) :
    ∀ᵐ Θ ∂(Measure.infinitePi fun _ : ℕ => ρ), Part1Lower.AssDesign D (fun n => firstN_53e n Θ) := by
  have := MLEJets.PolarR53e.nontrivial_freq_53e hd
  have hDc : Dᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ E (h ▸ hDb)
  have hfill := iid_fill_ae_seq (P := Measure.infinitePi fun _ : ℕ => ρ) hd.ne'
    (X := fun i Θ => Function.eval i Θ) (iIndepFun_eval_53e ρ) (fun i => measurable_pi_apply i)
    (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i).map_eq) hc hlow
    (isCompact_exhaust_53e D) (exhaust_subset_53e hDc)
  filter_upwards [hfill] with Θ hΘ K hK hKD
  obtain ⟨m, hKm⟩ := exists_exhaust_53e hDc hK hKD
  obtain ⟨L, hL, hev⟩ := hΘ m
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun n => Real.log (2 * radius d L n) / Real.log n + 1 / d, ?_, ?_⟩
  · have := (log_radius_div_log hd.ne' hL).add_const (1 / (d : ℝ))
    simpa using this
  filter_upwards [hev, eventually_ge_atTop 3] with n hn hn3
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn1
  have hr : 0 < 2 * radius d L n := by
    unfold radius; positivity
  have heq : (n : ℝ) ^ (-(1 / (d : ℝ)) + (Real.log (2 * radius d L n) / Real.log n + 1 / d)) =
      2 * radius d L n := by
    rw [show -(1 / (d : ℝ)) + (Real.log (2 * radius d L n) / Real.log n + 1 / d) =
      Real.log (2 * radius d L n) / Real.log n by ring, rpow_def_of_pos hn0,
      mul_div_cancel₀ _ hl.ne', exp_log hr]
  rw [heq]
  refine fillDist_le_53e hr.le fun z hz => ?_
  obtain ⟨i, hi, hd'⟩ := hn z (hKm hz)
  exact ⟨⟨i, hi⟩, hd'⟩

end MLEJets.QuadCoupR53e
