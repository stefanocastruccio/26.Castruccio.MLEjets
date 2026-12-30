import Mathlib
import MLEJets.Bridge.StratDesign_53i

/-!
# `n/N^d ≍ n^{1-a}` for the two quadrature designs

Paper: `supp/part1.tex`, Corollary `cor:quad`: the products are stated in terms of `n/N^d` with `N = h^{-a}`, and
`n/N^d ≍ n^{1-a}`.

* **`designI_ratio_53s`** (design (I), `h = n^{-1/d}`): `n/((n^{-1/d})^{-a})^d = n^{1-a}` exactly, for `n > 0`.
* **`strat_ratio_53s`** (design (II), `n = #cells`): `#cells/(h^{-a})^d ∼ |D̄|^a · #cells^{1-a}`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Asymptotics Set
open scoped Topology

namespace MLEJets.NRateR53s

open MLEJets.StratInfoR53i

variable {d : ℕ}

/-- Design (I): with `h = n^{-1/d}` and `N = h^{-a}`, `n/N^d = n^{1-a}`. -/
theorem designI_ratio_53s (hd : 0 < d) (a : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ) = (n : ℝ) ^ (1 - a) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, Real.rpow_sub hx, Real.rpow_one]
  congr 2
  field_simp

/-- Design (II): with `n = #cells` and `N = h^{-a}`, `n/N^d ∼ |D̄|^a n^{1-a}`. -/
theorem strat_ratio_53s {D : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝[>] 0)) (a : ℝ) :
    (fun m => ((stratCells_53i D (h m)).ncard : ℝ) / (h m ^ (-a)) ^ (d : ℝ)) ~[atTop]
      fun m => (volume (closure D)).toReal ^ a * ((stratCells_53i D (h m)).ncard : ℝ) ^ (1 - a) := by
  set V := (volume (closure D)).toReal
  obtain ⟨hn, hr⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  have hpos : ∀ᶠ m in atTop, 0 < h m := hh self_mem_nhdsWithin
  have hnpos : ∀ᶠ m in atTop, 0 < (stratCells_53i D (h m)).ncard := hn.eventually_gt_atTop 0
  have hlim : Tendsto (fun m => (h m ^ (-(d : ℝ)) / ((stratCells_53i D (h m)).ncard / V)) ^ (-a)) atTop
      (𝓝 1) := by
    have := (Real.continuousAt_rpow_const 1 (-a) (Or.inl one_ne_zero)).tendsto.comp hr
    rw [Real.one_rpow] at this
    exact this
  apply isEquivalent_of_tendsto_one
  refine hlim.congr' ?_
  filter_upwards [hpos, hnpos] with m hm hnm
  have hnR : (0 : ℝ) < (stratCells_53i D (h m)).ncard := by exact_mod_cast hnm
  set n : ℝ := ((stratCells_53i D (h m)).ncard : ℝ)
  simp only [Pi.div_apply]
  have e1 : (h m ^ (-a)) ^ (d : ℝ) = (h m ^ (-(d : ℝ))) ^ a := by
    rw [← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le]; ring_nf
  have hq : 0 < h m ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hm _
  rw [e1, Real.div_rpow hq.le (div_pos hnR hvol).le, Real.rpow_neg hq.le, Real.rpow_neg (div_pos hnR hvol).le,
    Real.div_rpow hnR.le hvol.le, Real.rpow_sub hnR, Real.rpow_one]
  have h1 : 0 < (h m ^ (-(d : ℝ))) ^ a := Real.rpow_pos_of_pos hq _
  have h2 : 0 < n ^ a := Real.rpow_pos_of_pos hnR _
  have h3 : 0 < V ^ a := Real.rpow_pos_of_pos hvol _
  field_simp
  rfl

end MLEJets.NRateR53s
