import MLEJets.IIDInputs
import GaussianLean.Traces.DesignInfoMeasurable
import GaussianLean.Traces.GramChristoffel

/-!
# `prop:gdconc` for the concrete information of a random design (round 25d)

On `ℝ^d` (`Freq d`), `f > 0` integrable, score `s` measurable with `|s| ≤ B`. The information of the design
`T = {x_1, …, x_n}` (as a set: repeated points count once) in direction `s` is
`Z(T) = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` (`GaussianLean.infoSet`), and the efficient information when the only other
coordinate estimated is the scale (`s_τ ≡ 1`) is `Z^eff(T) = min_c Z_{s-c}(T) = Z - (tr Σ⁻¹Σ̇)²/(2n)`
(`GaussianLean.effSet`; `effFin_le`, `effFin_eq`).

* `designHyp_freq`: the standing hypotheses (`Σ ≻ 0` for distinct points: `specCov_posDef`);
* `gdconc_boundedDiff_info`: replacing one point changes `Z` by at most `B² ≤ 3/2B²`;
  `gdconc_boundedDiff_eff`: `Z^eff` by at most `4B² = 3/2·(2B)²·(2/3) ≤ 3/2(B+C)²` with `C = B` (`|c*| ≤ B`);
* `prop_gdconc_concrete`: **`prop:gdconc`** for `Z_n = vᵀI_nv` and `Z^eff_n` of `n` i.i.d. points.
* `infoSetP`, `effSetP`, `phiSetP`: the set functionals of `prop:random` and their increments
  (`random_hFe`, `random_hbessel`, `random_hincF`, `random_hincΦ`, `random_eff_inc`) and measurability
  (`measurable_ptSet`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.RandomDesignInfo

open MeasureTheory Filter Topology ProbabilityTheory GaussianLean AsymptoticStats MLEJets.RandomDesigns
open scoped ENNReal

variable {d : ℕ}

/-- The standing hypotheses on `ℝ^d` (`Σ ≻ 0` for distinct points by `specCov_posDef`). -/
lemma designHyp_freq {f s : Freq d → ℝ} {B : ℝ} (hpos : ∀ ω, 0 < f ω) (hfi : Integrable f)
    (hsm : Measurable s) (hsB : ∀ ω, |s ω| ≤ B) : DesignHyp volume f s B where
  f_nonneg ω := (hpos ω).le
  f_int := hfi
  s_meas := hsm.aestronglyMeasurable
  s_bound := hsB
  posDef x hx := specCov_posDef hx hfi hpos

section BoundedDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [DecidableEq V] {μ : Measure V} {f s : V → ℝ} {B : ℝ}

/-- Replacing one point: both designs contain the common part `S₀` and have at most one more point. -/
lemma image_replace {n : ℕ} (i : Fin n) (x : Fin n → V) :
    (Finset.univ.erase i).image x ⊆ Finset.univ.image x ∧
      ((Finset.univ.image x).card : ℝ) - ((Finset.univ.erase i).image x).card ≤ 1 := by
  refine ⟨Finset.image_subset_image (Finset.erase_subset _ _), ?_⟩
  have h : Finset.univ.image x ⊆ insert (x i) ((Finset.univ.erase i).image x) := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    by_cases hj : j = i
    · subst hj; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩)
  have := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
  have : ((Finset.univ.image x).card : ℝ) ≤ ((Finset.univ.erase i).image x).card + 1 := by exact_mod_cast this
  linarith

lemma image_erase_eq {n : ℕ} (i : Fin n) (x y : Fin n → V) (hxy : ∀ j, j ≠ i → x j = y j) :
    (Finset.univ.erase i).image x = (Finset.univ.erase i).image y :=
  Finset.image_congr fun j hj => hxy j (Finset.mem_erase.1 hj).1

/-- **Bounded differences of `vᵀI_nv`** (`prop:gdconc`): replacing one point changes it by at most `3/2 B²`. -/
theorem gdconc_boundedDiff_info (H : DesignHyp μ f s B) (n : ℕ) :
    BoundedDiff (fun x : Fin n → V => infoSet μ f s (Finset.univ.image x)) fun _ => 3 / 2 * B ^ 2 := by
  intro i x y hxy
  obtain ⟨hx1, hx2⟩ := image_replace i x
  obtain ⟨hy1, hy2⟩ := image_replace i y
  rw [image_erase_eq i x y hxy] at hx1 hx2
  have a := infoSet_mono_sub H hx1
  have b := infoSet_mono_sub H hy1
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have ha : infoSet μ f s (Finset.univ.image x) - infoSet μ f s ((Finset.univ.erase i).image y) ≤ B ^ 2 := by
    nlinarith [a.2.1, a.2.2.2, mul_le_mul_of_nonneg_left hx2 hB2]
  have hb : infoSet μ f s (Finset.univ.image y) - infoSet μ f s ((Finset.univ.erase i).image y) ≤ B ^ 2 := by
    nlinarith [b.2.1, b.2.2.2, mul_le_mul_of_nonneg_left hy2 hB2]
  rw [abs_le]; constructor <;> nlinarith [a.1, b.1]

/-- **Bounded differences of the efficient information** (`τ` the only nuisance, `s_τ ≡ 1`): at most
`4B² ≤ 3/2(B + C)²` with `C = B` (the minimiser `c* = ∫ s dμ_T / n` has `|c*| ≤ B`). -/
theorem gdconc_boundedDiff_eff (H : DesignHyp μ f s B) (n : ℕ) :
    BoundedDiff (fun x : Fin n → V => effSet μ f s (Finset.univ.image x)) fun _ => 3 / 2 * (B + B) ^ 2 := by
  intro i x y hxy
  obtain ⟨hx1, hx2⟩ := image_replace i x
  obtain ⟨hy1, hy2⟩ := image_replace i y
  rw [image_erase_eq i x y hxy] at hx1 hx2
  have a := effSet_mono_sub H hx1
  have b := effSet_mono_sub H hy1
  have hB2 : 0 ≤ 4 * B ^ 2 := by positivity
  have ha := a.2.trans (mul_le_mul_of_nonneg_left hx2 hB2)
  have hb := b.2.trans (mul_le_mul_of_nonneg_left hy2 hB2)
  rw [abs_le]; constructor <;> nlinarith [a.1, b.1, sq_nonneg B]

end BoundedDiff

/-- **`prop:gdconc`** for the concrete information. `U_0, U_1, …` i.i.d. points of `ℝ^d` (e.g. uniform in `D`),
`f > 0` integrable, `|s| ≤ B`, `B > 0`; `Z_n = vᵀI_nv = infoSet {U_0,…,U_{n-1}}` and
`Z^eff_n = effSet {U_0,…,U_{n-1}}` (efficient information with `τ` the only other coordinate). Then
`P(|Z_n - EZ_n| ≥ t) ≤ 2exp{-8t²/(9nB⁴)}`, and for `γ < d/4` (`d > 0`), `n^{-(1-2γ/d)}(Z_n - EZ_n) → 0` and
`n^{-(1-2γ/d)}(Z^eff_n - EZ^eff_n) → 0` almost surely. -/
theorem prop_gdconc_concrete {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → Freq d) (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P)
    (hid : ∀ i, IdentDistrib (U i) (U 0) P P) {f s : Freq d → ℝ} {B dd γ : ℝ} (hpos : ∀ ω, 0 < f ω)
    (hfi : Integrable f) (hsm : Measurable s) (hsB : ∀ ω, |s ω| ≤ B) (hB : 0 < B) (hd : 0 < dd)
    (hγd : γ < dd / 4) :
    (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      P {ω | t ≤ |infoSet volume f s (Finset.univ.image fun i : Fin n => U i ω) -
          ∫ ω', infoSet volume f s (Finset.univ.image fun i : Fin n => U i ω') ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-(8 * t ^ 2 / (9 * n * B ^ 4))))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / dd)) *
      (infoSet volume f s (Finset.univ.image fun i : Fin n => U i ω) -
        ∫ ω', infoSet volume f s (Finset.univ.image fun i : Fin n => U i ω') ∂P)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 2 * γ / dd)) *
      (effSet volume f s (Finset.univ.image fun i : Fin n => U i ω) -
        ∫ ω', effSet volume f s (Finset.univ.image fun i : Fin n => U i ω') ∂P)) atTop (𝓝 0)) := by
  have H := designHyp_freq hpos hfi hsm hsB
  have h := MLEJets.IIDInputs.prop_gdconc_boundedDiff (C := B) P U hUm hind hid
    (fun n x => infoSet volume f s (Finset.univ.image x)) (fun n x => effSet volume f s (Finset.univ.image x))
    (measurable_infoSet_image H) (measurable_effSet_image H) hB hB.le hd hγd
    (gdconc_boundedDiff_info H) (gdconc_boundedDiff_eff H)
  exact h

/-! ## The set functionals of `prop:random` -/

section Random

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [DecidableEq V] {μ : Measure V} {f s : V → ℝ} {B : ℝ}

/-- `Z(T) ≤ ½Φ(T)` (`gd-lem:bessel`(c)). -/
lemma infoSet_le_half_phiSet (H : DesignHyp μ f s B) (S : Finset V) :
    infoSet μ f s S ≤ phiSet μ f s S / 2 := by
  have := trace_inv_mul_le_of_block _ _ _ (H.posDef _ (enumF_injective S)).posSemidef (specCov_symm _ _) (specCov_symm _ _)
    (specCov_block_nonneg (enumF S) H.f_nonneg H.f_int H.int_sf H.int_ssf)
  simp only [infoSet, infoFin, phiSet, phiFin]; linarith

lemma effSet_le_infoSet (H : DesignHyp μ f s B) (S : Finset V) : effSet μ f s S ≤ infoSet μ f s S := by
  have := effFin_le H (enumF S) (enumF_injective S) 0
  simp only [sub_zero] at this
  exact this

end Random

/-- **`prop:random` for the concrete information** (raw `Z = infoSet`, efficient `Z^eff = effSet`, `Φ = phiSet`):
all hypotheses of `prop_random_iid` on the design functionals are discharged except the bound `Φ(T_n) ≤ C_Φn^α`
(`hΦle`, `lem:gdhs`(d)) and the rate clause of the efficient increments (`hrate`,
`ΔZ^eff ≤ 2ΔΦ + 2C'n^{α-1}` from `|c'| ≤ C'n^{-γ/d}`, `lem:gdhs`(a),(d)). -/
theorem prop_random_concrete {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → Freq d) (hUm : ∀ i, Measurable (U i)) (hind : iIndepFun U P)
    (hid : ∀ i, IdentDistrib (U i) (U 0) P P) {f s : Freq d → ℝ} {B α CΦ C' : ℝ} (hpos : ∀ ω, 0 < f ω)
    (hfi : Integrable f) (hsm : Measurable s) (hsB : ∀ ω, |s ω| ≤ B) (hα : 0 < α) (hC' : 0 ≤ C')
    (hΦle : ∀ n ω, ofFinset (phiSet volume f s) (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α)
    (hrate : ∀ n, 1 ≤ n → ∀ ω, ofFinset (effSet volume f s) (Tn U n ω) -
        ofFinset (effSet volume f s) (Tn U (n - 1) ω) ≤
      2 * (ofFinset (phiSet volume f s) (Tn U n ω) - ofFinset (phiSet volume f s) (Tn U (n - 1) ω)) +
        2 * C' * (n : ℝ) ^ (α - 1)) :
    let F := ofFinset (infoSet volume f s)
    let Fe := ofFinset (effSet volume f s)
    (∀ n ω, 0 ≤ Fe (Tn U n ω) / (n : ℝ) ^ α ∧ Fe (Tn U n ω) / (n : ℝ) ^ α ≤ F (Tn U n ω) / (n : ℝ) ^ α ∧
      F (Tn U n ω) / (n : ℝ) ^ α ≤ CΦ / 2) ∧
    (∀ᵐ ω ∂P, limsup (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    (∀ᵐ ω ∂P, limsup (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    (∀ L, Tendsto (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    (∀ L, Tendsto (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    (∀ G : Set (Freq d) → ℝ, (∀ n, Measurable fun u : ℕ → Freq d => G (ptSet u n)) →
      (∃ L, ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
      (∃ L, ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L)) := by
  intro F Fe
  have H := designHyp_freq hpos hfi hsm hsB
  have hB : 0 ≤ B := H.B_nonneg
  have incF := ofFinset_insert (infoSet volume f s) (phiSet volume f s) (B ^ 2) (sq_nonneg B)
    (fun S T h => let a := infoSet_mono_sub H h
      ⟨a.1, by nlinarith [a.2.1, a.2.2.2, a.2.2.1], a.2.1⟩)
  have incΦ := ofFinset_insert (phiSet volume f s) (phiSet volume f s) (B ^ 2) (sq_nonneg B)
    (fun S T h => let a := infoSet_mono_sub H h; ⟨a.2.2.1, a.2.2.2, le_refl _⟩)
  have incE := ofFinset_insert (effSet volume f s) (effSet volume f s) (4 * B ^ 2) (by positivity)
    (fun S T h => let a := effSet_mono_sub H h; ⟨a.1, a.2, le_refl _⟩)
  refine MLEJets.IIDInputs.prop_random_iid P U hUm hind hid F Fe (ofFinset (phiSet volume f s))
    (measurable_ofFinset_ptSet _ (measurable_infoSet_image H))
    (measurable_ofFinset_ptSet _ (measurable_effSet_image H))
    (measurable_ofFinset_ptSet _ (measurable_phiSet_image H)) (B := B) (Le := 4 * B ^ 2) hα
    (fun S => ?_) (fun S => ?_) hΦle (fun S t => ?_) (fun S t => ⟨(incΦ S t).1, (incΦ S t).2.1⟩)
    (by positivity) hC' (fun n hn ω => ?_)
  · simp only [F, Fe, ofFinset]; split_ifs
    · exact ⟨effSet_nonneg H _, effSet_le_infoSet H _⟩
    · simp
  · simp only [F, ofFinset]; split_ifs
    · exact infoSet_le_half_phiSet H _
    · simp
  · exact ⟨(incF S t).1, by linarith [(incF S t).2.2, (incΦ S t).1]⟩
  · have hT := Tn_pred U hn ω
    rw [hT]
    exact ⟨(incE _ _).1, (incE _ _).2.1, hT ▸ hrate n hn ω⟩

end MLEJets.RandomDesignInfo
