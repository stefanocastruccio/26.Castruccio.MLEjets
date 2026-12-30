import MLEJets.Bridge.GridCentNuisGridU_51j
import MLEJets.Bridge.GridCentNuisLocal_K51d
import MLEJets.Bridge.GridCentNuisKLower_K51d
import MLEJets.Bridge.GridCentNuisConsU_51h
import MLEJets.Bridge.P3CentModelURGrad

/-!
# Local inputs of thm:jointbeta on the unclipped centred nuisance model

Re-run on `centNuisCovU` of `centNuisRawNear` (`GridCentNuisJointFar_K51d`; the raw bound now from the boundedness of
the box instead of `dist < 1`), `cnJ_localF5`, `cnHypP`, `cnJRep_Menv` (`GridCentNuisLocal_K51d`) and
`cnGrid_pcKLowerFrom` (`GridCentNuisKLower_K51d`, with the slice-level `centPcKLowerFromU`, `centRGradNearU`; norming
`Δ_h(η₀)`), names suffixed `U`; `centU_beta_lt` (the `β`-clip on `centU Θ`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On `centU Θ`, `|Δ_ββu_β| = |β_{A_h(ϑ₀+Δu)} - β₀|`, so a `β`-clip of `Θ` passes to `centU Θ`. -/
lemma centU_beta_lt {x₀ : Jet p} {Θ : Set (Jet p)} {h : ℕ → ℝ} {Δ : ℕ → Fin (p + 2) → ℝ} {c : ℝ}
    (hΘ : ∀ x ∈ Θ, |x.2.2 - x₀.2.2| < c) {n : ℕ} {u : P3Vec (p + 2)} (hu : u ∈ centU x₀ Θ h Δ n) :
    |Δ n (iBeta p) * u (iBeta p)| < c := by
  have hb : centMap x₀ (h n) (Δ n) u ∈ Θ := hu
  have := hΘ _ hb
  rwa [centMap_beta, add_sub_cancel_left] at this

section rawNU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **`P3RawNear` for `centNuisCovU`** on `centU Θ`, `Θ` within distance `R` of `ϑ₀` (any bounded box). -/
theorem centNuisRawNearU (Θ : Set (Jet p)) {R : ℝ} (hΘ : ∀ x ∈ Θ, dist x x₀ ≤ R) (A : P3Atoms (p + 2) r N) :
    P3RawNear ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h Δ) := by
  intro C0 hC0
  refine ⟨R + 2 * C0, Eventually.of_forall fun n u hu a ha => ?_⟩
  obtain ⟨hu, hβ⟩ := hu
  set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b) with hv
  have hvb : ∀ b, Δ n b * u b = v b - ofJet x₀ b := fun b => by simp [hv]
  have hd1 := abs_sub_le_of_dist_le (hΘ _ hu)
  obtain ⟨h1, h2, -⟩ := hd1
  show |Δ n a * u a| ≤ _
  rw [hvb]
  have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  have hβL : |v (iBeta p) - x₀.2.2| * Real.log (1 / h n) ≤ C0 := by
    have e : v (iBeta p) - x₀.2.2 = Δ n (iBeta p) * u (iBeta p) := by
      rw [hvb, ofJet_beta]
    rw [e]
    rcases hL.lt_or_eq with hLp | hL0
    · have hβ0 : |Δ n (iBeta p) * u (iBeta p)| < C0 / Real.log (1 / h n) := hβ
      exact ((lt_div_iff₀ hLp).1 hβ0).le
    · rw [← hL0, mul_zero]; linarith
  revert ha
  refine Fin.cases ?_ (fun b => ?_) a
  · intro _
    rw [ofJet_tau]
    have e := cent_tau x₀.2.2 (h n) v
    have hτ : v 0 - x₀.1 = ((cent x₀.2.2 (h n) v).1 - x₀.1) - 2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n) := by
      rw [e]; ring
    rw [hτ]
    have ht : |2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n)| ≤ 2 * C0 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hL]; linarith
    calc _ ≤ |(cent x₀.2.2 (h n) v).1 - x₀.1| + |2 * (v (iBeta p) - x₀.2.2) * Real.log (1 / h n)| := abs_sub _ _
      _ ≤ R + 2 * C0 := by linarith
  · refine Fin.lastCases (motive := fun b => Fin.succ b ≠ iBeta p →
      |v (Fin.succ b) - ofJet x₀ (Fin.succ b)| ≤ R + 2 * C0) (fun hne => absurd rfl hne) (fun j _ => ?_) b
    rw [ofJet_theta]
    have e := cent_theta x₀.2.2 (h n) v j
    rw [← e]
    linarith [h2 j, show (0 : ℝ) ≤ C0 by linarith]

end rawNU

section locF5U

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 1600000 in
/-- **`Local nobs` and (F5) for the centred model with nuisance** (atoms `cnJAtoms_KU 2 … Cr Cn A0`, `Cr ≥ C₀`). -/
theorem cnJ_localF5U (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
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
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs ∧
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5 := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C3, hRS⟩ := cnRepJ_remlSideU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨C3, fun Cr hCr Cn A0 nobs => ?_⟩
  have rs := hRS Cr hCr
  obtain ⟨C5, h5, -⟩ := cnRepJ_nuisPack_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hDd hDd0 hgrid' Cr
  have hΓn := (centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2
    hΓ (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).1
  obtain ⟨hL, hF5, -⟩ := P3CovData.l2Local_of_localM
    (D := (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG))
    ((cnNuisAtoms_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (γ := γ) Cr Cn A0).withL2Spec
      (cnJRepU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr))
    (R := cnJRepU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr) (dl := d) rfl rfl
    (centNuisRep_whitensU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
      (DrJ := cnDrU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm)
      (D2rJ := cnD2rU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm)
      (MeJ := cnMe (γ := γ) (centDelta Dd (L ηs) x₀ h) h Cr) (ρJ := l2RhoD h))
    rs.loc rs.reg rs.Mm h5 nobs hΓ hΓn
  exact ⟨hL, hF5⟩


set_option maxHeartbeats 1600000 in
/-- **(P) for the centred model with nuisance** (`HypP (centU Θ') (centU Θ) H H`): `Θ` compact, a neighbourhood of
`ϑ₀`, inside the open convex `Θ'`; `H` compact convex (Assumption H, thm:jointbeta). -/
theorem cnHypPU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hHc : Convex ℝ H) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal) {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Θ Θ' : Set (Jet p)} (hΘc : IsCompact Θ) (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ')
    (hx : Θ ∈ 𝓝 x₀) (A : P3Atoms (p + 2) r N) :
    ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).HypP
      (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H := by
  have hH := hHU.toAssHS
  have hF := hH.F ηs hηs
  have hΔ := centDelta_pos hF hd hh hh1 hDd0 hG
  exact {
    calU_convex := fun n => convex_centU hΘ'v h _ n
    calU_ball := fun T => centU_ball hF h hh hh1 hΔ hd hDd0 hG htend (Filter.mem_of_superset hx hsub) T
    U_ball := fun T => centU_ball hF h hh hh1 hΔ hd hDd0 hG htend hx T
    U_cubes := by
      obtain ⟨δ, hδ, hth⟩ := hΘc.exists_cthickening_subset_open hΘ'o hsub
      have hK := centK_tendsto hF h hh hh1 hΔ hd hDd0 hG htend
      filter_upwards [hK.eventually (gt_mem_nhds hδ)] with n hn x hx'
      obtain ⟨k, ⟨y, hy, hyk⟩, hxk⟩ := hx'
      have hL : 0 ≤ Real.log (1 / h n) :=
        Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
      have hw : ∀ a, |(x - y) a| ≤ 1 := fun a => by
        have e : (x - y) a = x a - y a := rfl
        rw [e, abs_sub_le_iff]
        constructor <;> linarith [(hyk a).1, (hyk a).2, (hxk a).1, (hxk a).2]
      have hd' := centMap_dist_le x₀ hL (fun a => (hΔ n a).le) y (x - y) hw
      rw [add_sub_cancel, mul_one] at hd'
      rw [centU_eq, Set.mem_preimage]
      exact hth (Metric.mem_cthickening_of_dist_le _ _ δ Θ hy (hd'.trans hn.le))
    H_compact := hH.H_compact
    H_convex := hHc
    η0_mem := hH.η0_mem
    H1_sub := subset_rfl
    H1_closed := hH.H_compact.isClosed
    H1_ne := ⟨η0, hH.η0_mem⟩ }


/-- **`hMenv` (profile criterion)**: the envelopes of `cnJRepU Cr` tend to `0` uniformly (envelope system, `e3b`). -/
theorem cnJRep_MenvU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal) {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    (Cr : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x,
      (cnJRepU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  intro ε hε
  have hc : 0 < |Cr| + 1 := by positivity
  filter_upwards [Filter.eventually_all.2 fun a => (hES a).e3b (ε / (|Cr| + 1)) (div_pos hε hc)] with n hn a x
  show Cr * (centDelta Dd (L ηs) x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) ≤ ε
  have h0 : 0 ≤ centDelta Dd (L ηs) x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1) :=
    mul_nonneg (hΔ n a).le (centEnv_nonneg _ a _)
  have h1 := hn a (WithLp.ofLp x.1)
  calc Cr * (centDelta Dd (L ηs) x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1))
      ≤ |Cr| * (centDelta Dd (L ηs) x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ (|Cr| + 1) * (ε / (|Cr| + 1)) := mul_le_mul (by linarith) h1 h0 hc.le
    _ = ε := by field_simp


end locF5U

end MLEJets.Bridge
