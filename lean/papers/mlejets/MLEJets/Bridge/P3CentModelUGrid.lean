import MLEJets.Bridge.P3CentModelUGlobal

/-!
# The grid-level inputs of `thm:grid` (unknown smoothness) for the unclipped centred grid

Paper: `supp/part3.tex`, `lem:pc-near`, `ass:K`(iii), `thm:globalmle` ((P)).

Re-run on `cgMU` of `centGrid_nearLink`, `centRawNear`, `centHypP`, `cgM_isCovModel` (`GridCentGlobalGrid.lean`):

* `abs_sub_le_of_dist_le` (general): coordinatewise bounds from `dist x x₀ ≤ R`;
* `centGrid_nearLinkU` (`Θ ⊆ U`), `centRawNearU` (`Θ` bounded; the constant is `max R₀ 0 + 2C₀` instead of
  `1 + 2C₀`), `centHypPU`, `cgMU_isCovModel`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

/-- Coordinatewise bounds from `dist x x₀ ≤ R` (sup distance on `Jet p`). -/
lemma abs_sub_le_of_dist_le {x x₀ : Jet p} {R : ℝ} (hx : dist x x₀ ≤ R) :
    |x.1 - x₀.1| ≤ R ∧ (∀ j, |x.2.1 j - x₀.2.1 j| ≤ R) ∧ |x.2.2 - x₀.2.2| ≤ R := by
  rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by rw [← Real.dist_eq]; exact h1, fun j => ?_, by rw [← Real.dist_eq]; exact h3⟩
  rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ j).trans h2

section CentU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)
  (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

/-- **`P3GridNearLink` for the centred model** (`lem:pc-near`, the scales and `ass:K`(iii)): `Δ ≥ 0`,
`log(1/h) > 0` eventually, `Δ_{ββ}log(1/h) → 0`, and `ass:K`(iii) gives Assumption D on the near sets of `centU Θ`. -/
theorem centGrid_nearLinkU (hd : 1 ≤ d) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (htend : Tendsto h atTop (𝓝 0))
    (hΘ : Θ ⊆ U) :
    P3GridNearLink (centGridU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A) (iBeta p)
      (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd L x₀ h)) where
  Δ_nonneg n a := (hΔ n a).le
  Lh_pos := by
    filter_upwards [htend.eventually (gt_mem_nhds one_pos)] with n hn
    exact Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  scale := by
    have hΔp := hΔ
    have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
    obtain ⟨CG, hCG⟩ := hG
    have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔp hcD (fun n a => rfl) hCG
    have := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔp n a).le) hES
    refine this.congr fun n => ?_
    show _ = |centDelta Dd L x₀ h n (iBeta p)| * _
    rw [abs_of_pos (hΔp n _)]
  Kiii hK3 C0 hC0 := by
    obtain ⟨c, C1, hc, hev⟩ := hK3 C0 hC0
    refine ⟨c, C1, hc, ?_⟩
    filter_upwards [hev] with n hn u hu
    obtain ⟨hu, hβ⟩ := hu
    set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) with hv
    have hΔp := hΔ n
    have hvb : ∀ b, v b - ofJet x₀ b = centDelta Dd L x₀ h n b * u b := fun b => by
      simp [hv]
    have hβ' : |(jetOf v).2.2 - x₀.2.2| ≤ C0 / Real.log (1 / h n) := by
      have e : (jetOf v).2.2 - x₀.2.2 = centDelta Dd L x₀ h n (iBeta p) * u (iBeta p) := by
        rw [← hvb, ofJet_beta]; rfl
      rw [e]; exact hβ
    have hcent : cent x₀.2.2 (h n) v ∈ Θ := hu
    have key := hn v hcent hβ'
    have hu' : (WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / centDelta Dd L x₀ h n a : P3Vec (p + 2)) = u := by
      ext b
      simp only [PiLp.toLp_apply]
      rw [hvb, mul_div_cancel_left₀ _ (hΔp b).ne']
    rw [hu'] at key
    show c * ‖u‖ ^ 2 - C1 ≤ p3RInt _ _ n u
    unfold p3RInt
    rw [cgMU_fuN_of_mem hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ hΘ hu,
      cgMU_fuN_zero hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ]
    exact key

/-- **The named input `P3RawNear` for the centred model, derived** (`lem:pc-near`, folding hypothesis): on the near
region, `|Δ_{aa}u_a| ≤ 1 + 2C₀` for `a ≠ β`, since `Θ ⊆ B(ϑ₀,1)` and
`τᶜ - τᶜ₀ = (τ - τ₀) - 2(β-β₀)log(1/h)`, `|β-β₀| < C₀/log(1/h)`; here with `Θ` bounded, `Θ ⊆ B̄(ϑ₀,R₀)`, the bound is `max R₀ 0 + 2C₀`. -/
theorem centRawNearU (hΘb : Bornology.IsBounded Θ) :
    P3RawNear ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd L x₀ h)) := by
  intro C0 hC0
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall x₀).1 hΘb
  refine ⟨max R0 0 + 2 * C0, Eventually.of_forall fun n u hu a ha => ?_⟩
  obtain ⟨hu, hβ⟩ := hu
  set v : P3Vec (p + 2) := ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) with hv
  have hvb : ∀ b, centDelta Dd L x₀ h n b * u b = v b - ofJet x₀ b := fun b => by simp [hv]
  have hd1 := abs_sub_le_of_dist_le ((Metric.mem_closedBall.1 (hR0 hu)).trans (le_max_left R0 0))
  obtain ⟨h1, h2, -⟩ := hd1
  show |centDelta Dd L x₀ h n a * u a| ≤ _
  rw [hvb]
  have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  -- `|β - β₀| log(1/h) ≤ C₀`
  have hβL : |v (iBeta p) - x₀.2.2| * Real.log (1 / h n) ≤ C0 := by
    have e : v (iBeta p) - x₀.2.2 = centDelta Dd L x₀ h n (iBeta p) * u (iBeta p) := by
      rw [hvb, ofJet_beta]
    rw [e]
    rcases hL.lt_or_eq with hLp | hL0
    · have hβ0 : |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < C0 / Real.log (1 / h n) := hβ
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
      _ ≤ max R0 0 + 2 * C0 := by linarith
  · refine Fin.lastCases (motive := fun b => Fin.succ b ≠ iBeta p →
      |v (Fin.succ b) - ofJet x₀ (Fin.succ b)| ≤ max R0 0 + 2 * C0) (fun hne => absurd rfl hne) (fun j _ => ?_) b
    rw [ofJet_theta]
    have e := cent_theta x₀.2.2 (h n) v j
    rw [← e]
    linarith [h2 j, show (0 : ℝ) ≤ C0 by linarith]


section Setting

variable (hd : 1 ≤ d) (hDd0 : 0 < (volume (closure Dd)).toReal)
  (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
  (htend : Tendsto h atTop (𝓝 0))

include hF hh hh1 hΔ hd hDd0 hG htend in
/-- **(P) for the centred model** (`lem:pc-near`, (P), before the near cut): with `Θ` compact, a neighbourhood of
`ϑ₀`, inside the open convex `Θ'`, the images `Uₙ`, `𝒰ₙ` of `Θ`, `Θ'` in centred local coordinates satisfy (P)
(`H = H₁ = {η₀}`): `𝒰ₙ` convex, both contain every ball for small `h` (`Δ → 0`, `Δ_βlog(1/h) → 0`), and
`Uₙ⁺ ⊆ 𝒰ₙ` (a unit cube moves `A_h(ϑᶜ₀+Δu)` by at most `∑Δ + 2Δ_βlog(1/h) → 0`). -/
theorem centHypPU {Θ Θ' : Set (Jet p)} (hΘc : IsCompact Θ) (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ')
    (hsub : Θ ⊆ Θ') (hx : Θ ∈ 𝓝 x₀) :
    ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).HypP
      (centU x₀ Θ' h (centDelta Dd L x₀ h)) (centU x₀ Θ h (centDelta Dd L x₀ h)) {η0} {η0} where
  calU_convex n := convex_centU hΘ'v h _ n
  calU_ball T := centU_ball hF h hh hh1 hΔ hd hDd0 hG htend (Filter.mem_of_superset hx hsub) T
  U_ball T := centU_ball hF h hh hh1 hΔ hd hDd0 hG htend hx T
  U_cubes := by
    obtain ⟨δ, hδ, hth⟩ := hΘc.exists_cthickening_subset_open hΘ'o hsub
    have hK := centK_tendsto hF h hh hh1 hΔ hd hDd0 hG htend
    filter_upwards [hK.eventually (gt_mem_nhds hδ)] with n hn x hx'
    obtain ⟨k, ⟨y, hy, hyk⟩, hxk⟩ := hx'
    have hL : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
    have hw : ∀ a, |(x - y) a| ≤ 1 := fun a => by
      have e : (x - y) a = x a - y a := rfl
      rw [e, abs_sub_le_iff]
      constructor <;> linarith [(hyk a).1, (hyk a).2, (hxk a).1, (hxk a).2]
    have hd' := centMap_dist_le x₀ hL (fun a => (hΔ n a).le) y (x - y) hw
    rw [add_sub_cancel, mul_one] at hd'
    rw [centU_eq, Set.mem_preimage]
    exact hth (Metric.mem_cthickening_of_dist_le _ _ δ Θ hy (hd'.trans hn.le))
  H_compact := isCompact_singleton
  H_convex := convex_singleton _
  η0_mem := rfl
  H1_sub := subset_rfl
  H1_closed := isClosed_singleton
  H1_ne := Set.singleton_nonempty _

/-- **`P3IsCovModel`** for the concrete centred model (reuse of `isCovModel_toModel`). -/
theorem cgMU_isCovModel :
    P3IsCovModel ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
      (fun n u => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig n u η0)
      (fun n a => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.dSig n η0 a)
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig
      (fun n η a => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Δ n a •
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.dSig n η a) :=
  (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.isCovModel_toModel A

end Setting

end CentU

end MLEJets.Bridge
