import MLEJets.Bridge.GridCentNuisJointFar_K51d

/-!
# The grid structure of the centred model with nuisance (paper's assumptions as atoms) and its near link

* `cnGrid Θ A`: a `P3Grid` for the centred model with nuisance whose atoms are the paper's assumptions:
  `AssABunif` = Assumption K(i) at every `η ∈ H` together with `hKunifEta` (the `ω`-gradient constant uniform over
  `H`), `bandK` = K(ii) at `η₀` (`centBandK`), `AssKiii` = K(iii) at `η₀` in the coordinates normed by `Δ`
  (`centKiii`), `AssH H` = Assumption H, `AssH2` = thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`; `idInt = ∫_{C_h}r_u²`
  for the density at `(u, η₀)` (`(centSlice η₀).fuN`). The other atoms (`AssAB`, `AssC1`, `envSys`, `symb`, `Jw`) are
  not used by the reductions and are set trivially.
* `cnGrid_kLink`: `P3GridKLink` (`LK`), by definition.
* **`cnGrid_nearLink`**: `P3GridNearLink` (`LN`) on `centU Θ`: `Δ ≥ 0`, `log(1/h) > 0` eventually, the scale
  `Δ_ββlog(1/h) → 0` (hypothesis `hscale`, from the envelope system in the application), and K(iii) gives
  Assumption D on the near sets.
* `cnSlice_fuN_of_mem`, `cnSlice_fuN_zero`: the density of the model at `(u, η₀)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnGridSec

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The grid structure of the centred model with nuisance**, atoms = the paper's assumptions. -/
def cnGrid (Θ : Set (Jet p)) (A : P3Atoms (p + 2) r N) :
    P3Grid ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A) where
  Jw _ _ _ := 0
  AssAB _ := True
  AssABunif := (∀ e ∈ H, centAssKi (L e) U γ) ∧
    ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω
  AssC1 := True
  envSys := True
  symb := True
  idInt n u := p3RInt h (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).fuN n u
  AssH _ := AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd
  AssH2 := ∃ (C2 : ℝ) (d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ),
    AssH2S L U H' γ' C2 dηL d2ηL
  bandK := centBandK (L η0) x₀ Θ h
  AssKiii := centKiii (L η0) x₀ Θ h Δ

/-- **`P3GridKLink` for `cnGrid`** (`idInt = ∫_{C_h}r_u²`, `fu` the density at `(u, η₀)`). -/
theorem cnGrid_kLink (Θ : Set (Jet p)) (A : P3Atoms (p + 2) r N) :
    P3GridKLink (cnGrid hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Θ A) h
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).fuN :=
  ⟨fun _ _ => rfl⟩

/-- On `Θ' ∋ ϑ₀ + Δₙu`, the density of the model at `(u, η₀)` is `exp L_{η₀}(A_h(ϑᶜ₀ + Δu))`. -/
lemma cnSlice_fuN_of_mem {n : ℕ} {u : P3Vec (p + 2)}
    (hmem : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n u ∈
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).fuN n u =
      fun ξ => Real.exp (L η0 (cent x₀.2.2 (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n u)) ξ) := by
  unfold P3FoldModelN.fuN P3FoldModelN.ptS
  rw [ite_eq_left hmem]
  show (fun ξ => Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) _) ξ)) = _
  rw [cnH_of_mem hH.η0_mem]

lemma cnSlice_fuN_zero (n : ℕ) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).fuN n 0 = fun ξ => Real.exp (L η0 x₀ ξ) := by
  unfold P3FoldModelN.fuN
  rw [P3FoldModelN.ptS_zero]
  funext ξ
  show Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) (ofJet x₀)) ξ) = _
  rw [cent_ofJet, cnH_of_mem hH.η0_mem]

/-- **`P3GridNearLink` for `cnGrid`** on `centU Θ` (`Θ` inside the domain of `centModel`). -/
theorem cnGrid_nearLink (Θ : Set (Jet p))
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) (A : P3Atoms (p + 2) r N)
    (htend : Tendsto h atTop (𝓝 0))
    (hscale : Tendsto (fun n => Δ n (iBeta p) * Real.log (1 / h n)) atTop (𝓝 0)) :
    P3GridNearLink (cnGrid hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Θ A) (iBeta p)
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
    set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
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
      obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ _ hcent
      exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
    show c * ‖u‖ ^ 2 - C1 ≤ p3RInt _ _ n u
    unfold p3RInt
    rw [cnSlice_fuN_of_mem hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hmem,
      cnSlice_fuN_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm, hpt]
    exact key

/-- **`P3PcKSpec` (`hspec`) for the centred model with nuisance**: on the near region `|Δ_ββu_β| < 1/log(1/h)`,
`cΣₙ(0,η₀) ≤ Σₙ(u,η₀) ≤ CΣₙ(0,η₀)` (range of `f_{u,h}/f_{0,h}` at `η₀`, `centModel_l2Rep_range`). -/
theorem cnGrid_pcKSpec (Θ : Set (Jet p)) (A : P3Atoms (p + 2) r N) (htend : Tendsto h atTop (𝓝 0))
    (S : ℕ → Set (P3Vec (p + 2))) :
    P3PcKSpec (cnGrid hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Θ A)
      (fun n u => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η0)
      (P3near ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 S) := by
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0 with hMdef
  intro _
  have he0 := cnH_mem hH.η0_mem η0
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ
    noise h m hΔ hh hh1 hm
  refine ⟨c, C, hc, ?_⟩
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop 0
  filter_upwards [hLev] with n hLpos u hu v
  obtain ⟨-, hβ⟩ := hu
  have hβL : |Δ n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) ≤ 1 :=
    ((lt_div_iff₀ hLpos).1 hβ).le
  have hpt : ∀ ω, c * M.toFoldCov.F n 0 η0 ω ≤ M.toFoldCov.F n u η0 ω ∧
      M.toFoldCov.F n u η0 ω ≤ C * M.toFoldCov.F n 0 η0 ω := by
    intro ω
    obtain ⟨h1, h2⟩ := hr n (WithLp.ofLp u) hβL M.DrN (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0)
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
theorem cnGrid_pcSymbNear (Θ : Set (Jet p)) (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ dist x x₀ < 1) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ A : P3Atoms (p + 2) r N,
      P3PcSymbNear (cnGrid hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Θ A) h
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).fuN
        (fun n v ω => (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))
        (fun n a ω => centEnv γ (h n) a ω) Cb
        (P3near ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A)
          (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h Δ)) := by
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0 with hMdef
  have he0 := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, hCb, hR⟩ := centModel_ratio_bounds_K (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ
    noise h m hΔ hh hh1 hm 2 (by norm_num)
  refine ⟨Cb, hCb, fun A _ => ?_⟩
  have he : 0 < cmEps d x₀ := by have := (hH.E η0 hH.η0_mem).decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn ω _
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨(M.F_zero_pos n (WithLp.toLp 2 ω)).ne', fun v hv => ?_⟩
  obtain ⟨hvU, hvβ⟩ := hv
  have hvβ' : |Δ n (iBeta p) * v (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have hβL : |Δ n (iBeta p) * v (iBeta p)| * Real.log (1 / h n) ≤ 2 :=
    ((lt_div_iff₀ hLpos).1 hvβ').le
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  have hmem : M.pt n (WithLp.toLp 2 v) ∈ M.Θ' n := by
    obtain ⟨h1, h2⟩ := hΘ' _ hvU
    refine ⟨⟨h1, Metric.mem_ball.2 h2⟩, ?_⟩
    show |(jetOf (M.pt n (WithLp.toLp 2 v))).2.2 - x₀.2.2| < cmEps d x₀ / 2
    have hb : (jetOf (M.pt n (WithLp.toLp 2 v))).2.2 - x₀.2.2 = Δ n (iBeta p) * v (iBeta p) :=
      centModel_beta_sub (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m hΔ hh hh1 hm n v
    rw [hb]
    exact hvβ'.trans h2L
  refine ⟨?_, fun a => (hR n v hmem hβL (WithLp.toLp 2 ω, 0)).1 a⟩
  exact centModel_r_hasFDerivAt (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m hΔ hh hh1
    hm (M.D2rN (centD2N (L (cnH H η0 η0)) x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0) n v hmem (WithLp.toLp 2 ω, 0)

end cnGridSec

end MLEJets.Bridge
