import MLEJets.Bridge.GridCentNuisSymb2_50j

/-!
# (E) on the near region × `H` for the centred model with nuisance

Paper: `supp/part3.tex`, `lem:pc-nuis`(iii) (second-order bounds of (E) on `𝒰 × K`, `K ⊂ H`), with
`lem:pc-symb`(b)–(c).

The existing `cnRep` (`P3CentNuisRep.lean`) carries the second derivative of the slice at `η₀` for every `η`, so it
cannot satisfy (E) off `η₀`. Here:

* `cnD2r`: the `η`-dependent second-derivative field `κ_η · D2rN(slice at η)` (`κ_η = F(0,η)/F(0,η₀)`), i.e.
  `∂_{u_a}∂_{u_b}r_{u,η} = Δ_aaΔ_bb(∂_a∂_bF^c_{u,η})_h/F_{0,η₀}`;
* `cnRepJ Cs`: the joint representation `centNuisRep` with `∂_ur = cnDr`, `∂²_ur = cnD2r`, envelopes `cnMe Cs`;
* `cnDr_eq_smul`: `cnDr = κ_η · DrN(slice at η)`;
* **`cnRepJ_ept`**: one `C_b` such that for every `Cs ≥ C_b`, (E) `Ept` holds for `cnRepJ Cs` at every `(u,η)` with
  `u` in the near set `{ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}` and `η ∈ H`;
* **`cnRepJ_HE_near`**, **`cnRepJ_HE_ball`**: (E) `HE` on (near set) × `H`, and on every ball × `H`.

Hypotheses: Assumption H(i) (`AssHS`), Assumptions E–F at `η₀`, and Assumption F(ii) with one constant for all
`η ∈ H` (`AssHSU`, the uniformity clause of ass:H(ii)). No `|∂²_η log f|` bound is used (that enters only (N)).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section nuisE

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The `η`-dependent second-derivative field: `κ_η · D2rN` of the slice at `η`. -/
noncomputable def cnD2r (n : ℕ) (a : Fin (p + 2)) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (Fin (p + 2) → ℝ) →L[ℝ] ℝ :=
  centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x •
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).D2rN (centD2N (L (cnH H η0 η)) x₀ h) n a u η x

/-- **The joint representation with `η`-dependent derivative fields** (`∂_ur = cnDr`, `∂²_ur = cnD2r`). -/
noncomputable def cnRepJ (Cs : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
    (cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (cnMe (γ := γ) Δ h Cs) (l2RhoD h)

lemma cnRepJ_η₀ (Cs : ℝ) : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).η₀ = η0 := rfl

/-- `cnDr = κ_η · DrN` of the slice at `η`. -/
lemma cnDr_eq_smul (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x =
      centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x •
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).DrN n u η x := by
  set S := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hF : 0 < S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 := S.F_zero_pos n x.1
  have h0 : 0 < S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := S0.F_zero_pos n x.1
  have hκ : centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x =
      S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := rfl
  rw [hκ]
  unfold cnDr P3FoldModelN.DrN
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1
  change Δ n a * foldE (h n) (S.dθ n (S.ptS n (WithLp.toLp 2 u)) a) x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 =
    S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 *
      (Δ n a * foldE (h n) (S.dθ n (S.ptS n (WithLp.toLp 2 u)) a) x.1 / S.toFoldCov.F n 0 S.toFoldCov.η0 x.1)
  field_simp

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **(E) for `cnRepJ` on the near set × `H`**, one `C_b` for all `Cs ≥ C_b`. -/
theorem cnRepJ_ept_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ n (u : Fin (p + 2) → ℝ),
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear →
      ∀ η ∈ H, (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u η := by
  obtain ⟨K, hK, hb1⟩ := cnDr_bound_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
  obtain ⟨K2, hK2, hR2⟩ := centNuisFold_ratio2_le_K Knear hKnear hHU hU hUc hx₀
  refine ⟨max (max K K2) 1, by positivity, fun Cs hCs n u hu hδ η hη x => ?_⟩
  have hCK : K ≤ Cs := (le_max_left _ _).trans ((le_max_left _ _).trans hCs)
  have hCK2 : K2 ≤ Cs := (le_max_right _ _).trans ((le_max_left _ _).trans hCs)
  have hC1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have he : cnH H η0 η ∈ H := cnH_mem hH.η0_mem η
  set S := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set κ := centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x
  have hS : S.pt n (WithLp.toLp 2 u) ∈ S.Θ' n := hu
  have hEnv : ∀ a, 0 ≤ Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1) := fun a =>
    mul_nonneg (hΔ n a).le (centEnv_nonneg _ a _)
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · -- `∂_ur = cnDr`
    have h1 := centModel_r_hasFDerivAt (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η Δ noise h m hΔ
      hh hh1 hm (S.D2rN (centD2N (L (cnH H η0 η)) x₀ h)) (cnMe (γ := γ) Δ h Cs) (l2RhoD h) n u hS x
    have e : (fun v => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n v η x) = fun v =>
        κ * (S.l2Rep S.DrN (S.D2rN (centD2N (L (cnH H η0 η)) x₀ h)) (cnMe (γ := γ) Δ h Cs) (l2RhoD h)).r n v η x +
          (κ - 1) := funext fun v => by
      unfold cnRepJ
      rw [centNuisRep_r_rebase hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η (DrS := S.DrN)
        (D2rS := S.D2rN (centD2N (L (cnH H η0 η)) x₀ h)) (MS := cnMe (γ := γ) Δ h Cs) (ρS := l2RhoD h)]
      ring
    show HasFDerivAt (fun v => (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n v η x)
      (cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) u
    rw [e, cnDr_eq_smul]
    exact (h1.const_mul κ).add_const _
  · -- `∂_u∂_{u_a}r = cnD2r`
    have h2 := centModel_DrN_hasFDerivAt (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η Δ noise h m hΔ
      hh hh1 hm n u hS x a
    have e : (fun v => cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n v η x (Pi.single a 1)) = fun v =>
        κ * S.DrN n v η x (Pi.single a 1) := funext fun v => by
      rw [cnDr_eq_smul]; rfl
    show HasFDerivAt (fun v => cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n v η x (Pi.single a 1))
      (cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n a u η x) u
    rw [e]
    exact h2.const_mul κ
  · -- first-order bound
    have := hb1 n u hu hδ η x a
    show |cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)| ≤
      Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))
    exact this.trans (mul_le_mul_of_nonneg_right hCK (hEnv a))
  · -- second-order bound
    have hv : S.ptS n (WithLp.toLp 2 u) = S.pt n (WithLp.toLp 2 u) := by
      simp only [P3FoldModelN.ptS]; exact ite_eq_left hS
    have hmem : S.ptS n (WithLp.toLp 2 u) ∈ cmTheta d x₀ U (h n) := S.ptS_mem n _
    have hδ' : |(jetOf (S.ptS n (WithLp.toLp 2 u))).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by
      have e : (jetOf (S.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
          Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
        centModel_beta_sub (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η Δ noise h m hΔ hh hh1 hm n u
      rw [hv, e]; exact hδ
    have hb := hR2 (h n) (hh n) (hh1 n) _ hmem hδ' (cnH H η0 η) he a b (WithLp.ofLp x.1)
    have hF : 0 < S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 := S.F_zero_pos n x.1
    have h0 : 0 < S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := S0.F_zero_pos n x.1
    have hκ : κ = S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := rfl
    have key : ∀ A Fη F0 : ℝ, 0 < Fη → 0 < F0 → Fη / F0 * (A / Fη) = A / F0 := fun A Fη F0 h1 h2 => by
      field_simp
    have hF0 : S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 = foldE (h n) (fun ω => Real.exp (L η0 x₀ ω)) x.1 := by
      rw [show S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 = cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl,
        cnF0_eq]
    show |cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n a u η x (Pi.single b 1)| ≤
      Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) * (Cs * (Δ n b * centEnv γ (h n) b (WithLp.ofLp x.1)))
    unfold cnD2r
    rw [show ∀ (c : ℝ) (f : (Fin (p + 2) → ℝ) →L[ℝ] ℝ) (w : Fin (p + 2) → ℝ), (c • f) w = c * f w from
      fun c f w => rfl, P3FoldModelN.D2rN_single]
    rw [show centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x = κ from rfl, hκ, key _ _ _ hF h0, hF0]
    show |Δ n a * Δ n b * foldSum (h n) (centD2 (L (cnH H η0 η)) x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)) a b)
        (WithLp.ofLp x.1) / foldSum (h n) (fun ω => Real.exp (L η0 x₀ ω)) (WithLp.ofLp x.1)| ≤ _
    rw [mul_div_assoc, abs_mul, abs_of_pos (mul_pos (hΔ n a) (hΔ n b))]
    have hea := centEnv_nonneg (γ := γ) (h n) a (WithLp.ofLp x.1)
    have heb := centEnv_nonneg (γ := γ) (h n) b (WithLp.ofLp x.1)
    have hΔab := mul_pos (hΔ n a) (hΔ n b)
    have hC2 : K2 ≤ Cs * Cs := hCK2.trans (le_mul_of_one_le_left (by linarith) hC1)
    calc Δ n a * Δ n b * |_| ≤ Δ n a * Δ n b * (K2 * (centEnv γ (h n) a (WithLp.ofLp x.1) *
          centEnv γ (h n) b (WithLp.ofLp x.1))) := mul_le_mul_of_nonneg_left hb hΔab.le
      _ ≤ Δ n a * Δ n b * ((Cs * Cs) * (centEnv γ (h n) a (WithLp.ofLp x.1) *
          centEnv γ (h n) b (WithLp.ofLp x.1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 (mul_nonneg hea heb)) hΔab.le
      _ = _ := by ring

/-- **(E) for `cnRepJ` on the near set × `H`**, one `C_b` for all `Cs ≥ C_b`. -/
theorem cnRepJ_ept (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ n (u : Fin (p + 2) → ℝ),
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 →
      ∀ η ∈ H, (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u η := by
  apply cnRepJ_ept_K (Knear := 1) (hKnear := zero_le_one)
  assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **(E) `HE` on (near set) × `H`** for `cnRepJ Cs`, `Cs ≥ C_b`. -/
theorem cnRepJ_HE_near_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs →
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HE
        (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}) H := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hHU
  exact ⟨Cb, hCb, fun Cs hCs => Eventually.of_forall fun n u hu η hη => hE Cs hCs n u hu.1 hu.2 η hη⟩

/-- **(E) `HE` on (near set) × `H`** for `cnRepJ Cs`, `Cs ≥ C_b`. -/
theorem cnRepJ_HE_near (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs →
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HE
        (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) H := by
  apply cnRepJ_HE_near_K (Knear := 1) (hKnear := zero_le_one)
  assumption

/-- **(E) `HE` on every ball × `H`** for `cnRepJ Cs`, `Cs ≥ C_b`, under the envelope system of the centred
envelopes (which gives `Δₙ → 0` and `Δ_ββlog(1/h) → 0`). -/
theorem cnRepJ_HE_ball (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ T : ℝ,
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HE
        (fun _ => Metric.closedBall 0 T) H := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHU
  refine ⟨Cb, hCb, fun Cs hCs T => ?_⟩
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have he0 := cnH_mem hH.η0_mem η0
  filter_upwards [centModel_ball_sub (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m hΔ hh
    hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T] with n hn u hu η hη
  obtain ⟨h1, h2⟩ := hn hu
  exact hE Cs hCs n u h1 h2 η hη

end nuisE

end MLEJets.Bridge
