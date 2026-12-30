import MLEJets.Bridge.GridCompanion5bMatern
import MLEJets.Bridge.GridChiEventually

/-!
# Main-text `thm:grid`(c)(b), Matérn, companion 5(b) pilot, with the companion's taper condition `χ ≢ 0`

`grid_paper_F_unknown_companion5b_matern_mB` asked `χ(0) ≠ 0` (so the grid `h_N ℤ^d` meets `{χ ≠ 0}` at every
stage). The companion paper only asks `χ ≢ 0` with `supp χ` compact in `int D`; then the grid meets `{χ ≠ 0}` only
for all large `N` (`eventually_chi_hit`). Here the 5(b) pilot chain is redone under `GridModelPaperEv`:

* `P3OP_of_shift`, `LinkOK5b.shift`: reindexing (`O_P` and the link only see large `n`).
* **`pilot5b_OP_ev`**: `pilot5b_OP` with `GridModelPaperEv`, companion Theorem 5(b) applied to the tail designs
  `D.shift N₀` (all its conclusions are asymptotic).
* `aE_diag_lower_ev`, `linkOK5b_nL_ev`: the link for the Matérn jet under `GridModelPaperEv`.
* `sig_eq_gridDes'`, `centNuisCov_hasLaw_companion'`: the stage law needs only the density part of the
  companion model (any design).
* **`grid_paper_F_unknown_companion5b_ev`**: the abstract (c)(b) clause under `GridModelPaperEv`.
* **`MaternC5b.grid_paper_F_unknown_companion5b_matern_mB_ev`**: the Matérn corollary with the taper hypotheses
  replaced by the companion's: `χ` smooth, compactly supported, `tsupport χ ⊆ D`, inside a cube of side `Lc`,
  `χ(x₀) ≠ 0` for some `x₀`.
* **`MaternC5b.grid_paper_F_unknown_companion5b_matern_mB_paperD`**: only the paper's conditions on `D`
  (`D ⊆ cl(int D)`): a taper in `int D` exists, and for it the clause holds.

All class 1 (no `sorry`, no `axiom`).
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d J : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `P3OP` of a reindexed family transfers back. -/
theorem P3OP_of_shift {Ω F : Type*} [MeasurableSpace Ω] [Norm F] {P : Measure Ω} {X : ℕ → Ω → F} (N₀ : ℕ)
    (H : P3OP P (fun n => X (n + N₀))) : P3OP P X := by
  intro ε hε
  obtain ⟨K, hK⟩ := H ε hε
  refine ⟨K, ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 hK
  refine eventually_atTop.2 ⟨a + N₀, fun b hb => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + N₀ := ⟨b - N₀, by omega⟩
  exact ha k (by omega)

/-- `LinkOK5b` for the reindexed sequences. -/
theorem LinkOK5b.shift {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {Dg : ℕ → Fin (J + 2) → ℝ} {θ0 : Fin (J + 2) → ℝ}
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q} (H : LinkOK5b Δ ϑ0 Dg θ0 g) (N₀ : ℕ) :
    LinkOK5b (fun n => Δ (n + N₀)) ϑ0 (fun n => Dg (n + N₀)) θ0 (fun n => g (n + N₀)) := by
  intro K
  obtain ⟨K', hK'⟩ := H K
  exact ⟨K', (tendsto_add_atTop_nat N₀).eventually hK'⟩

/-- **`pilot5b_OP` with the taper meeting the grid only eventually**: companion Theorem 5(b) for the tail designs
`D.shift N₀`, the companion model `GridModelPaperEv`, and the link give the `O_P(1)` scaled pilot. -/
theorem pilot5b_OP_ev {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : ∀ N₀, C5b.Thm5b' (D.shift N₀) bβ eβ ℓ f μ β γ γR lo hi) (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P)
    {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg : LinkOK5b Δ ϑ0 (fun n => GaussianLean.gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β) g) :
    P3OP P (fun n ω => pilot5b D bβ β η Δ ϑ0 g n (ξ n ω).ofLp) := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  exact P3OP_of_shift N₀ (pilot5b_OP (D := D.shift N₀) (h5 N₀) hreg Ms' hD hη1 hη2 P (fun N => ξ (N + N₀))
    (fun N => hξ (N + N₀)) (hg.shift N₀))

section info

variable {D : GridDesign d 0} {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (0 + 1) → ℝ} {β : ℝ} {γ : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}

/-- `aE_diag_lower` under `GridModelPaperEv`. -/
theorem aE_diag_lower_ev (R : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : C5b.AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ j, c * D.h N ^ (-(d : ℝ)) ≤ gramDiag (D.K N) (C5b.aE D bβ N μ β) j := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  obtain ⟨c, hc, H⟩ := aE_diag_lower (D := D.shift N₀) R Ms' A
  refine ⟨c, hc, ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 H
  refine eventually_atTop.2 ⟨a + N₀, fun b hb => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + N₀ := ⟨b - N₀, by omega⟩
  exact ha k (by omega)

end info

section maternLink

open MLEJets.Bridge.MaternNuisD3

/-- `linkOK5b_nL` under `GridModelPaperEv` (same proof, `aE_diag_lower_ev`). -/
theorem linkOK5b_nL_ev (hd : 1 ≤ d) {ηs : P3Vec 1} (ha : 0 < ηs.ofLp 0) {τ₀ β : ℝ} (hβ : (d : ℝ) < 2 * β)
    {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {D : GridDesign d 0} (hDh : ∀ n, D.h n = h n) {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ}
    {f : Freq d → ℝ} {μ : Fin (0 + 1) → ℝ} {γ : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}
    (R : C5b.RegC2 bβ eβ f lo hi) (Mo : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : C5b.AssD bβ eβ ℓ lo hi β γ γR) (hμ : 0 < μ 0) {κ : ℝ → ℝ} (hτ : τ₀ = Real.log (μ 0) + κ β)
    (hκ : ∃ Lκ ε : ℝ, 0 < ε ∧ ∀ y, |y - β| ≤ ε → |κ y - κ β| ≤ Lκ * |y - β|) :
    LinkOK5b (centDelta Dd (nL (d := d) ηs) (nX0 τ₀ β) h) (ofJet (nX0 τ₀ β))
      (fun n => gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β) (fun _ => logLink κ 0) := by
  obtain ⟨C, hC, hΔ⟩ := centDelta_nL_ge (τ₀ := τ₀) hd ha hβ hDd0 hh hh1 htend
  obtain ⟨c, hc, hD⟩ := aE_diag_lower_ev R Mo A
  set r : ℕ → ℝ := fun n => (C * h n ^ (-(d : ℝ))) ^ (-(1 : ℝ) / 2)
  have hr : ∀ n, r n = C ^ (-(1 : ℝ) / 2) * h n ^ ((d : ℝ) / 2) := by
    intro n
    simp only [r]
    rw [Real.mul_rpow hC.le (Real.rpow_pos_of_pos (hh n) _).le, ← Real.rpow_mul (hh n).le]
    congr 2; ring
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have t1 : Tendsto (fun n => h n ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr hd2.le)).tendsto).comp htend
      rwa [Real.zero_rpow hd2.ne'] at this
    have := t1.const_mul (C ^ (-(1 : ℝ) / 2))
    rw [mul_zero] at this
    exact this.congr fun n => (hr n).symm
  have hrpos : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (mul_pos hC (Real.rpow_pos_of_pos (hh n) _)).le _
  exact linkOK5b_log (z := 0) hμ hτ hκ r hr0 one_pos (Real.sqrt_pos.2 (div_pos hc hC))
    (hΔ.mono fun n hn a => by rw [one_mul]; exact hn a)
    (hD.mono fun n hn => ⟨hrpos n, fun j => by
      have := hn j
      rw [hDh] at this
      exact sqrt_div_le_sqrt_mul_rpow hc hC (Real.rpow_pos_of_pos (hh n) _) this⟩)

end maternLink

namespace P3FoldModelN

/-- `sig_eq_gridDes` from the density part of a companion model on any design. -/
theorem sig_eq_gridDes' {M : P3FoldModelN q r d} {f : Freq d → ℝ} (hf : ∀ n, M.fθ n M.ϑ0 = CompanionLoc.gE f)
    {L K₀ c : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {D' : GridDesign d J} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaper D' f μ e β γ γR) (n : ℕ) (η : P3Vec r) :
    M.toFoldCov.Sig n 0 η = (gridDes M.h M.N M.m L K₀ c χ b).S f n := by
  have hF : M.toFoldCov.F n 0 η = foldE (M.h n) (CompanionLoc.gE f) := by
    show foldE (M.h n) (M.fθ n (M.ptS n 0)) = _
    rw [M.ptS_zero, hf]
  show specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set E).indicator (M.toFoldCov.F n 0 η)) = _
  rw [hF]
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (M.hh n) CompanionLoc.dotB_apply (M.m n)
    (Mc.foldDens_gE (M.hh n) (M.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (Mc.density.integrable Mc.two_beta) (M.h n) (M.m n)).symm

end P3FoldModelN

section cent

open GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `centNuisCov_hasLaw_companion` from a companion model on any design (only its density part is used). -/
theorem centNuisCov_hasLaw_companion' {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ}
    {D' : GridDesign d J} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ}
    {γR : ℝ} (Mc : GridModelPaper D' (centFC L η0 x₀) μ e β γc γR)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ b).n n))))
      (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ b).S (centFC L η0 x₀) n))
      (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0) := by
  set C := centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hS : M.toFoldCov.Sig n 0 η0 = (gridDes M.h M.N M.m Lc K₀ cc χ b).S (centFC L η0 x₀) n :=
    P3FoldModelN.sig_eq_gridDes' (centSlice_fθ_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Mc n η0
  have h0 : C.toCovData.Sig n 0 C.toCovData.η0 = C.Sig n 0 η0 := rfl
  have h1 : C.toCovData.Sig n 0 C.toCovData.η0 = M.toFoldCov.Sig n 0 η0 :=
    h0.trans (centNuisCov_Sig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0)
  exact P3CovData.hasLaw_stage_of_sig C.toCovData A n (h1.trans hS)

/-- **`centPilot5b_OP` under `GridModelPaperEv`** (companion Theorem 5(b) for the tail designs). -/
theorem centPilot5b_OP_ev {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : ∀ N₀, C5b.Thm5b' ((gridDes h N m Lc K₀ cc χ (bβ β)).shift N₀) bβ eβ ℓ (centFC L η0 x₀) μ β γc γR lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b Δ (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    P3OP (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)
      (centPilot5b x₀ N Δ h m Lc K₀ cc χ bβ β η g) := by
  set C := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have hξ := centNuisCov_hasLaw_companion' hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (Lc := Lc) (K₀ := K₀)
    (cc := cc) (χ := χ) (b := bβ β) Ms A
  exact pilot5b_OP_ev h5 hreg Mc hD hη1 hη2 ((C.toModel A).QM (C.toModel A).η0) _ hξ hg

end cent

section unknown5b

open Set GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`grid_paper_F_unknown_companion5b` with the taper meeting the grid only eventually** (`GridModelPaperEv`;
companion Theorem 5(b) for the tail designs). -/
theorem grid_paper_F_unknown_companion5b_ev (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    -- companion Theorem 5(b) and its conditions, for the truth density on the same grid
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : ∀ N₀, C5b.Thm5b' ((gridDes h N m Lc K₀ cc χ (bβ β)).shift N₀) bβ eβ ℓ (centFC L η0 x₀) μ β γc γR lo
      hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    -- the link from the companion coordinates to the centred jet
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
        A).2.2 (centPilot5b x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η g) Ihat T
        (centPilot5b_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm h5 hreg Mc hD hη1 hη2 hg A)
        (centPilot5b_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)) :=
  fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
        A).2.2 (centPilot5b x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η g) Ihat T
        (centPilot5b_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm h5 hreg Mc hD hη1 hη2 hg A)
        (centPilot5b_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)

end unknown5b

end MLEJets.Bridge

/-! ### The Matérn corollary under `GridModelPaperEv` -/

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b

section maternGrid

open MLEJets.Bridge.MaternNuisD3 GaussianLean.Poisson

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- `grid_paper_F_unknown_companion5b_matern` under `GridModelPaperEv` (link `linkOK5b_nL_ev`). -/
theorem grid_paper_F_unknown_companion5b_matern_ev (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (0 + 1) → Freq d → ℝ}
    {μ : Fin (0 + 1) → ℝ} {γc : Fin (0 + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : ∀ N₀, C5b.Thm5b' ((gridDes h N m Lc K₀ cc χ (bβ β₀)).shift N₀) bβ eβ ℓ
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) μ β₀ γc γR lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β₀)) (bβ β₀))
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) μ (eβ β₀) β₀ γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β₀ γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    (hμ : 0 < μ 0) {κ : ℝ → ℝ} (hτ : τ₀ = Real.log (μ 0) + κ β₀)
    (hκ : ∃ Lκ ε : ℝ, 0 < ε ∧ ∀ y, |y - β₀| ≤ ε → |κ y - κ β₀| ≤ Lκ * |y - β₀|) :
    type_of% (fun Ihat T =>
      grid_paper_F_unknown_companion5b_ev (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
        (nX0_mem τ₀ β₀) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A h5 hreg Mc hD hη1 hη2
        (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend (fun _ => rfl) hreg Mc hD hμ hτ hκ)
        Ihat T) :=
  fun Ihat T =>
      grid_paper_F_unknown_companion5b_ev (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
        (nX0_mem τ₀ β₀) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
        (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A h5 hreg Mc hD hη1 hη2
        (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend (fun _ => rfl) hreg Mc hD hμ hτ hκ)
        Ihat T

end maternGrid

namespace MaternC5b

open MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel GaussianLean.Poisson

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- **`GridModelPaperEv` at the true `β₀`** for the Matérn truth density with the basis `mB a₀ β₀`, the taper
meeting the grid only eventually (from `slM_companion_model_ev`). -/
theorem gridModelEv_mB (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
    (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
    (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {Dd : Set (Freq d)}
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) :
    GridModelPaperEv (C5b.withBasis (gridDes h N m L K₀ cc χ (mB (η0.ofLp 0) β₀)) (mB (η0.ofLp 0) β₀))
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) (fun _ => Real.exp τ₀) (mE β₀) β₀ (fun _ => 0) 2 := by
  have hev := Microergodic.eventually_chi_hit hχs.continuous hx₀ hh htend
  have M := slM_companion_model_ev (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hL hK₀ hc0 hc1
    hχs hχc hcube hχD hev
  rw [slP_bM, slM_fC_eq, slP_μM, slP_pw] at M
  exact M

/-- **Main-text `thm:grid`(c)(b), Matérn `(τ, β)` jet, companion 5(b) pilot, concrete basis, the companion's
taper condition**: as `grid_paper_F_unknown_companion5b_matern_mB`, but `χ(0) ≠ 0` is replaced by the companion's
`χ ≢ 0` (`χ(x₀) ≠ 0` for some `x₀`), so the grid meets `{χ ≠ 0}` only for all large `n`; companion Theorem 5(b)
is used for the tail designs `D.shift N₀` (`h5`). Remaining: `h5`, the atoms `A` (data, no proof content) and the
tuning range of `η`. -/
theorem grid_paper_F_unknown_companion5b_matern_mB_ev (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) {hi : ℝ}
    (h5 : ∀ N₀, C5b.Thm5b' ((gridDes h N m Lc K₀ cc χ (mB (η0.ofLp 0) β₀)).shift N₀) (mB (η0.ofLp 0)) mE mEll
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) (fun _ => Real.exp τ₀) β₀ (fun _ => 0) 2 ((d : ℝ) / 2) hi)
    (hhi : β₀ < hi)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2))) :
    type_of% (fun Ihat T =>
      grid_paper_F_unknown_companion5b_matern_ev hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend hDm hDd hDd0
        hDf hgrid A h5 (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (gridModelEv_mB hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hL hK₀ hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB (by omega) hρ hc hη0 hβ hhi) hη1 hη2 (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩ Ihat T) :=
  fun Ihat T =>
    grid_paper_F_unknown_companion5b_matern_ev hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend hDm hDd hDd0
        hDf hgrid A h5 (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (gridModelEv_mB hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hL hK₀ hc0 hc1 hχs hχc hcube hχD hx₀)
        (assD_mB (by omega) hρ hc hη0 hβ hhi) hη1 hη2 (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩ Ihat T

/-- **Main-text `thm:grid`(c)(b), Matérn, companion 5(b) pilot, with only the paper's conditions on `D`**
(`D` bounded, measurable, null boundary, `|D̄| > 0`, `D ⊆ cl(int D)`; `sec:setting`): there is a smooth taper
`χ ≢ 0` with compact support in `int D`, inside a cube of side `Lc` (the companion's taper condition), such that,
given companion Theorem 5(b) for the tail designs (`K₀ = 1`, `c = 1/2`), the (c)(b) clause of
`grid_paper_F_unknown_companion5b_matern_mB_ev` holds. No taper hypothesis. -/
theorem grid_paper_F_unknown_companion5b_matern_mB_paperD (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {hi : ℝ} (hhi : β₀ < hi) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2))) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ) (hL : 0 < Lc) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
      (hχD : tsupport χ ⊆ interior Dd) (x₀ : Freq d) (hx₀ : χ x₀ ≠ 0),
      ∀ h5 : (∀ N₀, C5b.Thm5b' ((gridDes h N m Lc 1 (1 / 2) χ (mB (η0.ofLp 0) β₀)).shift N₀) (mB (η0.ofLp 0)) mE
        mEll (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) (fun _ => Real.exp τ₀) β₀ (fun _ => 0) 2 ((d : ℝ) / 2) hi),
      type_of% (grid_paper_F_unknown_companion5b_matern_mB_ev hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend
        hDm hDd hDd0 hDf hgrid A hL one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc
        hcube (hχD.trans interior_subset) hx₀ h5 hhi hη1 hη2) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  exact ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀, fun h5 =>
    grid_paper_F_unknown_companion5b_matern_mB_ev hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend
        hDm hDd hDd0 hDf hgrid A hLc one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc
        hcube (hχD.trans interior_subset) hx₀ h5 hhi hη1 hη2⟩

end MaternC5b


end MLEJets.Bridge
