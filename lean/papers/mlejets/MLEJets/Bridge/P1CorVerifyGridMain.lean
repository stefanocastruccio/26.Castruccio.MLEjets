import MLEJets.Bridge.P1CorVerifyGrid
import MLEJets.Bridge.P1CorVerifyMain

/-!
# `cor:verify`(c) ⇒ `thm:main1`(b) on grids

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.243-262), the clause "Theorem `M-thm:main1`(b) applies".

The concrete Part 1 model of `genmle_paper_F5` (the `retΘ` extension `Pe` of `P : P1ScoreLocal' q`) on a full grid
`x_j = h m_j`. `ass:info` is derived (`cor_verify_c_info` read on `Pe`, whose `f₀`, `s_a`, `γ` are those of `P`).
`ass:ident` is kept as the named input `hid`.

* `ret_ℓ_truth'`, `ret_sc'`: the `retΘ` extension has the truth `f₀` and the scores `s_a` of `P` (any `q`).
* `f0L`, `g0L`, `whJL`: `f₀`, `s_af₀` and the Whittle matrix `J_h` of `P`, in coordinates `ℝ^d`.
* **`cor_verify_c_main1b`**: `ass:info` and the maximum-likelihood clause of `thm:main1`(b) on grids.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreLocal' q N d)

lemma ret_ℓ_truth' (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (ω : E) :
    (D.extend R hR).ℓ (D.extend R hR).θ0 (D.extend R hR).η0 ω = P.ℓ P.θ0 P.η0 ω :=
  D.ℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω

lemma ret_sc' (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (a : Fin q) (ω : E) :
    (D.extend R hR).sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := by
  show D.Dℓe R P.θ0 P.η0 ω (Pi.single a 1) = _
  have h := D.Dℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω
  exact DFunLike.congr_fun h _

/-- `f₀` in coordinates `ℝ^d` -/
noncomputable def f0L (v : Fin d → ℝ) : ℝ := Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v))

/-- `s_af₀` in coordinates `ℝ^d` -/
noncomputable def g0L (a : Fin q) (v : Fin d → ℝ) : ℝ := P.Dℓ P.θ0 P.η0 (WithLp.toLp 2 v) (Pi.single a 1) * P.f0L v

/-- the Whittle matrix `J_h = c_D/2 ∫_{C_h} s_{h,a}s_{h,b}` of `P` on the grid -/
noncomputable def whJL (cD : ℝ) (h : ℕ → ℝ) (n : ℕ) (a b : Fin q) : ℝ :=
  cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, p3Sym h P.f0L P.g0L n a ω * p3Sym h P.f0L P.g0L n b ω

lemma ret_f0R (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) : (D.extend R hR).f0R = P.f0L := by
  funext v; simp only [P1ScoreFamily.f0R, f0L, P.ret_ℓ_truth' D hR]

lemma ret_g0R (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) : (D.extend R hR).g0R = P.g0L := by
  funext a v; simp only [P1ScoreFamily.g0R, g0L, P.ret_sc' D hR, P.ret_f0R D hR]

/-- **`cor:verify`(c) ⇒ `thm:main1`(b) on grids** (`supp/part1.tex`, Corollary `cor:verify`(c)), on the concrete
Part 1 model of `genmle_paper_F5` (the `retΘ` extension of `P : P1ScoreLocal' q`), with the full grid design
`x_j = h m_j`, `G_h = hℤ^d ∩ D` (`Nₙ ≥ 1` points, `Nₙ → ∞`). Hypotheses: those of `cor_verify_c_info` read on `P`
(the `ω`-gradient bounds of Assumption B for `f₀` and `s_af₀`, `γ_a ≤ d/2`, the first part of Assumption C, the
Whittle limit `Γ_h → Γ ≻ 0`), `ass:score`(a) with its `C²` clause (`hC2`), and `ass:ident` (`hid`, named input: on
grids it is the paper's consequence of `ass:global`). Conclusions: `ass:info` (derived) and the maximum-likelihood
clause of `thm:main1`(b) (`genmle_paper_F5`). -/
theorem cor_verify_c_main1b [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (Nn : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (Nn n) → Fin d → ℤ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {x : ∀ n, Fin (Nn n) → E} (hx : ∀ n, Function.Injective (x n)) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hN1 : ∀ n, 1 ≤ Nn n) (hNt : Tendsto Nn atTop atTop)
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hC2 : P.ScoreC2)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt P.f0L (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (P.g0L a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-P.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * P.f0L η)
    (hh0 : Tendsto h atTop (𝓝 0)) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {cD : ℝ} (hcD : cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD h n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => P.whJL cD h n a a ^ (-(1 : ℝ) / 2) * P.whJL cD h n a b *
      P.whJL cD h n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hid : IdentAss (P1ScoreFamily.model ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
      Nn x hx Θ Dd
      (P1ScoreFamily.fieldO ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR) Nn x hx Dd)
      (P1ScoreFamily.trG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR) Nn x hx)
      (P1ScoreFamily.klG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR) Nn x hx)
      (P1ScoreFamily.klM' ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR) Nn x hx)) H)
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe Nn x hx Θ Dd (P1ScoreFamily.fieldO Pe Nn x hx Dd) (P1ScoreFamily.trG Pe Nn x hx)
      (P1ScoreFamily.klG Pe Nn x hx) (P1ScoreFamily.klM' Pe Nn x hx)
    InfoAss M ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Nn n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe M
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hf : Pe.f0R = P.f0L := P.ret_f0R Dr hR
  have hg : Pe.g0R = P.g0L := P.ret_g0R Dr hR
  have hJ : ∀ n a b, Pe.whJ cD h n a b = P.whJL cD h n a b := fun n a b => by
    unfold P1ScoreFamily.whJ whJL; rw [hf, hg]
  have hxD : ∀ n j, x n j ∈ Dd := fun n j => by
    rw [hxm n]; exact (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hinfo : InfoAss M :=
    (Pe.cor_verify_c_info hd hDm hDd hDd0 hDf Nn h m hh hh1 hm hgrid hx hxm hAω
      (by rw [hf]; exact hfω) (by rw [hf]; exact hfω') (by rw [hg]; exact hgω) (by rw [hf]; exact hgω')
      hh0 hγd hcD (by simp only [hJ]; exact hC1) hΓ (by simp only [hJ]; exact hW) Θ Dd
      (P1ScoreFamily.fieldO Pe Nn x hx Dd) (P1ScoreFamily.trG Pe Nn x hx) (P1ScoreFamily.klG Pe Nn x hx)
      (P1ScoreFamily.klM' Pe Nn x hx)).2
  have hmain := genmle_paper_F5 P hR (K := Nn) (x := x) hx (Dset := Dd) hΘc hΘcv hΘU hΘ hC2 hDd hxD hN1 hNt hγd
    hinfo hid hH hHR hηs
  exact ⟨hinfo, hmain.1⟩

end P1ScoreLocal'

end MLEJets.Bridge
