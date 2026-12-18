import MLEJets.Bridge.Part3ElemInputs
import MLEJets.Bridge.P3InfoUpperConcrete
import GaussianLean.Fourier.ChristoffelPeriodic

/-!
# E2: the periodic local masses for the grid design (`P3ChristDesign`, `P3ChristDesignR`)

Paper: `supp/tool_trace.tex` (`gd-lem:christ` case (b), `lem:christoffel`), `supp/part3.tex` (`lem:pc-facts`(ii),
`lem:pc-local`). The general results are in `GaussianLean.Fourier.ChristoffelPeriodic` (`localMass_gridNorm`); here:

* `p3ChristDesign_of_periodic`, `p3ChristDesignR_of_periodic`: the design inputs for a measurable `Λ_h^*`-periodic
  `F_h` and designs `T_h ⊂ D ∩ hℤ^d` (`G_h = hℤ^d ∩ D`), with `r = d+1`, `C_d = foldOneConst 1 (d+1) d`;
  `p3ChristDesign_foldE`, `p3ChristDesignR_foldE`: the instance `F_h = f_h`;
* `pc_facts_ii_foldE`: `lem:pc-facts`(ii) for `F = f_h` (E1 and E2 discharged);
* `christoffel_fold_unif`: `lem:christoffel` for `f_{θ,h}`, uniformly in `θ ∈ Θ'`, from the Euclidean bounds of
  Assumptions A–B (two-sided `(1+|ω|)^{-s}` bounds, `|∇_ωf_θ| ≤ A(1+|ω|)^{-1}f_θ`, uniform constants);
* `localM_of_rep_foldE`, `p3PaperHyp0_of_grid_foldE`: `localM_of_rep`, `p3PaperHyp0_of_grid` with `P3ChristDesign` and
  `P3PcFactsHyp` discharged for `F_h = f_h` and the grid design;
* `p3PcInfoUpper_of_grid_periodic`, `P3_thm_info_concrete_upper_grid`: the upper half of D7 and `thm:info` with
  `P3ChristDesignR` discharged.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The grid design `T_h ⊂ G_h = hℤ^d ∩ D`. -/
def P3GridDesign (h : ℕ → ℝ) (Tg : ℕ → Finset E) (D : Set E) : Prop :=
  ∀ n, ∀ t ∈ Tg n, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d (h n) k

lemma foldOneConst_succ_nonneg : 0 ≤ foldOneConst 1 ((d : ℝ) + 1) d := foldOneConst_nonneg zero_le_one

/-- **E2 at every radius `R < π/h`** for a measurable `Λ_h^*`-periodic `F_h` and the grid design. -/
theorem p3ChristDesignR_of_periodic {Fh : ℝ → E → ℝ} {h : ℕ → ℝ} {Tg : ℕ → Finset E} {D : Set E}
    (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Measurable (Fh (h n))) (hper : ∀ n q ω, Fh (h n) (ω + dualPt (h n) q) = Fh (h n) ω)
    (hT : P3GridDesign h Tg D) :
    P3ChristDesignR Fh h Tg D ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) where
  bdd := hD
  vol := hD0
  Cd_nonneg := foldOneConst_succ_nonneg
  sub n t ht := (hT n t ht).1
  mass n R _ hR := localMass_gridNorm (hh n) (hh1 n) (hm n) (hper n) (fun t ht => (hT n t ht).2) hR
    (by linarith)

/-- **E2 at radius `0`** (`P3ChristDesign`) for a measurable `Λ_h^*`-periodic `F_h` and the grid design. -/
theorem p3ChristDesign_of_periodic {Fh : ℝ → E → ℝ} {h : ℕ → ℝ} {Tg : ℕ → Finset E} {D : Set E}
    (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Measurable (Fh (h n))) (hper : ∀ n q ω, Fh (h n) (ω + dualPt (h n) q) = Fh (h n) ω)
    (hT : P3GridDesign h Tg D) :
    P3ChristDesign Fh h Tg D ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) := by
  have H := p3ChristDesignR_of_periodic hD hD0 hh hh1 hm hper hT
  exact ⟨H.bdd, H.vol, H.Cd_nonneg, H.sub, fun n => H.mass n 0 le_rfl (by have := hh n; positivity)⟩

/-- **E2 for `F_h = f_h`**, every radius `R < π/h`. -/
theorem p3ChristDesignR_foldE {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {h : ℕ → ℝ} {Tg : ℕ → Finset E}
    {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hT : P3GridDesign h Tg D) :
    P3ChristDesignR (fun h => foldE h f) h Tg D ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) :=
  p3ChristDesignR_of_periodic hD hD0 hh hh1 (fun _ => measurable_foldE hf _) (fun _ => foldE_add_dual _ f) hT

/-- **E2 for `F_h = f_h`**, radius `0`. -/
theorem p3ChristDesign_foldE {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {h : ℕ → ℝ} {Tg : ℕ → Finset E}
    {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hT : P3GridDesign h Tg D) :
    P3ChristDesign (fun h => foldE h f) h Tg D ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) :=
  p3ChristDesign_of_periodic hD hD0 hh hh1 (fun _ => measurable_foldE hf _) (fun _ => foldE_add_dual _ f) hT

/-- **`lem:pc-facts`(ii) for `F = f_h`** (a single density with `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, `s > d`,
`|∇_ωf| ≤ A(1+|ω|)^{-1}f`), no remaining input: `Π(ω,ω) ≤ C₀` (in the form `f_h(ω)|p(ω)|² ≤ C₀‖p‖²_{f,h}`) for all `ω`,
`h ≤ 1`, and for every `ε > 0` the sharp bound `(1+ε)|D̄|(2π)^{-d}` on `C_h ∩ {|ω| ≥ ρ₀}`, `h ≤ h₀`, for every design
`T ⊂ G_h`. -/
theorem pc_facts_ii_foldE {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η)
    {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm (fun h => foldE h f) h (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, foldE h f ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k) →
      ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N →
      gridNorm (fun h => foldE h f) h (trigPoly T a) ≤ ENNReal.ofReal N →
      foldE h f ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ d) * N) := by
  have H := p3PcFactsHyp_foldE_euclid hc hlo hhi hs hA hmeas hf hf'
  have := christoffel_grid_periodic hD hD0 (fun h => foldE h f) H.CF_nonneg H.pos H.meas
    (fun h _ => foldE_add_dual h f) H.ratio H.grad
  simpa [finrank_euclideanSpace] using this

/-- **`lem:christoffel` for `f_{θ,h}`, uniformly in `θ ∈ Θ'`** (no remaining input), from the Euclidean bounds of
Assumptions A–B with uniform constants: `c(1+|ω|)^{-s} ≤ f_θ ≤ C(1+|ω|)^{-s}`, `s > d`, `f_θ` measurable,
differentiable with `|∇_ωf_θ| ≤ A(1+|ω|)^{-1}f_θ`. (1) `C₀` with `f_{θ,h}(ω)|p(ω)|² ≤ C₀N` for all `ω`, `h ≤ 1`,
`θ ∈ Θ'`; (2) for every `ε > 0`, `ρ₀`, `h₀` with the bound `(1+ε)|D̄|(2π)^{-d}N` for `ω ∈ C_h`, `|ω| ≥ ρ₀`, `h ≤ h₀`,
`θ ∈ Θ'`. Designs `T ⊂ G_h`, `‖p‖²_{f_θ,h} ≤ N`. -/
theorem christoffel_fold_unif {P : Type*} {Θ' : Set P} {fθ : P → (Fin d → ℝ) → ℝ}
    {fθ' : P → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ θ ∈ Θ', ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ fθ θ η)
    (hhi : ∀ θ ∈ Θ', ∀ η, fθ θ η ≤ C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : ∀ θ ∈ Θ', Measurable (fθ θ))
    (hf : ∀ θ ∈ Θ', ∀ η, HasFDerivAt (fθ θ) (fθ' θ η) η)
    (hf' : ∀ θ ∈ Θ', ∀ η, ‖fθ' θ η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * fθ θ η)
    {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ θ ∈ Θ', ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm (fun h => foldE h (fθ θ)) h (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, foldE h (fθ θ) ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ θ ∈ Θ', ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k) →
      ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N →
      gridNorm (fun h => foldE h (fθ θ)) h (trigPoly T a) ≤ ENNReal.ofReal N →
      foldE h (fθ θ) ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ d) * N) := by
  set CF := foldOneConst (max C 0) s d / (c * (max 1 √d) ^ (-s))
  set Cg := max 1 √d * A
  have HF : ∀ θ ∈ Θ', P3PcFactsHyp (fun h => foldE h (fθ θ)) CF s Cg := fun θ hθ =>
    p3PcFactsHyp_foldE_euclid hc (hlo θ hθ) (fun η => (hhi θ hθ η).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hs hA (hmeas θ hθ) (hf θ hθ) (hf' θ hθ)
  have hCF : 0 ≤ CF := div_nonneg (foldOneConst_nonneg (le_max_right _ _))
    (mul_nonneg hc.le (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
  have hCg : 0 ≤ Cg := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hA
  obtain ⟨H1, H2⟩ := christoffel_grid_periodic_unif hD hD0 (M := s) hCF hCg
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C₀, hC₀, hb⟩ := H1
    refine ⟨C₀, hC₀, fun h hh hh1 θ hθ T hT a N hN0 hN ω => ?_⟩
    have H := HF θ hθ
    exact hb h hh hh1 (foldE h (fθ θ)) (H.pos h hh) (H.meas h) (foldE_add_dual h _) (H.ratio h hh hh1) T hT a N
      hN0 hN ω
  · obtain ⟨ρ₀, h₀, hh₀, hh₀1, hb⟩ := H2 ε hε
    refine ⟨ρ₀, h₀, hh₀, hh₀1, fun h hh hhh₀ θ hθ T hT ω hω hωρ a N hN0 hN => ?_⟩
    have H := HF θ hθ
    have := hb _ H.pos H.meas (fun h _ => foldE_add_dual h _) H.ratio H.grad h hh hhh₀ T hT ω hω hωρ a N hN0 hN
    simpa [finrank_euclideanSpace] using this

/-! ### Wiring: `lem:pc-local` (`localM_of_rep`), `P3PaperHyp0`, the upper half of D7 -/

section Wiring

variable {r' : ℕ} {m : ℕ → ℕ} {R : FinRep q (P3Vec r') m} {h : ℕ → ℝ} {γ : Fin q → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (R.K n) → (EuclideanSpace ℝ (Fin d))} {lam : ∀ n, Fin (R.K n) → ℝ} {Cs : ℝ} {Δ : ℕ → Fin q → ℝ}
  {Dd : Set (EuclideanSpace ℝ (Fin d))} {Aex : ℝ}

/-- **`localM_of_rep` for `F_h = f_h` and the grid design**: `P3ChristDesign` (E2) and `P3PcFactsHyp` (E1) discharged;
remaining: the grid representation `P3GridRep`, the envelope systems and (V2) `P3PcLocalSymb`. -/
theorem localM_of_rep_foldE {𝒰 : ℕ → Set (Fin q → ℝ)} {f : (Fin d → ℝ) → ℝ}
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η)
    (RL : P3GridRep R h γ (fun h => foldE h f) Tg node lam Cs Δ)
    (hD : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal) (hT : P3GridDesign h Tg Dd)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ Δ n a) (hsymb : P3PcLocalSymb R Δ h γ node Cs 𝒰) : R.LocalM := by
  have hdes : P3ChristDesign (fun h => foldE h f) h Tg Dd ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) :=
    p3ChristDesign_foldE hmeas hD hD0 hh hh1 hT
  have hPF := p3PcFactsHyp_foldE_euclid hc hlo hhi hs hA hmeas hf hf'
  exact localM_of_rep RL hdes hPF hh hh1 hES hΔ0 hsymb

end Wiring

section PaperHyp0Grid

variable {r : ℕ} {D : P3CovData q r} {F : FinRep q (P3Vec r) D.N} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
  {w : ℝ → ℝ} {lam : ∀ n, Fin (F.K n) → ℝ} {𝒰₀ : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}

/-- **`P3PaperHyp0` from the finite-form hypotheses and the grid route, E1 and E2 discharged** (`F_h = f_h`, grid
design `T_h ⊂ hℤ^d ∩ D`). -/
theorem p3PaperHyp0_of_grid_foldE (Aₜ : P3Atoms q r D.N) (hF : D.P3FinHyps F V w lam 𝒰₀ H₀)
    {h : ℕ → ℝ} {γ : Fin q → ℝ} {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η)
    {Tg : ℕ → Finset E} {node : ∀ n, Fin (F.K n) → E}
    {lam' : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {Δ : ℕ → Fin q → ℝ} {Dd : Set E} {Aex : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
    (RL : P3GridRep F h γ (fun h => foldE h f) Tg node lam' Cs Δ)
    (hD : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal) (hT : P3GridDesign h Tg Dd)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ Δ n a) (hsymb : P3PcLocalSymb F Δ h γ node Cs 𝒰) :
    P3PaperHyp0 (D.toModel Aₜ) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) F V :=
  p3PaperHyp0_of_grid Aₜ hF RL (p3ChristDesign_foldE hmeas hD hD0 hh hh1 hT)
    (p3PcFactsHyp_foldE_euclid hc hlo hhi hs hA hmeas hf hf') hh hh1 hES hΔ0 hsymb

end PaperHyp0Grid

/-- **Upper half of D7 with `P3ChristDesignR` discharged** (measurable periodic `F_h`, distinct grid points
`x_n(j) ∈ hℤ^d ∩ D`). -/
theorem p3PcInfoUpper_of_grid_periodic {N : ℕ → ℕ} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    {g : Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {Δ : ℕ → Fin q → ℝ}
    {Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ} {dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (Fh : ℝ → E → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg) (hFe : ∀ h ω, Fh h (-ω) = Fh h ω)
    (hper : ∀ n q ω, Fh (h n) (ω + dualPt (h n) q) = Fh (h n) ω)
    (x : ∀ n, Fin (N n) → E) (hx : ∀ n, Function.Injective (x n)) {D : Set E}
    (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hxg : ∀ n j, x n j ∈ D ∧ ∃ k : Fin d → ℤ, x n j = latticePt d (h n) k)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    (hFint : ∀ n, IntegrableOn (Fh (h n)) (Ch (h n)))
    (hSig : ∀ n, Sig n 0 = specCov volume (x n) ((Ch (h n) : Set E).indicator (Fh (h n))))
    (hdSig : ∀ n a, dSig n a = specCov volume (x n)
      (fun ω => p3Sym h f g n a (WithLp.ofLp ω) * (Ch (h n) : Set E).indicator (Fh (h n)) ω))
    (hpd : ∀ n, (Sig n 0).PosDef)
    (hΔ : ∀ n a, 0 ≤ Δ n a) (hγ : ∀ a, 0 ≤ γ a)
    (hsm : ∀ n a, Measurable (p3Sym h f g n a))
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym h f g n a ω| ≤ K * mEnv (h n) (γ a) ω) :
    P3PcInfoUpper h f g γ Δ Sig dSig ((volume (closure D)).toReal / (2 * π) ^ d) := by
  have hT : P3GridDesign h (fun n => Finset.univ.image (x n)) D := fun n t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact hxg n j
  exact p3PcInfoUpper_of_grid Fh hF hFe x hx (p3ChristDesignR_of_periodic hD hD0 hh hh1 (fun n => hF.meas _) hper hT)
    hh hh1 htend hFint hSig hdSig hpd hΔ hγ hsm hK hsb

section PcLocalGrid

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A cD : ℝ}
  {F : FinRep q (P3Vec r) M.N} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {CF Mx Cg : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}

/-- **`lem:pc-local` with E2 discharged**: `hypPcLocal_of_link` for a measurable `Λ_h^*`-periodic `F_h` and the grid
design `T_h ⊂ hℤ^d ∩ D` (`P3ChristDesign` from `p3ChristDesign_of_periodic`). -/
theorem hypPcLocal_of_link_grid (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (hm : ∀ n, Measurable (Fh (h n)))
    (hper : ∀ n q ω, Fh (h n) (ω + dualPt (h n) q) = Fh (h n) ω) (hT : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (hnorm : G.normJ) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : G.HypPcLocal nobs Γ :=
  by
  have hdes : P3ChristDesign Fh h Tg D ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) :=
    p3ChristDesign_of_periodic hD hD0 L.hh L.hh1 hm hper hT
  exact hypPcLocal_of_link L LI LL hdes hfacts hsymb hnorm nobs Γ

end PcLocalGrid

namespace P3CovData

variable {r : ℕ} (D : P3CovData q r)

/-- **`thm:info` on the concrete model and grid, upper half of D7 proved, `P3ChristDesignR` discharged** (measurable
periodic `F_h`, distinct grid points in `hℤ^d ∩ D_d`); remaining: the lower half `P3PcInfoLower`, `s_a ∈ L²(C_h)`, the
grid realization and the inputs of `lem:pc-facts`. -/
theorem P3_thm_info_concrete_upper_grid (A : P3Atoms q r D.N) (G : P3GridData (D.toModel A) d)
    (hΔ : ∀ n a, D.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0)))
    (Fh : ℝ → E → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω) (hper : ∀ n q ω, Fh (G.h n) (ω + dualPt (G.h n) q) = Fh (G.h n) ω)
    (x : ∀ n, Fin (D.N n) → E) (hx : ∀ n, Function.Injective (x n))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hxg : ∀ n j, x n j ∈ Dd ∧ ∃ k : Fin d → ℤ, x n j = latticePt d (G.h n) k)
    (htend : Tendsto G.h atTop (𝓝 0)) (hFint : ∀ n, IntegrableOn (Fh (G.h n)) (Ch (G.h n)))
    (hSig : ∀ n, D.Sig n 0 D.η0 = specCov volume (x n) ((Ch (G.h n) : Set _).indicator (Fh (G.h n))))
    (hdSig : ∀ n a, D.dSig n D.η0 a = specCov volume (x n)
      (fun ω => p3Sym G.h G.f G.g n a (WithLp.ofLp ω) * (Ch (G.h n) : Set _).indicator (Fh (G.h n)) ω))
    (hγ : ∀ a, 0 ≤ G.γ a) (hsm : ∀ n a, Measurable (p3Sym G.h G.f G.g n a))
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym G.h G.f G.g n a ω| ≤ K * mEnv (G.h n) (G.γ a) ω)
    (hcD : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hlow : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a))
        (fun n => (D.toModel A).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (D.toModel A).η0) G.γ G.s →
      P3PcInfoLower G.h G.f G.g G.γ (D.toModel A).Δ (N := (D.toModel A).N) (fun n u => D.Sig n u D.η0)
        (fun n a => D.dSig n D.η0 a) G.cD)
    (hA : G.toGrid.AssAB (D.toModel A).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((D.toModel A).Δ n)
      ((D.toModel A).Info n 0 (D.toModel A).η0 - G.toGrid.Jw n 0 (D.toModel A).η0)) atTop (𝓝 0) := by
  have hT : P3GridDesign G.h (fun n => Finset.univ.image (x n)) Dd := fun n t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact hxg n j
  have hdes : P3ChristDesignR Fh G.h (fun n => Finset.univ.image (x n)) Dd ((d : ℝ) + 1)
      (foldOneConst 1 ((d : ℝ) + 1) d) :=
    p3ChristDesignR_of_periodic hDd hDd0 G.hh G.hh1 (fun n => hF.meas _) hper hT
  exact D.P3_thm_info_concrete_upper A G hΔ hL2 Fh hF hFe x hx hdes htend hFint hSig hdSig hγ hsm hK
    hsb hcD hlow hA hC1

end P3CovData

end MLEJets.Bridge
