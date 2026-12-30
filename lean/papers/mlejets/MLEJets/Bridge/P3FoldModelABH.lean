import MLEJets.Bridge.P3L2RepSymb
import MLEJets.Bridge.P3PcKSymbAB
import MLEJets.Bridge.P3MleSets

/-!
# Part 3: the folded grid model with Assumptions A–B only for `η ∈ H` (`ass:H`(ii), `ass:J`(ii))

`P3FoldModelAB` asks for Assumptions A–B on an open `Θ' ⊆ ℝ^q × ℝ^r`. The paper (`supp/part3.tex`, `ass:H`(ii),
`ass:J`(ii)) asks for them only on `U × H`, `U` open in the jet coordinates and `H` the (compact) nuisance set; on
`U × H'` only `ass:H`(i) (`C²` in `(ϑ,η)` and the `η`-derivative bounds). This file states the model as in the paper:

* `P3FoldModelABH`: as `P3FoldModelAB` with `Θ'` replaced by `U ×ˢ H` (`U` open, no openness in `η`);
* `P3AssB2OnH`, `AssBC2H`, `EvenH`: (B2), the `C²`-in-`ϑ` clause of Assumption B and evenness on `U × H`;
* `toAB`: the model read through `ηH η = η` (`η ∈ H`), `η₀` (`η ∉ H`), on `Θ' = U × ℝ^r` (open). It coincides
  with the paper's model on `U × H` (`toAB_fθ`, `toAB_dθ`), which is the only place the statements below read it,
  and satisfies the hypotheses of `P3FoldModelAB` because Assumptions A–B only involve `ϑ` and `ω` at fixed `η`
  (`toAB_B2`, `toAB_assBC2`, `toAB_even`, `toAB_Uθ`, `toAB_convex`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The paper's inputs for the folded grid model, Assumptions A–B on `U × H` only** (`ass:H`(ii), `ass:J`(ii)):
the spectral densities `f_{ϑ,η}` (any function of `(ϑ,η)`), with Assumptions A–B (`P3AssABEuclid`), `∂_{ϑ_a}f = d_af`
and measurability for `(ϑ,η) ∈ U × H`, `U` open, `(ϑ₀,η₀) ∈ U × H`; the grid design `xⱼ = h mⱼ`. -/
structure P3FoldModelABH (q r d : ℕ) where
  N : ℕ → ℕ
  ϑ0 : P3Vec q
  η0 : P3Vec r
  Δ : ℕ → Fin q → ℝ
  noise : Option (Fin q)
  h : ℕ → ℝ
  m : ∀ n, Fin (N n) → (Fin d → ℤ)
  U : Set (P3Vec q)
  H : Set (P3Vec r)
  fθ : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ
  dθ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ
  d2θ : P3Vec q × P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ
  γ : Fin q → ℝ
  c : ℝ
  C : ℝ
  A : ℝ
  s : ℝ
  hAB : P3AssABEuclid (U ×ˢ H) fθ dθ d2θ γ c C A s
  U_open : IsOpen U
  ϑ0_mem : ϑ0 ∈ U
  η0_mem : η0 ∈ H
  /-- (B1): `d_af_θ = ∂_{ϑ_a}f_θ` on `U × H` -/
  hdiff : ∀ p ∈ U ×ˢ H, ∀ a ω, HasDerivAt
    (fun τ : ℝ => fθ (p + τ • ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))) ω) (dθ p a ω) 0
  fθ_meas : ∀ p ∈ U ×ˢ H, Measurable (fθ p)
  dθ_meas : ∀ p ∈ U ×ˢ H, ∀ a, Measurable (dθ p a)
  Δ_pos : ∀ n a, 0 < Δ n a
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  hm : ∀ n, Function.Injective (m n)

namespace P3FoldModelABH

open Classical

variable (M : P3FoldModelABH q r d)

/-- The nuisance read inside `H`: `η` for `η ∈ H`, `η₀` otherwise. -/
noncomputable def ηH (η : P3Vec r) : P3Vec r := if η ∈ M.H then η else M.η0

lemma ηH_mem (η : P3Vec r) : M.ηH η ∈ M.H := by
  unfold ηH; split_ifs with h
  · exact h
  · exact M.η0_mem

lemma ηH_of_mem {η : P3Vec r} (h : η ∈ M.H) : M.ηH η = η := ite_eq_left h

/-- `(ϑ, η) ↦ (ϑ, ηH η)`. -/
noncomputable def pH (p : P3Vec q × P3Vec r) : P3Vec q × P3Vec r := (p.1, M.ηH p.2)

lemma pH_mem {p : P3Vec q × P3Vec r} (hp : p.1 ∈ M.U) : M.pH p ∈ M.U ×ˢ M.H := ⟨hp, M.ηH_mem p.2⟩

lemma pH_of_mem {p : P3Vec q × P3Vec r} (hp : p.2 ∈ M.H) : M.pH p = p := by
  unfold pH; rw [M.ηH_of_mem hp]

/-- **The model as a `P3FoldModelAB`**: densities read at `(ϑ, ηH η)`, `Θ' = U × ℝ^r`. -/
noncomputable def toAB : P3FoldModelAB q r d where
  N := M.N
  ϑ0 := M.ϑ0
  η0 := M.η0
  Δ := M.Δ
  noise := M.noise
  h := M.h
  m := M.m
  Θ' := {p | p.1 ∈ M.U}
  fθ p := M.fθ (M.pH p)
  dθ p := M.dθ (M.pH p)
  d2θ p := M.d2θ (M.pH p)
  γ := M.γ
  c := M.c
  C := M.C
  A := M.A
  s := M.s
  hAB :=
    { c_pos := M.hAB.c_pos
      A_nonneg := M.hAB.A_nonneg
      s_gt := M.hAB.s_gt
      γ_nonneg := M.hAB.γ_nonneg
      lo := fun p hp => M.hAB.lo _ (M.pH_mem hp)
      hi := fun p hp => M.hAB.hi _ (M.pH_mem hp)
      d1 := fun p hp => M.hAB.d1 _ (M.pH_mem hp)
      d2 := fun p hp => M.hAB.d2 _ (M.pH_mem hp) }
  isOpen := M.U_open.preimage continuous_fst
  mem0 := M.ϑ0_mem
  hdiff := fun p hp a ω => by
    have h := M.hdiff _ (M.pH_mem hp) a ω
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp [pH]
  fθ_meas := fun p hp => M.fθ_meas _ (M.pH_mem hp)
  dθ_meas := fun p hp a => M.dθ_meas _ (M.pH_mem hp) a
  Δ_pos := M.Δ_pos
  hh := M.hh
  hh1 := M.hh1
  hm := M.hm

lemma toAB_Θ' : M.toAB.Θ' = {p | p.1 ∈ M.U} := rfl

lemma toAB_fθ {p : P3Vec q × P3Vec r} (hp : p.2 ∈ M.H) : M.toAB.fθ p = M.fθ p := by
  show M.fθ (M.pH p) = _; rw [M.pH_of_mem hp]

lemma toAB_dθ {p : P3Vec q × P3Vec r} (hp : p.2 ∈ M.H) : M.toAB.dθ p = M.dθ p := by
  show M.dθ (M.pH p) = _; rw [M.pH_of_mem hp]

lemma toAB_Uθ : M.toAB.Uθ = M.U := rfl

lemma toAB_convex (hU : Convex ℝ M.U) : Convex ℝ M.toAB.Θ' := by
  have h := hU.prod (convex_univ : Convex ℝ (Set.univ : Set (P3Vec r)))
  have e : M.U ×ˢ (Set.univ : Set (P3Vec r)) = M.toAB.Θ' := by ext p; simp [toAB_Θ']
  rwa [e] at h

/-- **(B2) of Assumption B on `U × H`**. -/
structure P3AssB2OnH (f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (Aω : ℝ) : Prop where
  Aω_nonneg : 0 ≤ Aω
  hf : ∀ p ∈ M.U ×ˢ M.H, ∀ η, HasFDerivAt (M.fθ p) (f' p η) η
  hf' : ∀ p ∈ M.U ×ˢ M.H, ∀ η, ‖f' p η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ p η
  hd : ∀ p ∈ M.U ×ˢ M.H, ∀ a η, HasFDerivAt (M.dθ p a) (d' p a η) η
  hd' : ∀ p ∈ M.U ×ˢ M.H, ∀ a η, ‖d' p a η‖ ≤
    Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ p η

/-- `U × H` in the coordinates `ℝ^q × ℝ^r`. -/
def ΘcH : Set ((Fin q → ℝ) × P3Vec r) := {p | (WithLp.toLp 2 p.1, p.2) ∈ M.U ×ˢ M.H}

/-- **The `C²` clause of Assumption B on `U × H`** (`dθ`, `d2θ` the `ϑ`-partial derivatives, `d2θ` continuous). -/
abbrev AssBC2H : Prop :=
  P3AssBDiff M.ΘcH (fun p => M.fθ (WithLp.toLp 2 p.1, p.2)) (fun p => M.dθ (WithLp.toLp 2 p.1, p.2))
    (fun p => M.d2θ (WithLp.toLp 2 p.1, p.2))

/-- Evenness in `ω` on `U × H`. -/
def EvenH : Prop := ∀ p ∈ M.U ×ˢ M.H, ∀ ω, M.fθ p (-ω) = M.fθ p ω

variable {M}

theorem toAB_B2 {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ}
    (hB2 : M.P3AssB2OnH f' d' Aω) :
    M.toAB.P3AssB2On (fun p => f' (M.pH p)) (fun p => d' (M.pH p)) Aω where
  Aω_nonneg := hB2.Aω_nonneg
  hf p hp η := hB2.hf _ (M.pH_mem hp) η
  hf' p hp η := hB2.hf' _ (M.pH_mem hp) η
  hd p hp a η := hB2.hd _ (M.pH_mem hp) a η
  hd' p hp a η := hB2.hd' _ (M.pH_mem hp) a η

theorem toAB_even (he : M.EvenH) : ∀ p ∈ M.toAB.Θ', ∀ ω, M.toAB.fθ p (-ω) = M.toAB.fθ p ω :=
  fun p hp ω => he _ (M.pH_mem hp) ω

theorem toAB_assBC2 (hB : M.AssBC2H) : M.toAB.AssBC2 where
  open_slice e := M.U_open.preimage (PiLp.continuous_toLp 2 _)
  d1 p hp ω := by
    have h := hB.d1 (p.1, M.ηH p.2) ⟨hp, M.ηH_mem p.2⟩ ω
    exact h
  d2 p hp a ω := by
    have h := hB.d2 (p.1, M.ηH p.2) ⟨hp, M.ηH_mem p.2⟩ a ω
    exact h
  cont2 e a b ω := by
    have h := hB.cont2 (M.ηH e) a b ω
    refine h.mono fun t ht => ?_
    exact ⟨ht, M.ηH_mem e⟩

end P3FoldModelABH

end MLEJets.Bridge
