import MLEJets.Bridge.FarUBlocks

/-!
# A trivial `FarBlockData` (one cube, no frequencies) from uniform eigenvalue bounds

The far bound of `cor:far` is a limit statement: only the budget, `κₙ → ∞` and `log 𝒩ₙ = o(κₙ)` for large `n` enter
(`farDensProb_tendsto_of_blocks`). The results ask for a `FarBlockData` at **every** `n`; at the finitely
many small `n` where the construction of `cor:far`(b) is not yet available, any block data will do. Here: one cube
(the whole far set), brackets `λI ≤ Σ_θ ≤ ΛI` with `δ = log(Λ/λ)`, no frequencies (`𝒦 = ∅`, empty blocks).

* `farBlock_empty`: the empty block (`m = 0`).
* **`farBlockData_crude`**: the `FarBlockData`. General.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.QuFar

open Matrix Real Finset GaussianLean MLEJets.FarBlocks

lemma psd_fin0 (A : Matrix (Fin 0) (Fin 0) ℝ) : A.PosSemidef := by
  rw [Subsingleton.elim A 0]; exact PosSemidef.zero

/-- The empty block of the statistic (`m = 0`). -/
def farBlock_empty {n : ℕ} (S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ) (ε ε' : ℝ) : FarBlock S₀ Ssig Sn ε ε' where
  m := 0
  W := 0
  hW := fun a b _ => Subsingleton.elim a b
  d₀ := fun _ => 1
  dg := fun _ => 1
  hd₀ := fun i => i.elim0
  hdg := fun i => i.elim0
  hA₀u := psd_fin0 _
  hA₀l := psd_fin0 _
  hsu := psd_fin0 _
  hsl := psd_fin0 _
  hn0 := psd_fin0 _
  hn := psd_fin0 _

/-- **A trivial `FarBlockData`** from `λI ≤ Σ_θ ≤ ΛI` on the far set (`0 < λ ≤ Λ`): one cube, `δ = log(Λ/λ)`,
`𝒦 = ∅`, `ε = ε' = δ' = 0`. -/
def farBlockData_crude {Θ ι κ' : Type*} [DecidableEq κ'] (c₀ : ℝ) {dim : ℕ} (S₀ : Matrix (Fin dim) (Fin dim) ℝ)
    (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ) (Θfar : Set Θ) (i₀ : ι) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (hlo : ∀ θ ∈ Θfar, (Sig θ - lam • (1 : Matrix (Fin dim) (Fin dim) ℝ)).PosSemidef)
    (hhi : ∀ θ ∈ Θfar, (Lam • (1 : Matrix (Fin dim) (Fin dim) ℝ) - Sig θ).PosSemidef) (L : ℝ) :
    FarBlockData Θ ι κ' c₀ S₀ Sig Θfar where
  s := {i₀}
  hs := singleton_nonempty _
  cube := fun _ => Θfar
  hcover := fun θ hθ => ⟨i₀, mem_singleton_self _, hθ⟩
  Sm := fun _ => lam • 1
  Ssig := fun _ => Lam • 1
  Sn := fun _ => 0
  hSm := fun _ => PosDef.one.smul hlam
  hSp := fun _ => by rw [add_zero]; exact PosDef.one.smul (hlam.trans_le hLam)
  δ := Real.log (Lam / lam)
  δ' := 0
  ε := 0
  ε' := 0
  L := L
  hδ0 := Real.log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  h0 := le_rfl
  h0' := le_rfl
  hε := by norm_num
  hbr1 := fun _ _ θ hθ => hlo θ hθ
  hbr2 := fun _ _ θ hθ => by rw [add_zero]; exact hhi θ hθ
  hbrδ := fun _ _ => by
    have e : exp (Real.log (Lam / lam)) = Lam / lam := exp_log (div_pos (hlam.trans_le hLam) hlam)
    rw [e, add_zero, smul_smul, div_mul_cancel₀ _ hlam.ne', sub_self]
    exact PosSemidef.zero
  K := ∅
  xp := fun _ _ => 0
  xc := fun _ _ => 0
  hδ' := fun _ _ k hk => absurd hk (Finset.notMem_empty k)
  hsep := fun _ _ => by simp
  bp := fun _ => farBlock_empty _ _ _ _ _
  bm := fun _ => farBlock_empty _ _ _ _ _
  hplus := fun _ _ i => i.elim0
  hminus := fun _ _ j => j.elim0
  kp := fun _ i => i.elim0
  km := fun _ j => j.elim0
  hkp := fun _ _ i => i.elim0
  hkm := fun _ _ j => j.elim0
  hcard := fun _ _ k hk => absurd hk (Finset.notMem_empty k)
  hx := fun _ _ i => i.elim0

end MLEJets.QuFar
