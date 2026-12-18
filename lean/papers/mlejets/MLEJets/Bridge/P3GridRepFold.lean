import MLEJets.Bridge.P3ChristDesignGrid
import MLEJets.Bridge.ConcreteP3Atoms
import GaussianLean.Lattice.CellVolumes

/-!
# The finite-`dω` fields of `P3GridRep` for the folded representation

`gridRep_ofFold` (`MLEJets.Bridge.ConcreteP3Atoms`) left four fields of `P3GridRep` as hypotheses: `1 ≤ Cs`, the
Christoffel bound at the nodes `mu_le` (`μ_j ≤ Π(ω_j,ω_j)λ_j`) and the finite forms `lam_ball`, `lam_int` of `dω`.
The paper has no discretization (`μ = Π(ω,ω)dω` on `L²(C_h)`); in the finite representation these fields are
properties of the nodes, weights and the whitening `Φ`. Here:

* the weights are **cell volumes** `λ_j = |S_j|` for measurable, pairwise disjoint cells `S_j ⊆ C_h` within (sup)
  distance `r_L` of the node `ω_j` (`P3FoldCells`), and `ρ_j = |ω_j|`; then `lam_nonneg`, `lam_ball`
  (`∑_{ρ_j≤A}λ_j ≤ (2(1+r_L))^dA^d`) and `lam_int` (`∑_jm_{γ_a}(ω_j)²λ_j ≤ (∑_b(1+r_L)^{2γ_b})∫_{C_h}m_{γ_a}²`, from
  `m_γ(ω_j) ≤ (1+r_L)^γm_γ(ω)` on `S_j`, `mEnv_shift`) are **proved** (`lamBall_cells`, `lamInt_cells`);
* `mu_le` is **proved** from the sampling reading of the whitening `P3FoldSample`: every unit vector `v` of the
  whitened coordinates is, at node `j`, dominated by `√λ_j F_h(ω_j)^{1/2}|p(ω_j)|` for a trigonometric polynomial `p`
  on the design with `‖p‖²_{F,h} ≤ 1` (`muLe_of_sample`; test with `v = Φ_{j·}/|Φ_{j·}|`);
* `1 ≤ Cs`: `P3PcLocalSymb` is monotone in `Cs` (`P3PcLocalSymb.mono_Cs`), so the representation is built with
  `max Cs 1`.

Result: `gridRep_ofFold_cells` (**`P3GridRep`** for the folded representation from cells and sampling), and the
wirings `localM_ofFold_cells`, `p3PaperHyp0_ofFold_cells` (`P3PaperHyp0`, `F_h = f_h`), `hypPcLocal_ofFold_cells`
(`lem:pc-local` for the concrete atoms).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid GaussianLean.CellVolumes

set_option linter.unusedSectionVars false

variable {d q : ℕ}

/-- **Cells of the nodes** (finite `dω` on `C_h`): measurable, pairwise disjoint cells `S_j ⊆ C_h` within sup distance
`r_L` of the node `ω_j`. The weights are the cell volumes `λ_j = |S_j|`. -/
structure P3FoldCells {K : ℕ → ℕ} (h : ℕ → ℝ) (node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (S : ∀ n, Fin (K n) → Set (Fin d → ℝ))
    (rL : ℝ) : Prop where
  rL_nonneg : 0 ≤ rL
  meas : ∀ n j, MeasurableSet (S n j)
  disj : ∀ n, Pairwise (Function.onFun Disjoint (S n))
  sub : ∀ n j, S n j ⊆ gridCube (h n) 0
  near : ∀ n j, ∀ ω ∈ S n j, ‖ω - WithLp.ofLp (node n j)‖ ≤ rL

/-- The cell volumes `λ_j = |S_j|`. -/
noncomputable def cellLam {K : ℕ → ℕ} (S : ∀ n, Fin (K n) → Set (Fin d → ℝ)) : ∀ n, Fin (K n) → ℝ :=
  fun n j => (volume (S n j)).toReal

/-- **Sampling reading of the whitening at the nodes** (the finite form of `Φa = F^{1/2}â`): every unit vector `v` of
the whitened coordinates is, at node `j`, dominated by `λ_jF_h(ω_j)|p(ω_j)|²` for a trigonometric polynomial `p` on
the design with `‖p‖²_{F,h} ≤ 1`. -/
def P3FoldSample {K m : ℕ → ℕ} (Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ) (Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℕ → ℝ)
    (Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (lam : ∀ n, Fin (K n) → ℝ) : Prop :=
  ∀ n j (v : Fin (m n) → ℝ), ∑ i, v i ^ 2 ≤ 1 → ∃ a : EuclideanSpace ℝ (Fin d) → ℂ, gridNorm Fh (h n) (trigPoly (Tg n) a) ≤ 1 ∧
    (Φ n *ᵥ v) j ^ 2 ≤ lam n j * (Fh (h n) (node n j) * ‖trigPoly (Tg n) a (node n j)‖ ^ 2)

section Fields

variable {K m : ℕ → ℕ} {h : ℕ → ℝ} {node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {S : ∀ n, Fin (K n) → Set (Fin d → ℝ)} {rL : ℝ}

lemma cellLam_nonneg (n : ℕ) (j : Fin (K n)) : 0 ≤ cellLam S n j := ENNReal.toReal_nonneg

/-- **`lam_ball` for cell volumes**, `ρ_j = |ω_j|`. -/
theorem lamBall_cells (hS : P3FoldCells h node S rL) :
    ∃ Cv : ℝ, ∀ n, ∀ A : ℝ, 1 ≤ A →
      ∑ j ∈ Finset.univ.filter (fun j => ‖WithLp.ofLp (node n j)‖ ≤ A), cellLam S n j ≤ Cv * A ^ d := by
  refine ⟨(2 * (1 + rL)) ^ d, fun n A hA => ?_⟩
  have hr := hS.rL_nonneg
  refine (sum_cellVol_le_ball Finset.univ (S n) (fun j => WithLp.ofLp (node n j)) hr (by linarith) (hS.meas n)
    (hS.disj n) (hS.near n)).trans ?_
  have hAr : 2 * (A + rL) ≤ 2 * (1 + rL) * A := by
    have := mul_le_mul_of_nonneg_left hA hr
    linarith
  calc (2 * (A + rL)) ^ d ≤ (2 * (1 + rL) * A) ^ d := pow_le_pow_left₀ (by linarith) hAr d
    _ = (2 * (1 + rL)) ^ d * A ^ d := mul_pow _ _ _

/-- **`lam_int` for cell volumes** (`γ_a ≥ 0`). -/
theorem lamInt_cells (hS : P3FoldCells h node S rL) {γ : Fin q → ℝ} (hγ : ∀ a, 0 ≤ γ a) :
    ∃ Cl : ℝ, ∀ n a, ∑ j, mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ^ 2 * cellLam S n j ≤
      Cl * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2 := by
  have hr := hS.rL_nonneg
  set c : Fin q → ℝ := fun a => ((1 + rL) ^ γ a) ^ 2
  refine ⟨∑ b, c b, fun n a => ?_⟩
  have hc0 : ∀ b, 0 ≤ c b := fun b => sq_nonneg _
  have hI : 0 ≤ ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  have key := sum_cell_le_setIntegral Finset.univ (S n) (fun j => WithLp.ofLp (node n j)) (hc0 a) (hS.meas n)
    (hS.disj n) (hS.sub n) (volume_gridCube_ne_top _ _)
    (integrableOn_gridCube ((continuous_mEnv (h n) (γ a)).pow 2) _ _) (fun _ => sq_nonneg _)
    (g := fun ω => mEnv (h n) (γ a) ω ^ 2) (fun j ω hω => by
      have hsh := (mEnv_shift (h := h n) (hγ a) ω (WithLp.ofLp (node n j) - ω)).2
      rw [add_sub_cancel] at hsh
      have hn : ‖WithLp.ofLp (node n j) - ω‖ ≤ rL := by rw [norm_sub_rev]; exact hS.near n j ω hω
      have h1 : (1 + ‖WithLp.ofLp (node n j) - ω‖) ^ γ a ≤ (1 + rL) ^ γ a :=
        rpow_le_rpow (by positivity) (by linarith) (hγ a)
      have h2 : mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ≤ (1 + rL) ^ γ a * mEnv (h n) (γ a) ω :=
        hsh.trans (mul_le_mul_of_nonneg_right h1 (mEnv_nonneg _ _ _))
      show mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ^ 2 ≤ ((1 + rL) ^ γ a) ^ 2 * mEnv (h n) (γ a) ω ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mEnv_nonneg _ _ _) h2 2)
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hI)
  exact Finset.single_le_sum (fun b _ => hc0 b) (Finset.mem_univ a)

/-- **`mu_le` from the sampling reading**: `μ⁰_j = ∑_iΦ_{ji}² ≤ κλ_j` whenever `κ` bounds the Christoffel function
at `ω_j` (`F_h(ω_j)|p(ω_j)|² ≤ κ` for `‖p‖²_{F,h} ≤ 1`). -/
theorem muLe_of_sample {Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ} {Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    {lam : ∀ n, Fin (K n) → ℝ} (hlam : ∀ n j, 0 ≤ lam n j) (hs : P3FoldSample Φ Fh h Tg node lam)
    (n : ℕ) (j : Fin (K n)) (κ : ℝ)
    (hκ : ∀ a : EuclideanSpace ℝ (Fin d) → ℂ, gridNorm Fh (h n) (trigPoly (Tg n) a) ≤ 1 →
      Fh (h n) (node n j) * ‖trigPoly (Tg n) a (node n j)‖ ^ 2 ≤ κ) :
    specW (Φ n) j ≤ κ * lam n j := by
  have hκ0 : 0 ≤ κ := by
    have := hκ 0 (by simp [trigPoly, gridNorm])
    simpa [trigPoly] using this
  set s := specW (Φ n) j
  have hs0 : 0 ≤ s := specW_nonneg _ j
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hκ0 (hlam n j)
  set v : Fin (m n) → ℝ := fun i => Φ n j i / √s
  have hsq : √s ^ 2 = s := sq_sqrt hs0
  have hsq0 : 0 < √s := sqrt_pos.2 hpos
  have hv : ∑ i, v i ^ 2 = 1 := by
    simp only [v, div_pow, hsq, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hΦv : (Φ n *ᵥ v) j = √s := by
    simp only [mulVec, dotProduct, v, mul_div_assoc', ← Finset.sum_div]
    rw [div_eq_iff hsq0.ne', ← sq, hsq]
    simp [s, specW, sq]
  obtain ⟨a, ha, hle⟩ := hs n j v hv.le
  rw [hΦv, hsq] at hle
  exact (hle.trans (mul_le_mul_of_nonneg_left (hκ a ha) (hlam n j))).trans_eq (mul_comm _ _)

end Fields

/-- **`P3PcLocalSymb` is monotone in the constant `C₁`** (`Δ ≥ 0`). -/
lemma P3PcLocalSymb.mono_Cs {N : ℕ → ℕ} {r : ℕ} {F : FinRep q (P3Vec r) N} {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ}
    {γ : Fin q → ℝ} {node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)} {Cs Cs' : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
    (H : P3PcLocalSymb F Δ h γ node Cs 𝒰) (hΔ : ∀ n a, 0 ≤ Δ n a) (hle : Cs ≤ Cs') :
    P3PcLocalSymb F Δ h γ node Cs' 𝒰 := by
  obtain ⟨hball, hrange, hV2, hcont⟩ := H
  refine ⟨hball, hrange, hV2.mono fun n hn u hu j => ?_, hcont⟩
  obtain ⟨h1, h2, h3, h4⟩ := hn u hu j
  have hm : ∀ a, 0 ≤ Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)) := fun a =>
    mul_nonneg (hΔ n a) (mEnv_nonneg _ _ _)
  exact ⟨h1, h2, fun a => (h3 a).trans (mul_le_mul_of_nonneg_right hle (hm a)),
    fun a b => (h4 a b).trans (mul_le_mul_of_nonneg_right hle (mul_nonneg (hm a) (hm b)))⟩

namespace FinRep

variable {r : ℕ} {m : ℕ → ℕ}
variable {K : ℕ → ℕ} {Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ} {Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1} {η₀ : P3Vec r}
  {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
  {fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}
  {hf0 : ∀ n, fu n 0 η₀ = f0 n} {hpos : ∀ n j, foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) ≠ 0}
  {γ : Fin q → ℝ} {Cs : ℝ} {S : ∀ n, Fin (K n) → Set (Fin d → ℝ)} {rL : ℝ}

/-- **`P3GridRep` for the folded representation**, all fields proved: weights the cell volumes, `ρ_j = |ω_j|`, the
Christoffel bound from the sampling reading `P3FoldSample`, `1 ≤ Cs`. -/
theorem gridRep_ofFold_cells {Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} (hCs : 1 ≤ Cs) (hγ : ∀ a, 0 ≤ γ a)
    (hS : P3FoldCells h node S rL) (hsamp : P3FoldSample Φ Fh h Tg node (cellLam S)) :
    P3GridRep (ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ Cs (fun n j => ‖WithLp.ofLp (node n j)‖))
      h γ Fh Tg node (cellLam S) Cs Δ :=
  gridRep_ofFold hCs (fun n j κ hκ => muLe_of_sample cellLam_nonneg hsamp n j κ hκ) cellLam_nonneg
    (lamBall_cells hS) (lamInt_cells hS hγ)

end FinRep

/-! ### Wiring: `LocalM`, `P3PaperHyp0`, `lem:pc-local` for the folded representation -/

section Wiring

variable {r : ℕ} {K : ℕ → ℕ} {η₀ : P3Vec r} {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
  {fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}
  {hf0 : ∀ n, fu n 0 η₀ = f0 n} {hpos : ∀ n j, foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) ≠ 0}
  {γ : Fin q → ℝ} {Cs : ℝ} {S : ∀ n, Fin (K n) → Set (Fin d → ℝ)} {rL : ℝ}

/-- **`LocalM` for the folded representation** (`F_h = f_h`, grid design), built with `C₁ = max Cs 1`: no `P3GridRep`
field left; remaining the cells, the sampling reading, the envelope systems and (V2) `P3PcLocalSymb` at `Cs`. -/
theorem localM_ofFold_cells {m : ℕ → ℕ} {Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ}
    {Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1} {𝒰 : ℕ → Set (Fin q → ℝ)} {f : (Fin d → ℝ) → ℝ}
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖)⁻¹ * f η)
    {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {Dd : Set (EuclideanSpace ℝ (Fin d))} {Aex : ℝ}
    (hD : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal) (hT : P3GridDesign h Tg Dd)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hγ : ∀ a, 0 ≤ γ a)
    (hS : P3FoldCells h node S rL) (hsamp : P3FoldSample Φ (fun h => foldE h f) h Tg node (cellLam S))
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hsymb : P3PcLocalSymb (FinRep.ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)) Δ h γ node Cs 𝒰) :
    (FinRep.ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)).LocalM :=
  localM_of_rep_foldE hc hlo hhi hs hA hmeas hf hf' (FinRep.gridRep_ofFold_cells (le_max_right _ _) hγ hS hsamp)
    hD hD0 hT hh hh1 hES hΔ0 (hsymb.mono_Cs hΔ0 (le_max_left _ _))

/-- **`P3PaperHyp0` for the folded representation** (`F_h = f_h`, grid design, `C₁ = max Cs 1`): `P3GridRep`,
`P3ChristDesign`, `P3PcFactsHyp` all discharged; remaining `P3FinHyps`, the cells and the sampling reading, the
envelope systems and `P3PcLocalSymb`. -/
theorem p3PaperHyp0_ofFold_cells {D : P3CovData q r} {Φ : ∀ n, Matrix (Fin (K n)) (Fin (D.N n)) ℝ}
    {Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {w : ℝ → ℝ}
    {lam : ∀ n, Fin (K n) → ℝ} {𝒰₀ : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)} (Aₜ : P3Atoms q r D.N)
    (hF : D.P3FinHyps (FinRep.ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)) V w lam 𝒰₀ H₀)
    {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖) ^ (-s))
    (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖)⁻¹ * f η)
    {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {Dd : Set (EuclideanSpace ℝ (Fin d))} {Aex : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hD : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal) (hT : P3GridDesign h Tg Dd)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hγ : ∀ a, 0 ≤ γ a)
    (hS : P3FoldCells h node S rL) (hsamp : P3FoldSample Φ (fun h => foldE h f) h Tg node (cellLam S))
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hsymb : P3PcLocalSymb (FinRep.ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)) Δ h γ node Cs 𝒰) :
    P3PaperHyp0 (D.toModel Aₜ) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a)
      (FinRep.ofFold K Φ Φ_iso η₀ Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
        (fun n j => ‖WithLp.ofLp (node n j)‖)) V :=
  p3PaperHyp0_of_grid_foldE Aₜ hF hc hlo hhi hs hA hmeas hf hf'
    (FinRep.gridRep_ofFold_cells (le_max_right _ _) hγ hS hsamp) hD hD0 hT hh hh1 hES hΔ0
    (hsymb.mono_Cs hΔ0 (le_max_left _ _))

/-- **`lem:pc-local` for the concrete atoms and the folded representation** (`hypPcLocal_of_link_grid` with
`P3GridLocalLink` from `gridLocalLink_finAtoms` and `P3GridRep` from `gridRep_ofFold_cells`; measurable
`Λ_h^*`-periodic `F_h`, grid design, `C₁ = max Cs 1`, the (F5) weight of the atoms the cell volumes). -/
theorem hypPcLocal_ofFold_cells {D : P3CovData q r} {Φ : ∀ n, Matrix (Fin (K n)) (Fin (D.N n)) ℝ}
    {Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {w : ℝ → ℝ}
    {𝒰₀ : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)} {k : ℕ → ℕ} {Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ}
    {hAc : ∀ n, Function.Injective (Ac n).mulVec}
    (G : P3Grid (D.toModel (D.finAtoms (FinRep.ofFold K Φ Φ_iso η₀ D.Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)) w (cellLam S) d 𝒰₀ H₀ Ac hAc)))
    {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {sB AB cD : ℝ} (L : P3GridEnvLink G h f g g' γ sB AB) (LI : P3GridInfoLink G h f g g' γ sB AB cD)
    (hη : η₀ = D.η0) (hnoise : D.noise = none)
    (hwh : (FinRep.ofFold K Φ Φ_iso η₀ D.Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)).WhitensCov D.toCovData.Sig V)
    {Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {CF Mx Cg : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hγ : ∀ a, 0 ≤ γ a) (hS : P3FoldCells h node S rL) (hsamp : P3FoldSample Φ Fh h Tg node (cellLam S))
    (hD : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal) (hm : ∀ n, Measurable (Fh (h n)))
    (hper : ∀ n q ω, Fh (h n) (ω + dualPt (h n) q) = Fh (h n) ω) (hT : P3GridDesign h Tg Dd)
    (hfacts : G.AssAB D.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB D.η0 → P3PcLocalSymb (FinRep.ofFold K Φ Φ_iso η₀ D.Δ h node fu du d2u f0 hf0 hpos γ (max Cs 1)
      (fun n j => ‖WithLp.ofLp (node n j)‖)) D.Δ h γ node Cs 𝒰)
    (hnorm : G.normJ) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : G.HypPcLocal nobs Γ := by
  have hΔ0 : ∀ n a, 0 ≤ D.Δ n a := fun n a => by
    have e : D.Δ n a = _ := (hnorm n a).2
    rw [e]; exact rpow_nonneg (hnorm n a).1.le _
  have RL := FinRep.gridRep_ofFold_cells (Φ_iso := Φ_iso) (Δ := D.Δ) (fu := fu) (du := du) (d2u := d2u)
    (hf0 := hf0) (hpos := hpos) (le_max_right Cs 1) hγ hS hsamp
  have LL := P3CovData.gridLocalLink_finAtoms (w := w) (𝒰₀ := 𝒰₀) (H₀ := H₀) (Ac := Ac) (hAc := hAc) hη hnoise hwh RL G
  exact hypPcLocal_of_link_grid L LI LL hD hD0 hm hper hT hfacts
    (fun hA => (hsymb hA).mono_Cs hΔ0 (le_max_left _ _)) hnorm nobs Γ

end Wiring

end MLEJets.Bridge
