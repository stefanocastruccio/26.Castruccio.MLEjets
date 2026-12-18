import MLEJets.Bridge.L2ScoreRep
import MLEJets.DeriveSupInfo

/-!
# The information part of (b) for the `L²(C_h)` representation at `η*`

Mirror of `MLEJets.DeriveSup.infoField_sub_info_unif` and `MLEJets.Bridge.infoField_unif_of_rep` for the paper's
representation `V ⊂ L²(νₙ)` (`L2Rep`) whitening the covariances at its base point `R.η₀ = η*` (`L2Rep.WhitensAt`):

* `L2Rep.infoField_eq_rep`: `Iₙ(u,η*)ₐᵦ = ½tr((I+Eᵤ)⁻¹Bₐ(u)(I+Eᵤ)⁻¹Bᵦ(u))`;
* `L2Rep.infoField_sub_info_unif`: `sup_{‖u‖≤T}|Iₙ(u,η*) - Γₙ(η*)| → 0` entrywise (`info_core` with (H1), (S1) and
  `tendsto_hs2_Bu_sub_D`);
* `L2Rep.infoField_unif`: with (c1), `sup_{‖u‖≤T}|Iₙ(u,η*) - Γₙ(η₀)| → 0` entrywise.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable {R : L2Rep q N m X} {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **The information field in the coordinates of the `L²` representation at `η*`.** -/
theorem infoField_eq_rep (hW : R.WhitensAt C.Sig V) {n : ℕ} {u : Fin q → ℝ}
    (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀)
    {B : Fin q → ℝ} (hB : ∀ a x, R.M n a x ≤ B a) (a b : Fin q) :
    C.infoField n u R.η₀ a b = ((1 + R.E n u)⁻¹ * R.Bu n a u * (1 + R.E n u)⁻¹ * R.Bu n b u).trace / 2 := by
  have hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) R.η₀) (V n * R.Bu n a u * (V n)ᵀ) 0 :=
    fun a => by
      have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) _ u a
        (fun v => sig_eq_of_whitensAt hW n v) (fun i l => hasFDerivAt_E_entry hrm hseg hnb hB i l)
      rwa [dirMat_l2MatDer_Dr hrm (hnb u (Metric.mem_ball_self one_pos)) hB] at h1
  rw [C.infoField_eq n u R.η₀ _ hd, of_apply, sig_eq_of_whitensAt hW n u, DeriveSup.trace_congr_inv (hW n).1]

/-- **(b) at `η*`, information part, uniformly on balls**, `L²` form. -/
theorem infoField_sub_info_unif (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.Reg)
    (T ε : ℝ) (hε : 0 < ε) (i j : Fin q) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → |C.infoField n u R.η₀ i j - C.info n R.η₀ i j| ≤ ε := by
  obtain ⟨CB, hCB⟩ := R.trace_D_sq_le_C hR hL.2.1 (hL.2.2 0)
  refine DeriveSup.unif_of_seq (P := fun u : Fin q → ℝ => ‖u‖ ≤ T)
    (f := fun n u => C.infoField n u R.η₀ i j - C.info n R.η₀ i j) (fun u hu => ?_) ε hε
  have hBB : ∀ a, Tendsto (fun n => ((R.Bu n a (u n) - R.D n a) * (R.Bu n a (u n) - R.D n a)).trace) atTop
      (𝓝 0) := fun a => (R.tendsto_hs2_Bu_sub_D hL hR u hu a).congr fun n => hs2_of_symm (by
        rw [Matrix.transpose_sub, R.Bu_symm, R.D_symm])
  have hcore := DeriveSup.info_core (fun n => R.E n (u n)) (fun n a => R.Bu n a (u n)) R.D
    (fun n => R.E_symm n (u n)) (fun n a => R.Bu_symm n a (u n)) R.D_symm (R.H1 hL hR u ⟨T, hu⟩) hCB hBB i j
  refine hcore.congr' ?_
  filter_upwards [hL.2.2 (T + 1), exists_env_bound hR] with n hEn hBn
  obtain ⟨B, hB⟩ := hBn
  obtain ⟨hseg, hnb⟩ := R.ept_seg hEn (hu n)
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  obtain ⟨hseg0, hnb0⟩ := R.ept_seg hEn (u := 0) (by simpa using hT)
  rw [← DeriveSup.infoField_zero C hd, infoField_eq_rep hW (hR.1 n) hseg hnb hB,
    infoField_eq_rep hW (hR.1 n) hseg0 hnb0 hB, R.E_zero]
  simp [Bu_zero]

/-- **The uniform information approximation at `η*`**, `L²` form: with (c1) (`Γₙ(η*) - Γₙ(η₀) → 0`),
`sup_{‖u‖≤T}|Iₙ(u,η*) - Γₙ(η₀)| → 0` entrywise. -/
theorem infoField_unif (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.Reg)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0)) (T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ i j, |C.infoField n u R.η₀ i j - C.info n C.η₀ i j| ≤ ε := by
  have h1 : ∀ᶠ n in atTop, ∀ i j, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      |C.infoField n u R.η₀ i j - C.info n R.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      infoField_sub_info_unif hd hW hL hR T (ε / 2) (by linarith) i j
  have h2 : ∀ᶠ n in atTop, ∀ i j, |C.info n R.η₀ i j - C.info n C.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have := (hc1 i j).abs
      rw [abs_zero] at this
      exact this.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2] with n hn1 hn2 u hu i j
  have := abs_sub_le (C.infoField n u R.η₀ i j) (C.info n R.η₀ i j) (C.info n C.η₀ i j)
  linarith [hn1 i j u hu, hn2 i j]

end L2Rep

end MLEJets.Bridge
