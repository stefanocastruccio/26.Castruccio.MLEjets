import MLEJets.GridTaper.GridSum
import MLEJets.TestVectors
import MLEJets.GridTaper.TraceLower
import GaussianLean.Lattice.CellSumsLower
import MLEJets.GridEnvelopes
import GaussianLean.Elementary.ScalarOrders
import GaussianLean.Elementary.PiLpTransfer
import GaussianLean.Lattice.BoxCells

/-!
# `lem:pc-lower` (lower bound on grids), assembly of `lem:tv-gridsum`(a),(b),(c)

* `pc_lower_grid`: the three parts of `lem:tv-gridsum` combined on the grid. With the tapered test vectors
  `u_k ∈ range Π` (Gram row sums `≤ g₀ + η'`, `lem:taper`(3)), `σ_k = ⟨Su_k,u_k⟩ = sQ/N_k`, lattice cells `Q_k ⊂ C_h`
  of measure `ν` around `k ∈ C_h^δ`, a set `A'` covered by the cells and a remainder `N`:
  `tr(ΠSΠS) ≥ ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹ {(1-η)(∫_{A'} s² - E_b) - η⁻¹ E_a}` with `E_a` the bound of
  `tv_gridsum_a_grid` ((a)) and `E_b` that of `cell_sum_ge` ((b)); (c) is `tv_gridsum_c`.
* `pc_lower_arith`: the envelope-system bookkeeping of the proof of `lem:pc-lower` (the integral bounds from
  (e2)–(e4) and the geometric bounds on `N` and `C_h \ C_h^δ` inserted in `pc_lower_grid`'s right side), in the
  paper's shape
  `c{(1-η)∫_{C_h}s² - C(δ + C_δη⁻¹τ'² + ε_h)|v|² - C E_ρ - C_M η⁻¹ h^{2M-d}‖s‖²_∞}`.
* `pc_lower`: the two combined (`lem:pc-lower`, relative to the lattice cells, which are hypotheses).

Round 28a: the test vectors enter only through the trace lower-bound principle
`TraceLowerBound c ν η T σ` (`MLEJets/GridTaper/TraceLower.lean`: `c{(1-η)ν∑t² - η⁻¹ν∑(σ-t)²} ≤ T` for all `t`),
taken in place of `(Π, S, u_k)`; it holds for real (`traceLowerBound_real`), complex (`traceLowerBound_complex`)
and whitened (`traceLowerBound_whiten`, Construction 1: `pc_lower_construction1`) test vectors with
`c = ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Set GaussianLean.Taper Matrix
open scoped Real
set_option autoImplicit false

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:pc-lower`, grid assembly** of `lem:tv-gridsum`(a) (`tv_gridsum_a_grid`), (b) (`cell_sum_ge`, `osc_sq_le`)
and (c) (`tv_gridsum_c`). Fix the taper `χ`, `δ ∈ (0,1]`, growth exponent `A ≥ 0` and `C_* ≥ 1`. There is `C` such
that for every `M ≥ 0` there are `C_M`, `h₀ > 0` with the following for `h ≤ h₀`. Let `σ_k = sQ(F_h,s)(k)/N_k` at
the points `pt k ∈ C_h^δ` satisfy the trace lower-bound principle `TraceLowerBound c ν η T σ` (e.g. `T = tr(ΠSΠS)`,
`σ_k = ⟨Su_k,u_k⟩`, `c = ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹` for `u_k ∈ range Π` with Gram row sums `≤ g₀ + η'`, `tv_gridsum_c`); let `Q_k ⊂ C_h` be disjoint cells of measure `ν > 0`
within distance `r_L` of `pt k`, covering `A'` up to `N`. With `s, m̄, ō` as in `lem:tv-gridsum` (`|s| ≤ m̄`,
growth of `m̄`, `osc_R(s)(k) ≤ C_R ō(k)`, `osc_{r_L}(s)(k) ≤ C_r ō(k)`, `m̄(ω) ≤ C' m̄(k)` and `m̄, ō` comparable
on cells), for `η ∈ (0,1]`:
`c{(1-η)(∫_{A'}s² - (1+C')C_rC_*²(∫_{C_h}ō²)^{1/2}(∫_{C_h}m̄²)^{1/2} - ∫_N m̄²) - η⁻¹E_a} ≤ T`,
`E_a = 3(C_R²C_*²∫_{C_h}ō² + (Cτ'_{R,A})²C_*²∫_{C_h}m̄² + ν#K C_M²‖s‖²_∞h^{2M})`. -/
theorem pc_lower_grid {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A Cs : ℝ} (hA : 0 ≤ A) (hCs : 1 ≤ Cs) :
    ∃ C, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∃ CM, 0 ≤ CM ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 →
      ∀ {K : Type} [Fintype K] (σ : K → ℝ) (c T : ℝ), 0 ≤ c →
        ∀ (Q : K → Set E) (pt : K → E) (ν rL : ℝ) (A' N : Set E),
        (∀ k, MeasurableSet (Q k)) → Set.PairwiseDisjoint (↑(Finset.univ : Finset K)) Q →
        (∀ k, Q k ⊆ Ch h) → 0 < ν → (∀ k, volume.real (Q k) = ν) → (∀ k, volume (Q k) < ⊤) →
        (∀ k, pt k ∈ Chd h δ) → (∀ k, ∀ ω ∈ Q k, ‖ω - pt k‖ ≤ rL) →
        MeasurableSet N → A' ⊆ (⋃ k, Q k) ∪ N →
        ∀ (s mb ob : E → ℝ) (Sinf R CR Cr C' η : ℝ), Measurable s → (∀ ω, |s ω| ≤ mb ω) →
          (∀ ω ξ, mb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * mb ω) → (∀ ω, |s ω| ≤ Sinf) → 0 ≤ R → 0 ≤ CR →
          0 ≤ Cr → 0 ≤ C' →
          (∀ ω, 0 ≤ ob ω) → IntegrableOn (fun ω => ob ω ^ 2) (Ch h) → IntegrableOn (fun ω => mb ω ^ 2) (Ch h) →
          IntegrableOn (fun ω => mb ω ^ 2) N →
          (∀ k, ∀ ξ : E, ‖ξ‖ ≤ R → |s (pt k + ξ) - s (pt k)| ≤ CR * ob (pt k)) →
          (∀ k, ∀ ξ : E, ‖ξ‖ ≤ rL → |s (pt k + ξ) - s (pt k)| ≤ Cr * ob (pt k)) →
          (∀ k, ∀ ω ∈ Q k, mb ω ≤ C' * mb (pt k)) →
          (∀ k, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) → (∀ k, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) →
          (∀ k, σ k = sQ (F h) s h χ (pt k) / Nk (F h) h χ (pt k)) →
          0 < η → η ≤ 1 → GaussianLean.R1.TraceLowerBound c ν η T σ →
          c *
              ((1 - η) * ((∫ ω in A', s ω ^ 2) -
                  (1 + C') * Cr * Cs ^ 2 * Real.sqrt (∫ ω in Ch h, ob ω ^ 2) *
                    Real.sqrt (∫ ω in Ch h, mb ω ^ 2) - ∫ ω in N, mb ω ^ 2) -
                η⁻¹ * (3 * (CR ^ 2 * Cs ^ 2 * (∫ ω in Ch h, ob ω ^ 2) +
                  (C * tauT χ (A + 2 * β) R) ^ 2 * Cs ^ 2 * (∫ ω in Ch h, mb ω ^ 2) +
                  ν * Fintype.card K * (CM * Sinf * h ^ M) ^ 2))) ≤ T := by
  obtain ⟨C, hC, ha⟩ := tv_gridsum_a_grid hF hχ hne hδ hδ1 hA hCs
  refine ⟨C, hC, fun M hM => ?_⟩
  obtain ⟨CM, hCM, h0, hh0, ha'⟩ := ha M hM
  refine ⟨CM, hCM, h0, hh0, fun h hh hh0' K _ σ c T hc0 Q pt ν rL A' N
    hm hdisj hsub hν0 hν hfin hpt hrL hN hcov s mb ob Sinf R CR Cr C' η hs hsm hmb hsinf hR hCR hCr hC'
    hob0 hobi hmbi hmbN hoscR hoscr hmbC' hobc hmbc hσ hη hη1 hT => ?_⟩
  -- (a)
  have hA' := ha' h hh hh0' (Finset.univ : Finset K) Q pt ν (fun k _ => hm k) hdisj (fun k _ => hsub k) hν0.le
    (fun k _ => hν k) (fun k _ => hfin k) (fun k _ => hpt k) s mb ob Sinf R CR hs hsm hmb hsinf hR hCR hob0
    hobi hmbi (fun k _ => hoscR k) (fun k _ => hobc k) (fun k _ => hmbc k)
  simp only [← hσ, Finset.card_univ] at hA'
  -- (b)
  have hB := cell_sum_ge volume (Finset.univ : Finset K) Q (fun k _ => hm k) hdisj (B := Ch h) (A := A')
    (N := N) (measurableSet_Ch h) hN (fun k _ => hsub k) (by simpa using hcov) hν0.le (fun k _ => hν k)
    (fun k _ => hfin k) pt s ob mb hs hob0 hsm hobi hmbi hmbN (Cr := (1 + C') * Cr) (Cs := Cs)
    (by positivity) (by linarith)
    (fun k _ ω hω => by
      have h1 := hoscr k (ω - pt k) (hrL k ω hω)
      rw [add_sub_cancel] at h1
      have := osc_sq_le h1 (hsm ω) (hsm (pt k)) (hmbC' k ω hω)
      calc _ ≤ (1 + C') * (Cr * ob (pt k)) * mb (pt k) := this
        _ = _ := by ring)
    (fun k _ => hobc k) (fun k _ => hmbc k)
  -- (c)

  have hc := hT (fun k => s (pt k))
  refine le_trans ?_ hc
  apply mul_le_mul_of_nonneg_left _ hc0
  have h1 : (1 - η) * ((∫ ω in A', s ω ^ 2) - (1 + C') * Cr * Cs ^ 2 * Real.sqrt (∫ ω in Ch h, ob ω ^ 2) *
      Real.sqrt (∫ ω in Ch h, mb ω ^ 2) - ∫ ω in N, mb ω ^ 2) ≤ (1 - η) * (ν * ∑ k, s (pt k) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hA' (inv_nonneg.2 hη.le)
  linarith

end GaussianLean.TaperGrid

/-! ## The envelope system on `E` -/

namespace MLEJets.PcLower
open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Taper Matrix
open scoped Real
set_option autoImplicit false

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

-- `setIntegral_ofLp`, `sq_sum_abs_mul_le`, `norm_ofLp_le`: in the library (`GaussianLean.Elementary.ScalarOrders`,
-- `GaussianLean.Elementary.PiLpTransfer`, round 17b).

lemma Chd_eq_preimage {h δ : ℝ} (hh : 0 < h) :
    (Chd h δ : Set E) = WithLp.ofLp ⁻¹' gridCube (d := d) h δ := by
  ext ω
  simp only [Chd, gridCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, abs_le]
  constructor
  · intro H; exact ⟨fun i => by have := (H i).1; simpa using this, fun i => (H i).2⟩
  · intro H i; exact ⟨by have := H.1 i; simpa using this, H.2 i⟩

lemma Ch_eq_preimage {h : ℝ} (hh : 0 < h) :
    (Ch h : Set E) = WithLp.ofLp ⁻¹' gridCube (d := d) h 0 := by
  rw [← Chd_eq_preimage hh]; ext ω; simp [Ch, Chd]

/-- `vol(C_h \ C_h^δ) ≤ (2π/h)^d dδ` (`0 ≤ δ ≤ 1`): the library `GaussianLean.volume_sbox_diff_le` with
`T = π/h`, `b = δπ/h`. -/
lemma volume_Ch_diff_le {h δ : ℝ} (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume.real ((Ch h : Set E) \ Chd h δ) ≤ (2 * π / h) ^ d * (d * δ) := by
  have hp := Real.pi_pos
  have e1 : (Chd h δ : Set E) = sbox d (π / h - δ * π / h) := by
    rw [show π / h - δ * π / h = (1 - δ) * π / h by ring]; rfl
  have key := volume_sbox_diff_le (d := d) (T := π / h) (b := δ * π / h) (by positivity)
    (div_le_div_of_nonneg_right (by nlinarith) hh.le)
  rw [show (Ch h : Set E) = sbox d (π / h) from rfl, e1]
  refine key.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp

/-- `m̄_v(ω) = ∑_a |v_a| Δ_{aa} M^h_a(ω)` on `E` (`M^h_a` on `ℝ^d` with the sup norm, read through `ofLp`). -/
def envBar {q : ℕ} (Me : Fin q → (Fin d → ℝ) → ℝ) (Δ : Fin q → ℝ) (v : Fin q → ℝ) (ω : E) : ℝ :=
  ∑ a, |v a| * (Δ a * Me a (WithLp.ofLp ω))

lemma envBar_nonneg {q : ℕ} {Me : Fin q → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℝ} (hM : ∀ a x, 0 ≤ Me a x)
    (hΔ : ∀ a, 0 ≤ Δ a) (v : Fin q → ℝ) (ω : E) : 0 ≤ envBar Me Δ v ω :=
  Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hΔ a) (hM a _))

lemma continuous_envBar {q : ℕ} {Me : Fin q → (Fin d → ℝ) → ℝ} (hM : ∀ a, Continuous (Me a)) (Δ : Fin q → ℝ)
    (v : Fin q → ℝ) : Continuous (envBar (d := d) Me Δ v) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    (continuous_const.mul ((hM a).comp (PiLp.continuous_ofLp 2 _)))

/-- (e2)/(e3) for `m̄_v`: `∫_{C_h} m̄_v² w ≤ q|v|² ∑_a Δ_{aa}² ∫_{C_h} (M^h_a)² w` (`w ≥ 0`). -/
lemma int_envBar_sq_le {q : ℕ} {Me : Fin q → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℝ} {w : (Fin d → ℝ) → ℝ}
    {S : Set (Fin d → ℝ)} (hw : ∀ x, 0 ≤ w x) (hint : ∀ a, IntegrableOn (fun x => Me a x ^ 2 * w x) S)
    (v : Fin q → ℝ) :
    ∫ ω in (WithLp.ofLp ⁻¹' S : Set E), envBar Me Δ v ω ^ 2 * w (WithLp.ofLp ω) ≤
      q * (∑ a, v a ^ 2) * ∑ a, Δ a ^ 2 * ∫ x in S, Me a x ^ 2 * w x := by
  set V := ∑ a, v a ^ 2
  have hpt : ∀ ω : E, envBar Me Δ v ω ^ 2 * w (WithLp.ofLp ω) ≤
      q * V * ∑ a, Δ a ^ 2 * (Me a (WithLp.ofLp ω) ^ 2 * w (WithLp.ofLp ω)) := by
    intro ω
    have h1 := sq_sum_abs_mul_le v (fun a => Δ a * Me a (WithLp.ofLp ω))
    have h2 : ∑ a, v a ^ 2 * (Δ a * Me a (WithLp.ofLp ω)) ^ 2 ≤ V * ∑ a, (Δ a * Me a (WithLp.ofLp ω)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun b => v b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)) (sq_nonneg _)
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 hq
    have e : ∑ a, Δ a ^ 2 * (Me a (WithLp.ofLp ω) ^ 2 * w (WithLp.ofLp ω)) =
        (∑ a, (Δ a * Me a (WithLp.ofLp ω)) ^ 2) * w (WithLp.ofLp ω) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    calc envBar Me Δ v ω ^ 2 * w (WithLp.ofLp ω) ≤ (q * (V * ∑ a, (Δ a * Me a (WithLp.ofLp ω)) ^ 2)) *
          w (WithLp.ofLp ω) := mul_le_mul_of_nonneg_right (h1.trans h3) (hw _)
      _ = _ := by ring
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hiE : ∀ a, IntegrableOn (fun ω : E => Me a (WithLp.ofLp ω) ^ 2 * w (WithLp.ofLp ω))
      (WithLp.ofLp ⁻¹' S) :=
    fun a => (hmp.integrableOn_comp_preimage hemb (f := fun x => Me a x ^ 2 * w x)).2 (hint a)
  have hR : IntegrableOn (fun ω : E => q * V * ∑ a, Δ a ^ 2 * (Me a (WithLp.ofLp ω) ^ 2 * w (WithLp.ofLp ω)))
      (WithLp.ofLp ⁻¹' S) :=
    (integrable_finsetSum _ fun a _ => (hiE a).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
    mul_nonneg (sq_nonneg _) (hw _)) hR (Filter.Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => (hiE a).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]
  congr 1
  exact setIntegral_ofLp S (fun x => Me a x ^ 2 * w x)

/-- (e1) for `m̄_v` on `E`: `m̄_v(ω+ξ) ≤ C_*(1+|ξ|)^A m̄_v(ω)` when each `M_a` grows with constant `≤ C_*`. -/
lemma envBar_growth {q : ℕ} {Me : Fin q → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℝ} {A Cs : ℝ} (hA : 0 ≤ A)
    (hΔ : ∀ a, 0 ≤ Δ a) (hg : ∀ a x y, Me a (x + y) ≤ Cs * (1 + ‖y‖) ^ A * Me a x) (hM : ∀ a x, 0 ≤ Me a x)
    (hCs : 0 ≤ Cs) (v : Fin q → ℝ) (ω ξ : E) :
    envBar Me Δ v (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * envBar Me Δ v ω := by
  unfold envBar
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := hg a (WithLp.ofLp ω) (WithLp.ofLp ξ)
  have h2 : (1 + ‖(WithLp.ofLp ξ : Fin d → ℝ)‖) ^ A ≤ (1 + ‖ξ‖) ^ A :=
    Real.rpow_le_rpow (by positivity) (by linarith [norm_ofLp_le ξ]) hA
  have h3 : Me a (WithLp.ofLp (ω + ξ)) ≤ Cs * (1 + ‖ξ‖) ^ A * Me a (WithLp.ofLp ω) := by
    rw [WithLp.ofLp_add]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCs) (hM a _))
  calc |v a| * (Δ a * Me a (WithLp.ofLp (ω + ξ))) ≤
        |v a| * (Δ a * (Cs * (1 + ‖ξ‖) ^ A * Me a (WithLp.ofLp ω))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hΔ a)) (abs_nonneg _)
    _ = _ := by ring

/-- **`lem:pc-lower`** (Lower bound on grids). Let `F` satisfy (i)–(iv) (`GridHyp`), `(M^h_a, Δ_{aa})_{a≤q}` an
envelope system (`GridEnvSys`, continuous nonnegative envelopes), `m̄_v = ∑_a|v_a|Δ_{aa}M^h_a` (`envBar`),
`δ ∈ (0,½]`. There is `C` (the `δ`-coefficient) such that for every `r_L` there is `C_δ`, for every `M`
a `C_M`, and for every `R, C_R, C_r ≥ 0`, `η ∈ (0,1]` a sequence `ε_h → 0`, with the following for small `h`. Let
`σ_k = sQ/N_k` satisfy the trace lower-bound principle `TraceLowerBound c ν η T σ` (round 28a; realized by
Construction 1 in `pc_lower_construction1`), `Q_k` the lattice cells (measure `ν`, diameter `≤ r_L` around `k ∈ C_h^δ`), covering
`C_h^δ \ B(0,ρ)` up to `N ⊂ C_h` with `∫_N m̄_v² ≤ E_ρ + C_N|v|²h` (the cells near `∂B(0,ρ)` and `∂C_h^δ`). Let
`s` be measurable, `|s| ≤ C₂m̄_v`, `|s| ≤ ‖s‖_∞`, `osc_R(s)(k) ≤ C_Rō(k)`, `osc_{r_L}(s)(k) ≤ C_rō(k)` with
`ō = m̄_vm_1` (consequences of `|∇s| ≤ C₂m̄_vm_1`: `MLEJets.PcLower.osc_le_of_grad`), and
(round 27b: the comparability `ō(k) ≤ C_*(1+r_L)^{A+1}ō(ω)` on `Q_k` is now derived, from (e1) and `mEnv_shift`),
`∫_{C_h∩B(0,ρ)}s² ≤ E_ρ`. Then
`c{(1-η)∫_{C_h}s² - (Cδ + C_δη⁻¹τ'²_{R,A} + C₂²C_Nh + ε_h)|v|² - (1+C₂²)E_ρ - 3η⁻¹ν#K C_M²‖s‖²_∞h^{2M}}
≤ T` (for the test vectors `c = ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹ = c_χ{1+o(1)}` by `gridsum_constant`, `taper_three`). -/
theorem pc_lower {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    {q : ℕ} {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0))
    {Me : Fin q → ℕ → (Fin d → ℝ) → ℝ} {Δ : Fin q → ℕ → ℝ}
    (henv : ∀ a, GridEnvSys hs (Me a) (Δ a) A) (hM0 : ∀ a n x, 0 ≤ Me a n x)
    (hMc : ∀ a n, Continuous (Me a n)) (hΔ0 : ∀ a n, 0 ≤ Δ a n) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∃ Cδ, 0 ≤ Cδ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ rL : ℝ, 0 ≤ rL → ∃ Cτ, 0 ≤ Cτ ∧ ∀ Mx : ℝ, 0 ≤ Mx → ∃ CM, 0 ≤ CM ∧
      ∀ (R CR Cr η : ℝ), 0 ≤ R → 0 ≤ CR → 0 ≤ Cr → 0 < η → η ≤ 1 →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ {K : Type} [Fintype K] (σ : K → ℝ) (c T : ℝ), 0 ≤ c →
        ∀ (Q : K → Set E) (pt : K → E) (ν ρ : ℝ) (N : Set E),
        (∀ k, MeasurableSet (Q k)) → Set.PairwiseDisjoint (↑(Finset.univ : Finset K)) Q →
        (∀ k, Q k ⊆ Ch (hs n)) → 0 < ν → (∀ k, volume.real (Q k) = ν) → (∀ k, volume (Q k) < ⊤) →
        (∀ k, pt k ∈ Chd (hs n) δ) → (∀ k, ∀ ω ∈ Q k, ‖ω - pt k‖ ≤ rL) →
        MeasurableSet N → N ⊆ Ch (hs n) → (Chd (hs n) δ \ Metric.ball (0 : E) ρ) ⊆ (⋃ k, Q k) ∪ N →
        ∀ (v : Fin q → ℝ) (s : E → ℝ) (Sinf Eρ CN : ℝ), Measurable s →
          (∀ ω, |s ω| ≤ C2 * envBar (fun a => Me a n) (fun a => Δ a n) v ω) → (∀ ω, |s ω| ≤ Sinf) →
          (∀ k, ∀ ξ : E, ‖ξ‖ ≤ R → |s (pt k + ξ) - s (pt k)| ≤
            CR * (envBar (fun a => Me a n) (fun a => Δ a n) v (pt k) * mEnv (hs n) 1 (WithLp.ofLp (pt k)))) →
          (∀ k, ∀ ξ : E, ‖ξ‖ ≤ rL → |s (pt k + ξ) - s (pt k)| ≤
            Cr * (envBar (fun a => Me a n) (fun a => Δ a n) v (pt k) * mEnv (hs n) 1 (WithLp.ofLp (pt k)))) →
          (∀ k, σ k = sQ (F (hs n)) s (hs n) χ (pt k) / Nk (F (hs n)) (hs n) χ (pt k)) →
          0 ≤ CN → ∫ ω in N, envBar (fun a => Me a n) (fun a => Δ a n) v ω ^ 2 ≤ Eρ + CN * (∑ a, v a ^ 2) * hs n →
          0 ≤ Eρ → ∫ ω in Ch (hs n) ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ Eρ →
          GaussianLean.R1.TraceLowerBound c ν η T σ →
          c *
            ((1 - η) * (∫ ω in Ch (hs n), s ω ^ 2) -
              (Cδ * δ + Cτ * η⁻¹ * tauT χ (A + 2 * β) R ^ 2 + C2 ^ 2 * CN * hs n + ε n) * ∑ a, v a ^ 2 -
              (1 + C2 ^ 2) * Eρ - η⁻¹ * (3 * (ν * Fintype.card K * (CM * Sinf * hs n ^ Mx) ^ 2))) ≤ T := by
  have hp := Real.pi_pos
  -- constants of the envelope system
  choose Ce1 hCe1 using fun a => (henv a).e1
  choose Ce2 hCe2 using fun a => (henv a).e2
  choose Ce4 hCe4 using fun a => (henv a).e4
  set Cs := 1 + ∑ a, |Ce1 a| with hCs_def
  have hCs1 : 1 ≤ Cs := by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (Ce1 a); linarith
  have hCe1le : ∀ a, Ce1 a ≤ Cs := fun a => by
    have := Finset.single_le_sum (f := fun b => |Ce1 b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self (Ce1 a)
    exact h2.trans (by rw [hCs_def]; linarith)
  set Ce2s := ∑ a, |Ce2 a|
  have hCe2s : 0 ≤ Ce2s := Finset.sum_nonneg fun a _ => abs_nonneg _
  set Ce4s := ∑ a, |Ce4 a|
  have hCe4s : 0 ≤ Ce4s := Finset.sum_nonneg fun a _ => abs_nonneg _
  set Cδ := C2 ^ 2 * (q * Ce4s ^ 2 * (2 * π) ^ d * d)
  refine ⟨Cδ, by positivity, fun δ hδ hδ2 rL hrL => ?_⟩
  set Cs' := Cs * (1 + rL) ^ A * (1 + rL)
  have hrA : 1 ≤ (1 + rL) ^ A := Real.one_le_rpow (by linarith) hA
  have hCsA : 1 ≤ Cs * (1 + rL) ^ A := by nlinarith
  have hCsle : Cs * (1 + rL) ^ A ≤ Cs' := le_mul_of_one_le_right (by linarith) (by linarith)
  have hCs' : 1 ≤ Cs' := hCsA.trans hCsle
  obtain ⟨C, hC, hgrid⟩ := pc_lower_grid hF hχ hne hδ (by linarith) hA hCs'
  set Cτ := 3 * C ^ 2 * Cs' ^ 2 * C2 ^ 2 * q * Ce2s
  refine ⟨Cτ, by positivity, fun Mx hMx => ?_⟩
  obtain ⟨CM, hCM, h0, hh0, hgrid'⟩ := hgrid Mx hMx
  refine ⟨CM, hCM, fun R CR Cr η hR hCR hCr hη hη1 => ?_⟩
  -- the sequence `ε'_h = ∑_a Δ_{aa}² ∫_{C_h} (M^h_a)² m_1²` and `ε_h`
  set ε' : ℕ → ℝ := fun n => ∑ a, Δ a n ^ 2 * ∫ x in gridCube (hs n) 0, Me a n x ^ 2 * mEnv (hs n) 1 x ^ 2
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => (henv a).e3a
    simpa using this
  set K1 := (1 + Cs') * Cr * Cs' ^ 2
  refine ⟨fun n => K1 * q * C2 * Real.sqrt (ε' n * Ce2s) + η⁻¹ * 3 * CR ^ 2 * Cs' ^ 2 * q * ε' n, ?_, ?_⟩
  · have h1 : Tendsto (fun n => Real.sqrt (ε' n * Ce2s)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => ε' n * Ce2s) atTop (𝓝 0) := by simpa using hε'.mul_const Ce2s
      have := ((Real.continuous_sqrt.tendsto 0).comp h0)
      rw [Real.sqrt_zero] at this; exact this
    have := (h1.const_mul (K1 * q * C2)).add (hε'.const_mul (η⁻¹ * 3 * CR ^ 2 * Cs' ^ 2 * q))
    simpa [mul_assoc] using this
  filter_upwards [hlim (Iic_mem_nhds hh0)] with n hn
  intro K _ σ c T hc0 Q pt ν ρ N hm hdisj hsub hν0 hν hfin hpt hrL' hN hNsub
    hcov v s Sinf Eρ CN hs_meas hsm hsinf hoscR hoscr hσ hCN hNint hEρ hρint hT
  set h := hs n
  have hh := hpos n
  set eb := envBar (fun a => Me a n) (fun a => Δ a n) v
  set m1 : E → ℝ := fun ω => mEnv h 1 (WithLp.ofLp ω)
  set V := ∑ a, v a ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun a _ => sq_nonneg _
  have heb0 : ∀ ω, 0 ≤ eb ω := envBar_nonneg (fun a => hM0 a n) (fun a => hΔ0 a n) v
  have hebc : Continuous eb := continuous_envBar (fun a => hMc a n) _ v
  have hm1c : Continuous m1 := (continuous_mEnv h 1).comp (PiLp.continuous_ofLp 2 _)
  have hm10 : ∀ ω, 0 ≤ m1 ω := fun ω => mEnv_nonneg _ _ _
  have hgrow : ∀ ω ξ, eb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * eb ω :=
    envBar_growth hA (fun a => hΔ0 a n) (fun a x y => (hCe1 a n x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCe1le a) (by positivity)) (hM0 a n x))) (fun a => hM0 a n) (by linarith) v
  have hgrowL0 : ∀ k, ∀ ω ∈ Q k, eb ω ≤ Cs * (1 + rL) ^ A * eb (pt k) ∧
      eb (pt k) ≤ Cs * (1 + rL) ^ A * eb ω := by
    intro k ω hω
    have hr := hrL' k ω hω
    have hpow : (1 + ‖ω - pt k‖) ^ A ≤ (1 + rL) ^ A := Real.rpow_le_rpow (by positivity) (by linarith) hA
    constructor
    · have := hgrow (pt k) (ω - pt k)
      rw [add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (heb0 _))
    · have := hgrow ω (pt k - ω)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (heb0 _))
  have hgrowL : ∀ k, ∀ ω ∈ Q k, eb ω ≤ Cs' * eb (pt k) ∧ eb (pt k) ≤ Cs' * eb ω := fun k ω hω =>
    ⟨(hgrowL0 k ω hω).1.trans (mul_le_mul_of_nonneg_right hCsle (heb0 _)),
      (hgrowL0 k ω hω).2.trans (mul_le_mul_of_nonneg_right hCsle (heb0 _))⟩
  -- `ō(k) ≤ C_*(1+r_L)^{A+1}ō(ω)` on the cells, from (e1) and `m₁(k) ≤ (1+r_L)m₁(ω)`
  have hobc : ∀ k, ∀ ω ∈ Q k, eb (pt k) * m1 (pt k) ≤ Cs' * (eb ω * m1 ω) := by
    intro k ω hω
    have hr := hrL' k ω hω
    have hm1s : m1 (pt k) ≤ (1 + rL) * m1 ω := by
      have := (mEnv_shift (h := h) zero_le_one (WithLp.ofLp ω) (WithLp.ofLp (pt k - ω))).2
      rw [← WithLp.ofLp_add, add_sub_cancel, Real.rpow_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (hm10 ω))
      have := norm_ofLp_le (pt k - ω)
      rw [norm_sub_rev] at hr
      linarith
    calc eb (pt k) * m1 (pt k) ≤ (Cs * (1 + rL) ^ A * eb ω) * ((1 + rL) * m1 ω) :=
          mul_le_mul (hgrowL0 k ω hω).2 hm1s (hm10 _) (mul_nonneg (by linarith) (heb0 ω))
      _ = Cs' * (eb ω * m1 ω) := by simp only [Cs']; ring
  have hcpt := isCompact_Ch (d := d) h
  have hobi : IntegrableOn (fun ω => (eb ω * m1 ω) ^ 2) (Ch h) :=
    ((hebc.mul hm1c).pow 2).continuousOn.integrableOn_compact hcpt
  have hmbi : IntegrableOn (fun ω => (C2 * eb ω) ^ 2) (Ch h) :=
    ((continuous_const.mul hebc).pow 2).continuousOn.integrableOn_compact hcpt
  have hg := hgrid' h hh hn σ c T hc0 Q pt ν rL
    (Chd h δ \ Metric.ball (0 : E) ρ) N hm hdisj hsub hν0 hν hfin hpt hrL' hN hcov s (fun ω => C2 * eb ω)
    (fun ω => eb ω * m1 ω) Sinf R CR Cr Cs' η hs_meas hsm
    (fun ω ξ => by
      have := hgrow ω ξ
      have h2 : Cs * (1 + ‖ξ‖) ^ A ≤ Cs' * (1 + ‖ξ‖) ^ A :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc C2 * eb (ω + ξ) ≤ C2 * (Cs * (1 + ‖ξ‖) ^ A * eb ω) := mul_le_mul_of_nonneg_left this hC2
        _ ≤ C2 * (Cs' * (1 + ‖ξ‖) ^ A * eb ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (heb0 ω)) hC2
        _ = _ := by ring)
    hsinf hR hCR hCr (by linarith) (fun ω => mul_nonneg (heb0 ω) (hm10 ω)) hobi hmbi (hmbi.mono_set hNsub)
    hoscR hoscr
    (fun k ω hω => by
      calc C2 * eb ω ≤ C2 * (Cs' * eb (pt k)) := mul_le_mul_of_nonneg_left (hgrowL k ω hω).1 hC2
        _ = _ := by ring)
    hobc
    (fun k ω hω => by
      calc C2 * eb (pt k) ≤ C2 * (Cs' * eb ω) := mul_le_mul_of_nonneg_left (hgrowL k ω hω).2 hC2
        _ = _ := by ring)
    hσ hη hη1 hT
  -- the integrals
  set I := ∫ ω in Ch h, s ω ^ 2
  set IA := ∫ ω in Chd h δ \ Metric.ball (0 : E) ρ, s ω ^ 2
  set Io := ∫ ω in Ch h, (eb ω * m1 ω) ^ 2
  set Im := ∫ ω in Ch h, (C2 * eb ω) ^ 2
  set IN := ∫ ω in N, (C2 * eb ω) ^ 2
  have hpre := Ch_eq_preimage (d := d) hh
  -- `∫ ō² ≤ q|v|²ε'_h`
  have hIo : Io ≤ q * V * ε' n := by
    have := int_envBar_sq_le (d := d) (Me := fun a => Me a n) (Δ := fun a => Δ a n)
      (w := fun x => mEnv h 1 x ^ 2) (S := gridCube h 0) (fun x => sq_nonneg _)
      (fun a => integrableOn_gridCube (((hMc a n).pow 2).mul ((continuous_mEnv h 1).pow 2)) h 0) v
    rw [← hpre] at this
    refine le_trans (le_of_eq ?_) this
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [m1]; ring)
  -- `∫ m̄² ≤ C₂²q|v|²C_{e2}`
  have hIm : Im ≤ C2 ^ 2 * (q * V * Ce2s) := by
    have := int_envBar_sq_le (d := d) (Me := fun a => Me a n) (Δ := fun a => Δ a n)
      (w := fun _ => 1) (S := gridCube h 0) (fun x => zero_le_one)
      (fun a => integrableOn_gridCube (((hMc a n).pow 2).mul continuous_const) h 0) v
    rw [← hpre] at this
    simp only [mul_one] at this
    have h2 : ∑ a, Δ a n ^ 2 * ∫ x in gridCube h 0, Me a n x ^ 2 ≤ Ce2s :=
      Finset.sum_le_sum fun a _ => (hCe2 a n).trans (le_abs_self _)
    have h3 : Im = C2 ^ 2 * ∫ ω in Ch h, eb ω ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    rw [h3]
    refine mul_le_mul_of_nonneg_left (this.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hIo0 : 0 ≤ Io := integral_nonneg fun ω => sq_nonneg _
  have hIm0 : 0 ≤ Im := integral_nonneg fun ω => sq_nonneg _
  -- `√Io √Im ≤ q|v|²C₂√(ε'C_{e2})`
  have hsq : Real.sqrt Io * Real.sqrt Im ≤ q * V * C2 * Real.sqrt (ε' n * Ce2s) := by
    rw [← Real.sqrt_mul hIo0]
    have hε0 : 0 ≤ ε' n := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _)
      (setIntegral_nonneg (gridCube_measurable _ _) fun x _ => by positivity)
    have : Io * Im ≤ (q * V * C2) ^ 2 * (ε' n * Ce2s) := by
      calc Io * Im ≤ (q * V * ε' n) * (C2 ^ 2 * (q * V * Ce2s)) := mul_le_mul hIo hIm hIm0 (by positivity)
        _ = _ := by ring
    calc Real.sqrt (Io * Im) ≤ Real.sqrt ((q * V * C2) ^ 2 * (ε' n * Ce2s)) := Real.sqrt_le_sqrt this
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- `∫_N m̄² ≤ C₂²(E_ρ + C_N|v|²h)`
  have hIN : IN ≤ C2 ^ 2 * (Eρ + CN * V * h) := by
    have : IN = C2 ^ 2 * ∫ ω in N, eb ω ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    rw [this]; exact mul_le_mul_of_nonneg_left hNint (sq_nonneg _)
  -- `∫_{C_h^δ \ B(0,ρ)} s² ≥ ∫_{C_h} s² - Cδ|v|² - E_ρ` by (e4)
  have hs2i : IntegrableOn (fun ω => s ω ^ 2) (Ch h) := by
    refine (integrableOn_const (C := Sinf ^ 2) hcpt.measure_lt_top.ne).mono'
      (hs_meas.pow_const 2).aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsinf ω) 2
  have hChd_m : MeasurableSet (Chd h δ : Set E) := by
    rw [Chd_eq_preimage hh]; exact (gridCube_measurable _ _).preimage (WithLp.measurable_ofLp _ _)
  have hball_m : MeasurableSet (Metric.ball (0 : E) ρ) := Metric.isOpen_ball.measurableSet
  have hChdsub : (Chd h δ : Set E) ⊆ Ch h := Chd_subset_Ch hh hδ.le
  have hsplit1 := integral_inter_add_sdiff hChd_m hs2i
  rw [Set.inter_eq_right.2 hChdsub] at hsplit1
  have hsplit2 := integral_inter_add_sdiff hball_m (hs2i.mono_set hChdsub)
  have hball : ∫ ω in Chd h δ ∩ Metric.ball (0 : E) ρ, s ω ^ 2 ≤ Eρ :=
    (setIntegral_mono_set (hs2i.mono_set Set.inter_subset_left)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.inter_subset_inter_left _ hChdsub))).trans hρint
  have hout : ∫ ω in Ch h \ Chd h δ, s ω ^ 2 ≤ Cδ * δ * V := by
    have hm : MeasurableSet ((Ch h : Set E) \ Chd h δ) := (measurableSet_Ch h).diff hChd_m
    have hbd : ∀ ω ∈ (Ch h : Set E) \ Chd h δ, s ω ^ 2 ≤ C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d) := by
      intro ω hω
      have hω' : WithLp.ofLp ω ∈ gridCube (d := d) h 0 \ gridCube h δ := by
        rw [Ch_eq_preimage hh, Chd_eq_preimage hh] at hω; exact hω
      have heb : eb ω ≤ (∑ a, |v a|) * (Ce4s * h ^ ((d : ℝ) / 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hCe4 a δ hδ hδ2 n _ hω').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |Ce4 b|) (fun b _ => abs_nonneg _)
          (Finset.mem_univ a))
      have hcs : (∑ a, |v a|) ^ 2 ≤ q * V := by
        have := sq_sum_abs_mul_le v (fun _ => (1 : ℝ)); simpa using this
      have hhd : (h ^ ((d : ℝ) / 2)) ^ 2 = h ^ d := by
        rw [← Real.rpow_natCast (h ^ ((d : ℝ) / 2)), ← Real.rpow_mul hh.le,
          show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℕ) by push_cast; ring, Real.rpow_natCast]
      have hs2 : s ω ^ 2 ≤ (C2 * eb ω) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsm ω) 2
      calc s ω ^ 2 ≤ (C2 * eb ω) ^ 2 := hs2
        _ ≤ (C2 * ((∑ a, |v a|) * (Ce4s * h ^ ((d : ℝ) / 2)))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC2 (heb0 ω)) (mul_le_mul_of_nonneg_left heb hC2) 2
        _ = C2 ^ 2 * ((∑ a, |v a|) ^ 2 * Ce4s ^ 2 * (h ^ ((d : ℝ) / 2)) ^ 2) := by ring
        _ ≤ C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d) := by
          rw [hhd]; gcongr
    have hfin' : volume ((Ch h : Set E) \ Chd h δ) ≠ ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt hcpt.measure_lt_top |>.ne
    calc ∫ ω in Ch h \ Chd h δ, s ω ^ 2 ≤ ∫ ω in Ch h \ Chd h δ, C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d) :=
          setIntegral_mono_on (hs2i.mono_set Set.sdiff_subset) (integrableOn_const hfin') hm hbd
      _ = volume.real ((Ch h : Set E) \ Chd h δ) * (C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * π / h) ^ d * (d * δ) * (C2 ^ 2 * (q * V * Ce4s ^ 2 * h ^ d)) :=
          mul_le_mul_of_nonneg_right (volume_Ch_diff_le hh hδ.le (by linarith)) (by positivity)
      _ = Cδ * δ * V := by
          simp only [Cδ]
          have hhd0 : h ^ d ≠ 0 := by positivity
          rw [div_pow]; field_simp
  have hIA : I - Cδ * δ * V - Eρ ≤ IA := by
    have : I = (∫ ω in Chd h δ ∩ Metric.ball (0 : E) ρ, s ω ^ 2) + IA + ∫ ω in Ch h \ Chd h δ, s ω ^ 2 := by
      linarith
    linarith
  -- assembly
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) hg
  set τ := tauT χ (A + 2 * β) R
  set Y := Cδ * δ * V + Eρ + K1 * (q * V * C2 * Real.sqrt (ε' n * Ce2s)) + C2 ^ 2 * (Eρ + CN * V * h)
  have hY : 0 ≤ Y := by positivity
  have hK1 : 0 ≤ K1 := by positivity
  have hX : IA - (1 + Cs') * Cr * Cs' ^ 2 * Real.sqrt Io * Real.sqrt Im - IN ≥ I - Y := by
    have := mul_le_mul_of_nonneg_left hsq hK1
    have e1 : (1 + Cs') * Cr * Cs' ^ 2 * Real.sqrt Io * Real.sqrt Im = K1 * (Real.sqrt Io * Real.sqrt Im) := by
      simp only [K1]; ring
    rw [e1]; simp only [Y]; linarith
  have h1 : (1 - η) * (IA - (1 + Cs') * Cr * Cs' ^ 2 * Real.sqrt Io * Real.sqrt Im - IN) ≥ (1 - η) * I - Y := by
    have h1a := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 1 - η)
    have h1b : (1 - η) * Y ≤ Y := mul_le_of_le_one_left hY (by linarith)
    rw [mul_sub] at h1a; linarith
  have h2 : 3 * (CR ^ 2 * Cs' ^ 2 * Io + (C * τ) ^ 2 * Cs' ^ 2 * Im +
      ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2) ≤
      3 * (CR ^ 2 * Cs' ^ 2 * (q * V * ε' n) + (C * τ) ^ 2 * Cs' ^ 2 * (C2 ^ 2 * (q * V * Ce2s)) +
      ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hIo (by positivity : 0 ≤ CR ^ 2 * Cs' ^ 2)
    have := mul_le_mul_of_nonneg_left hIm (by positivity : 0 ≤ (C * τ) ^ 2 * Cs' ^ 2)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hη.le)
  have e : (1 - η) * (∫ ω in Ch h, s ω ^ 2) - (Cδ * δ + Cτ * η⁻¹ * τ ^ 2 + C2 ^ 2 * CN * h +
      (K1 * q * C2 * Real.sqrt (ε' n * Ce2s) + η⁻¹ * 3 * CR ^ 2 * Cs' ^ 2 * q * ε' n)) * V -
      (1 + C2 ^ 2) * Eρ - η⁻¹ * (3 * (ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2)) =
      ((1 - η) * I - Y) - η⁻¹ * (3 * (CR ^ 2 * Cs' ^ 2 * (q * V * ε' n) +
        (C * τ) ^ 2 * Cs' ^ 2 * (C2 ^ 2 * (q * V * Ce2s)) + ν * Fintype.card K * (CM * Sinf * h ^ Mx) ^ 2)) := by
    simp only [Y, Cτ]; ring
  rw [e]
  linarith

end MLEJets.PcLower
