import GaussianLean.Fourier.ChristoffelRate

/-!
# `prop:secondorder`: second-order upper bound in the boundary coordinate

Paper: `supp/part2.tex`, Section `sec:pb-second`, Proposition `prop:secondorder` ("Second-order upper bound") with its
proof: under Assumptions A–B, `D` with a Lipschitz boundary and `θ_J` of order `d/2`, `I_{h,JJ} ≤ J_{h,JJ} + O(1)` on
grids.

Objects (on `E = ℝ^d`, for `h > 0`): the folded density `F_h = f_{θ,h}`, the grid `T_h = G_h ⊆ D` (finite), the
folded score `s_h = s_J` on `C_h`, the Christoffel function `Π_h(ω) = Π(ω,ω)` of the space `V = F_h^{1/2}·span{e_t}`,
the information `I_h = I_{h,JJ}` and the Whittle value `J_h = J_{h,JJ}`.

* `P2SecondOrderInputs`: the named inputs, each one step of the proof: `lem:trace` (`2I ≤ ∫_{C_h}s²Π`), the
  extremal property of `Π` (eq:christoffel), `Π ≥ 0`, the periodic local masses (case (b) of `gd-lem:christ`, radius
  `R < π/h`), `2J = c_D∫_{C_h}s²`, and `lem:fold`(1),(3) (ratio bound, `GridGrad`, `s_J² ≤ Cm_{d/2}²`).
  The Lipschitz boundary enters through `ScaledKernels D C_D N C` (the kernels `(2π)^{-d}ψ̌_w`,
  `ψ_w = 1_{D_w} * φ_w`, with `‖ψ_w‖₂² ≤ |D| + Cw` and `|ψ̌_w(ξ)| ≤ C_K(1+w|ξ|)^{-K}`).
* `P2_secondorder_pi`: `Π_h ≤ C₀` everywhere and `Π_h(ω) ≤ c_D + C(1+|ω|)^{-1/4}` on `C_h ∩ {|ω| ≥ 8}`, `h ≤ h₀`
  (from `christoffel_grid`(1) and `christoffel_grid_rate`).
* `P2_prop_secondorder`: `I_h ≤ J_h + C` for `0 < h ≤ h₀` (integration by `setIntegral_le_of_rate`).

`prop:secondlimit` (partial): `P2_secondlimit_decomp` (Step 0, `eq:sl-dec`: `2(I_h - J_h) = A_h - B_h`, from
`GaussianLean.Christoffel.integral_kernel_decomp`) and `P2_prop_secondlimit` (`I_h - J_h → L_D = ½(A_D - B_D)` given
the limits `A_h → A_D`, `B_h → B_D` of Steps 1–4 as the named input `P2SecondLimitInputs`). The upper half of Step 2,
`Π_h(ω,ω) ≤ c_D + C(1+|ω|)^{-1/4}` uniformly in `h ≤ h₀`, is `P2_secondorder_pi`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Skeleton

open MeasureTheory Set Module GaussianLean.Christoffel GaussianLean.TaperGrid
open scoped ENNReal Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Named inputs of `prop:secondorder`** (each one step of the proof), for the folded density `F`, the grids `T`,
the folded score `s`, the Christoffel function `Pi`, the information `I` and the Whittle value `J` (`0 < h ≤ 1`). -/
structure P2SecondOrderInputs (D : Set E) (F : ℝ → E → ℝ) (T : ℝ → Finset E) (s Pi : ℝ → E → ℝ)
    (I J : ℝ → ℝ) (Cg CF M r Cd Cs : ℝ) : Prop where
  /-- `G_h ⊆ D`. -/
  sub : ∀ h, ∀ t ∈ T h, t ∈ D
  /-- `lem:fold`(1): `f_h > 0`, measurable, `f_h(ω) ≤ C_F(1+|ζ|)^{2β}f_h(ω-ζ)`. -/
  pos : ∀ h, 0 < h → ∀ ω, 0 < F h ω
  meas : ∀ h, Measurable (F h)
  ratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ)
  /-- `lem:fold`(3) (log-gradient): `|∇log f_h| ≤ C_g m₁`. -/
  grad : GridGrad F Cg
  /-- Case (b) of `gd-lem:christ`: periodic local masses at every radius `R < π/h` (torus embedding of `B(ω,R)` and
  the lattice sum bound). -/
  localMass : ∀ h, 0 < h → h ≤ 1 → ∀ R, 0 ≤ R → R < π / h → LocalMass (F h) (T h) (gridNorm F h) R r Cd
  /-- eq:christoffel: `Π(ω,ω) = sup_{u∈V}|u(ω)|²/‖u‖²`, so a bound `F_h(ω)|p(ω)|² ≤ B‖p‖²` on `span{e_t : t ∈ G_h}`
  bounds `Π(ω,ω)`. -/
  pi_le : ∀ h, 0 < h → h ≤ 1 → ∀ ω (B : ℝ),
    (∀ (a : E → ℂ) (N₀ : ℝ), 0 ≤ N₀ → gridNorm F h (trigPoly (T h) a) ≤ ENNReal.ofReal N₀ →
      F h ω * ‖trigPoly (T h) a ω‖ ^ 2 ≤ B * N₀) → Pi h ω ≤ B
  pi_nonneg : ∀ h, 0 < h → h ≤ 1 → ∀ ω, 0 ≤ Pi h ω
  pi_meas : ∀ h, Measurable (Pi h)
  /-- `lem:fold`(3): `s_J² ≤ Cm_{d/2}²` on `C_h` (`θ_J` of order `d/2`). -/
  score : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ Ch h, s h ω ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ))
  score_meas : ∀ h, Measurable (s h)
  /-- `lem:trace`: `2I_{h,JJ} ≤ ∫_{C_h}s_J²Π(ω,ω)dω`. -/
  trace : ∀ h, 0 < h → h ≤ 1 → 2 * I h ≤ ∫ ω in Ch h, s h ω ^ 2 * Pi h ω
  /-- `2J_{h,JJ} = c_D∫_{C_h}s_J²`, `c_D = |D|(2π)^{-d}`. -/
  whittle : ∀ h, 0 < h → h ≤ 1 →
    2 * J h = (volume (closure D)).toReal / (2 * π) ^ d * ∫ ω in Ch h, s h ω ^ 2

/-- **The two Christoffel bounds of the proof of `prop:secondorder`**: `Π_h ≤ C₀` everywhere (`0 < h ≤ 1`) and
`Π_h(ω) ≤ c_D + C(1+|ω|)^{-1/4}` for `ω ∈ C_h`, `|ω| ≥ 8`, `0 < h ≤ h₀`. -/
theorem P2_secondorder_pi {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    {F : ℝ → E → ℝ} {T : ℝ → Finset E} {s Pi : ℝ → E → ℝ} {I J : ℝ → ℝ} {Cg CF M r Cd Cs CD N Cdec : ℝ}
    (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd) (hCD : 0 ≤ CD) (hMr : 0 ≤ M + r) (hN : 2 * (M + r) + 2 * (d : ℝ) + 5 ≤ 2 * N)
    (hker : ScaledKernels D CD N Cdec) (H : P2SecondOrderInputs D F T s Pi I J Cg CF M r Cd Cs) :
    ∃ C₀ C h₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      (∀ h, 0 < h → h ≤ 1 → ∀ ω, Pi h ω ≤ C₀) ∧
      (∀ h, 0 < h → h ≤ h₀ → ∀ ω ∈ Ch h, 8 ≤ ‖ω‖ →
        Pi h ω ≤ (volume (closure D)).toReal / (2 * π) ^ d + C * (1 + ‖ω‖) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨⟨C₀, hC₀, hb⟩, -⟩ := christoffel_grid hD hD0 F hCF hCd H.pos H.meas H.ratio H.grad
  obtain ⟨C, h₀, hC, hh₀, hh₀1, hrate⟩ :=
    christoffel_grid_rate F hCF hCd hCD hMr hN hker H.pos H.meas H.ratio H.grad
  refine ⟨C₀, C, h₀, hC₀, hC, hh₀, hh₀1, fun h hh hh1 ω => ?_, fun h hh hhh₀ ω hω hω8 => ?_⟩
  · exact H.pi_le h hh hh1 ω C₀ fun a N₀ hN0 hNb =>
      hb h hh hh1 (T h) (H.sub h) (H.localMass h hh hh1 0 le_rfl (by positivity)) a N₀ hN0 hNb ω
  · have hh1 := hhh₀.trans hh₀1
    have e : (finrank ℝ E) = d := finrank_euclideanSpace_fin
    refine H.pi_le h hh hh1 ω _ fun a N₀ hN0 hNb => ?_
    have := hrate h hh hhh₀ (T h) (H.sub h) (H.localMass h hh hh1) ω hω hω8 a N₀ hN0 hNb
    rwa [e] at this

/-- **`prop:secondorder`** (second-order upper bound): under the named inputs `P2SecondOrderInputs` (Assumptions A–B
through `lem:fold`, `lem:trace`, the Christoffel function on `G_h`) and the frequency-adapted kernels of the Lipschitz
domain `D` (`ScaledKernels`, any order `2N ≥ 2(M+r)+2d+5`), there are `C` and `h₀ > 0` with
`I_{h,JJ} ≤ J_{h,JJ} + C` for `0 < h ≤ h₀`. -/
theorem P2_prop_secondorder {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    {F : ℝ → E → ℝ} {T : ℝ → Finset E} {s Pi : ℝ → E → ℝ} {I J : ℝ → ℝ} {Cg CF M r Cd Cs CD N Cdec : ℝ}
    (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCD : 0 ≤ CD) (hMr : 0 ≤ M + r)
    (hN : 2 * (M + r) + 2 * (d : ℝ) + 5 ≤ 2 * N)
    (hker : ScaledKernels D CD N Cdec) (H : P2SecondOrderInputs D F T s Pi I J Cg CF M r Cd Cs) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → I h ≤ J h + C := by
  obtain ⟨C₀, C, h₀, hC₀, hC, hh₀, hh₀1, hglob, hrate⟩ := P2_secondorder_pi hD hD0 hCF hCd hCD hMr hN hker H
  set cD := (volume (closure D)).toReal / (2 * π) ^ d
  have hcD : 0 ≤ cD := by positivity
  set B := Cs * (C + C₀ * (1 + 8) ^ (1 / 4 : ℝ)) *
    ∫ u : E, (1 + ‖u‖) ^ (-((finrank ℝ E : ℝ) + 1 / 4))
  refine ⟨B / 2, h₀, hh₀, fun h hh hhh₀ => ?_⟩
  have hh1 := hhh₀.trans hh₀1
  have e : ((finrank ℝ E : ℕ) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hS := measurableSet_Ch (d := d) h
  have hfin : volume (Ch h : Set E) ≠ ⊤ := (isCompact_Ch h).measure_lt_top.ne
  have hsb : ∀ ω ∈ Ch h, s h ω ^ 2 ≤ Cs := fun ω hω => by
    refine (H.score h hh hh1 ω hω).trans ?_
    have : (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by simp)
    nlinarith
  have hgm : Measurable fun ω => s h ω ^ 2 := (H.score_meas h).pow_const 2
  have hgi : IntegrableOn (fun ω => s h ω ^ 2) (Ch h) :=
    Measure.integrableOn_of_bounded (M := Cs) hfin hgm.aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsb ω hω))
  have hgPi : IntegrableOn (fun ω => s h ω ^ 2 * Pi h ω) (Ch h) :=
    Measure.integrableOn_of_bounded (M := Cs * C₀) hfin (hgm.mul (H.pi_meas h)).aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (H.pi_nonneg h hh hh1 ω))]
        exact mul_le_mul (hsb ω hω) (hglob h hh hh1 ω) (H.pi_nonneg h hh hh1 ω) hCs))
  have hint := setIntegral_le_of_rate (V := E) (c := cD) (ρ := 8) hS hcD hC₀ hC hCs (by norm_num)
    (fun ω _ => sq_nonneg _) (fun ω hω => by rw [e]; exact H.score h hh hh1 ω hω)
    (fun ω _ => hglob h hh hh1 ω) (fun ω hω hω8 => hrate h hh hhh₀ ω hω hω8) hgi hgPi
  have htr := H.trace h hh hh1
  have hJ := H.whittle h hh hh1
  have : 2 * I h ≤ 2 * J h + B := by rw [hJ]; exact htr.trans hint
  linarith

/-! ## `prop:secondlimit`: Step 0 and the assembly -/

/-- `A_h = ∫s_h²{Π_h(ω,ω) - c_D}` (Step 0 of `prop:secondlimit`). -/
def P2slA (c : ℝ) (s pd : E → ℝ) : ℝ := ∫ ω, s ω ^ 2 * (pd ω - c)

/-- `B_h = ½∬{s_h(ω) - s_h(η)}²|Π_h(ω,η)|²` (Step 0 of `prop:secondlimit`). -/
def P2slB (s : E → ℝ) (k : E × E → ℝ) : ℝ := (1 / 2) * ∫ z, (s z.1 - s z.2) ^ 2 * k z ∂(volume.prod volume)

/-- **Step 0 of `prop:secondlimit`** (decomposition `eq:sl-dec`): with `s_h`, `Π_h` extended by `0` off `C_h`,
`k = |Π_h(ω,η)|²` symmetric with `∫k(ω,η)dη = Π_h(ω,ω)` (orthonormal basis of `V`), `2I = ∬s(ω)s(η)k`
(`lem:trace`, `tr(SΠSΠ) = ∑|⟨Sφ_i,φ_j⟩|²`) and `2J = c_D∫s²`: `2(I - J) = A - B`. -/
theorem P2_secondlimit_decomp {c Ih Jh : ℝ} (s pd : E → ℝ) (k : E × E → ℝ) (hsym : ∀ ω η, k (ω, η) = k (η, ω))
    (hmarg : ∀ ω, ∫ η, k (ω, η) = pd ω)
    (h1 : Integrable (fun z : E × E => s z.1 ^ 2 * k z) (volume.prod volume))
    (h2 : Integrable (fun z : E × E => s z.1 * s z.2 * k z) (volume.prod volume))
    (hs2 : Integrable (fun ω => s ω ^ 2)) (hspd : Integrable (fun ω => s ω ^ 2 * pd ω))
    (htrace : 2 * Ih = ∫ z, s z.1 * s z.2 * k z ∂(volume.prod volume))
    (hJ : 2 * Jh = c * ∫ ω, s ω ^ 2) :
    2 * (Ih - Jh) = P2slA c s pd - P2slB s k := by
  have hd := GaussianLean.Christoffel.integral_kernel_decomp (μ := volume) s pd k hsym hmarg h1 h2
  have hA : P2slA c s pd = (∫ ω, s ω ^ 2 * pd ω) - c * ∫ ω, s ω ^ 2 := by
    unfold P2slA
    have e : (fun ω => s ω ^ 2 * (pd ω - c)) = fun ω => s ω ^ 2 * pd ω - c * s ω ^ 2 := by funext ω; ring
    rw [e, integral_sub hspd (hs2.const_mul c), integral_const_mul]
  rw [hA]; unfold P2slB; linarith

/-- **Named inputs of `prop:secondlimit`** along a filter `l` (e.g. `h → 0`): for each `h`, Step 0 data (`s_h`, the
diagonal `pd_h = Π_h(ω,ω)`, the kernel `k_h = |Π_h(ω,η)|²`, symmetric, with marginal `pd_h`, the trace identity
`2I_h = ∬s_hs_hk_h` and `2J_h = c_D∫s_h²`, integrability), and the limits of Steps 1–4: `A_h → A_D`, `B_h → B_D`
(pointwise convergence `s_h → s`, `Π_h → Π_D` from `P_h → P_D` strongly; domination by `|Π_h - c_D| ≤ C|ω|^{-1/4}`
and the localisation `eq:sl-loc`). -/
structure P2SecondLimitInputs {ι : Type*} (I J : ι → ℝ) (c : ℝ) (s pd : ι → E → ℝ) (k : ι → E × E → ℝ)
    (l : Filter ι) (AD BD : ℝ) : Prop where
  sym : ∀ h ω η, k h (ω, η) = k h (η, ω)
  marg : ∀ h ω, ∫ η, k h (ω, η) = pd h ω
  int1 : ∀ h, Integrable (fun z : E × E => s h z.1 ^ 2 * k h z) (volume.prod volume)
  int2 : ∀ h, Integrable (fun z : E × E => s h z.1 * s h z.2 * k h z) (volume.prod volume)
  ints : ∀ h, Integrable (fun ω => s h ω ^ 2)
  intpd : ∀ h, Integrable (fun ω => s h ω ^ 2 * pd h ω)
  trace : ∀ h, 2 * I h = ∫ z, s h z.1 * s h z.2 * k h z ∂(volume.prod volume)
  whittle : ∀ h, 2 * J h = c * ∫ ω, s h ω ^ 2
  limA : Filter.Tendsto (fun h => P2slA c (s h) (pd h)) l (nhds AD)
  limB : Filter.Tendsto (fun h => P2slB (s h) (k h)) l (nhds BD)

/-- **`prop:secondlimit`, assembly**: under `P2SecondLimitInputs`, `I_{h,JJ} - J_{h,JJ} → L_D = ½(A_D - B_D)`. -/
theorem P2_prop_secondlimit {ι : Type*} {I J : ι → ℝ} {c : ℝ} {s pd : ι → E → ℝ} {k : ι → E × E → ℝ}
    {l : Filter ι} {AD BD : ℝ} (H : P2SecondLimitInputs I J c s pd k l AD BD) :
    Filter.Tendsto (fun h => I h - J h) l (nhds ((1 / 2) * (AD - BD))) := by
  have e : (fun h => I h - J h) = fun h => (1 / 2) * (P2slA c (s h) (pd h) - P2slB (s h) (k h)) := by
    funext h
    have := P2_secondlimit_decomp (s h) (pd h) (k h) (H.sym h) (H.marg h) (H.int1 h) (H.int2 h) (H.ints h)
      (H.intpd h) (H.trace h) (H.whittle h)
    linarith
  rw [e]
  exact (H.limA.sub H.limB).const_mul _

end GaussianLean.Skeleton
