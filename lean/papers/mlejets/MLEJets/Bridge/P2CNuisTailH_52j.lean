import MLEJets.Bridge.P2CNuisTailPieces_52j

/-!
# (ChH): Step 2 of `thm:lk-main`(d) over a compact convex nuisance set for the (c) model, `d ≤ 3`

`supp/tool_lik.tex` l.300–316 (Step 2 of the proof of `thm:lk-main`(d), the far-region chaos bound on `𝒰ₙ × H`), for
the (c) model of `thm:part2`(c) (`supp/part2.tex` l.536–539, prop:nlbeta(c) l.594–629) with the nuisance maximised
over a compact convex `H ∋ η₀`, `a` `C¹` on a neighbourhood of `H` (the paper's nuisance bounds of `sec:nuggetlan`
on `H' ⊃ H`), prop:nlorders designs, `d ≤ 3`.

* `affCyl_subset_near4_52j`: the cylinders `(cⱼ + [-½,½]³) × Hc` lie in `P2near(1, L, 4, 2·box) × Hc`;
* **`affCovK_tailHSBody_H_52j`**: `TailHSBody affCovK (P2near(2, box)) H` — the affine parametrization of `H`
  (`exists_affParam`), the lattice centres, the `C¹` chaos matrix on the cylinders (`affChaos_matC1On_52j`),
  `tr N² ≤ C(1+‖u‖)²` (`affModelK_trN2_near4H_52j`) and `tr(∂N)² ≤ C` in every direction
  (`trace_dirMat_chaosDer_le_52j`, `affSigDerP_dirMat_52j`, `affModelK_hderU_near4H_52j`,
  `affModelK_hderEta_core_52j`), the lattice tail;
* **`affModelK_ChH_52j`**: the input (ChH) of `affFamilyK_nlbeta_c_jointH_lip_52c` on the paper's raw `Θ × S`
  (`farChaos_of_tailHSBody`, raw near region ⊆ box near region).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open GaussianLean.Skeleton.LK (cubeHull)
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **The cylinders lie in `P2near(1, L, 4, 2·box) × Hc`** (`affCyl_subset_near4` with any nuisance factor). -/
theorem affCyl_subset_near4_52j (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) {rH : ℕ}
    (Hc : Set (EuclideanSpace ℝ (Fin rH))) :
    ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) Hc,
      WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n ∧ z.2 ∈ Hc := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨hΔ0, hΔL⟩ := affNatΔ_small a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hsmall : ∀ b, ∀ᶠ n in atTop, |Δ n b| ≤ B b := fun b =>
    ((hΔ0 b).abs.eventually (gt_mem_nhds (by simpa using hB b))).mono fun n hn => by simpa using hn.le
  filter_upwards [eventually_all.2 hsmall, hΔL, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0]
    with n hsn hΔLn hLn j z hz
  have hΔ1 : |Δ n 1| ≤ 2 / L n := by rw [le_div_iff₀ hLn]; exact hΔLn
  have h24 : 2 / L n + 2 / L n = 4 / L n := by ring
  have hb : Metric.closedBall (0 : Fin (2 + 1) → ℝ) 1 ⊆ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    intro u hu
    have hu1 : ∀ a, |u a| ≤ 1 := fun a => by
      have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hu) a
      rwa [Real.norm_eq_abs] at this
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| := fun a => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu1 a)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2 * B a
      linarith [hle a, hsn a, hB a]
    · show |Δ n 1 * u 1| < 4 / L n
      have : 0 < 2 / L n := by positivity
      linarith [hle 1]
  have hh : cubeHull {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n} ⊆
      {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    rintro x ⟨k, hkx, y, hy, hky⟩
    have hxy := abs_sub_le_one_of_cube hkx hky
    have hle : ∀ a, |Δ n a * x a| ≤ |Δ n a * y a| + |Δ n a| := fun a => by
      have e : Δ n a * x a = Δ n a * y a + Δ n a * (x a - y a) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxy a)
    have hyb : ∀ a, |Δ n a * y a| ≤ B a := hy.1
    have hyn : |Δ n 1 * y 1| < 2 / L n := hy.2
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * x a| ≤ 2 * B a
      linarith [hle a, hsn a, hyb a]
    · show |Δ n 1 * x 1| < 4 / L n
      linarith [hle 1]
  exact cyl_ctrOf_subset hb hh Hc j hz

set_option maxHeartbeats 8000000 in
/-- **`TailHSBody` of the (c) model over a compact convex nuisance set, `d ≤ 3`** (Step 2 of `thm:lk-main`(d) over
`H`, for the box near region): `a` `C¹` on an open `O ⊇ H`, prop:nlorders designs. -/
theorem affCovK_tailHSBody_H_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    TailHSBody (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n}) H := by
  set Cv := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn with hCv
  set C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := Wq.pos
    linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  have hh0 : 0 < Wq.h := Wq.pos
  -- the range bounds and the derivative bound on `H`
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  obtain ⟨alo, ahi, halo, hah, haB⟩ := exists_a_bounds a ha hHc ⟨η0, hη0⟩ haH
  obtain ⟨Ka, hKa⟩ := hHc.exists_bound_of_continuousOn (hDac.mono hHO)
  -- the affine parametrization of `H`
  obtain ⟨rH, Lp, hAP⟩ := exists_affParam hHcv hHc hη0
  set Hc : Set (EuclideanSpace ℝ (Fin rH)) := {p | Lp p + η0 ∈ H} with hHcdef
  -- the bounds on `P2near(1, L, 4, 2·box) × H`
  obtain ⟨c, C', hc, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (fun b => 2 * B b) halo hah haB
  obtain ⟨Cg2, hCg2, hN2⟩ := affModelK_trN2_near4H_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn (fun b => 2 * B b) halo hah haB (haB η0 hη0)
  obtain ⟨C₃, hC₃, hU⟩ := affModelK_hderU_near4H_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx
    A0 hK hfill w Cn (fun b => 2 * B b) halo haB (haB η0 hη0)
  obtain ⟨Ce, hCe, hE⟩ := affModelK_hderEta_core_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s L K xd σ0sq hσ hL hD hxD hK A0
    w Cn (2 * B 0) halo haB (haB η0 hη0)
  have hcyl := affCyl_subset_near4_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    hB Hc
  have hψ : (fun p => Lp p + Cv.η₀) 0 = Cv.η₀ := by simp
  set Cder := c⁻¹ ^ 4 * (2 * C₃ + 2 * (Ce * (Ka * ‖Lp‖) ^ 2)) with hCder
  have hsq : ((2 + 1 : ℕ) : ℝ) < ((2 + 1 + rH : ℕ) : ℝ) + 2 := by
    have : ((2 + 1 : ℕ) : ℝ) ≤ ((2 + 1 + rH : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  refine ⟨rH, Lp, Hc, Hc, ((2 + 1 + rH : ℕ) : ℝ) + 2,
    fun n j => GaussianLean.TailLattice.ctrOf {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n} j,
    fun n => chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n),
    max (4 * Cg2) Cder, ?h1, subset_rfl, hAP.convex, hAP.compact, hAP.interior_nonempty, ?h6, ?h7, ?h8, ?h9, ?h10,
    ?h11⟩
  case h1 =>
    intro η hη
    obtain ⟨p, hp⟩ := hAP.onto η hη
    exact ⟨p, show Lp p + η0 ∈ H by rw [hp]; exact hη, hp⟩
  case h6 =>
    have : (0 : ℝ) ≤ ((2 + 1 + rH : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  case h7 => linarith
  case h8 => exact Eventually.of_forall fun n u hu => GaussianLean.TailLattice.exists_norm_sub_ctrOf_le hu
  case h9 =>
    filter_upwards [hcyl, hLt.eventually_gt_atTop (4 / Wq.h)] with n hcn hLn j
    have hL0 : 0 < L n := lt_trans (by positivity) hLn
    refine affChaos_matC1On_52j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n hO hDa hDac Lp (fun z hz => ?_)
    obtain ⟨h1, h2⟩ := hcn j z hz
    refine ⟨?_, hHO h2⟩
    have hb : |Δ n 1 * z.1 1| < 4 / L n := h1.2
    have h4 : 4 / L n < Wq.h := by
      rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hh0] at hLn; linarith
    linarith [(abs_lt.1 hb).1]
  case h10 =>
    filter_upwards [hcyl, hbr, hN2, hU, hE, hLt.eventually_gt_atTop (4 / Wq.h)] with n hcn hbn hNn hUn hEn hLn j z hz
    have hL0 : 0 < L n := lt_trans (by positivity) hLn
    obtain ⟨hz1, hz2⟩ := hcn j z hz
    set η := Lp z.2 + η0 with hη
    have hηH : η ∈ H := hz2
    have hzh : -Wq.h ≤ Δ n 1 * z.1 1 := by
      have hb : |Δ n 1 * z.1 1| < 4 / L n := hz1.2
      have h4 : 4 / L n < Wq.h := by
        rw [div_lt_iff₀ hL0]; rw [div_lt_iff₀ hh0] at hLn; linarith
      linarith [(abs_lt.1 hb).1]
    constructor
    · -- `tr N² ≤ C(1+‖u‖)²`
      rw [Cv.comp_chaosMat (fun p => Lp p + Cv.η₀) hψ]
      have h1 := hNn z.1 hz1 η hηH
      have h2 : (1 + ‖WithLp.toLp 2 z.1‖) ^ 2 ≤ 4 * (1 + ‖z.1‖) ^ 2 := by
        have := norm_toLp_le_two_mul z.1
        have h0 : 0 ≤ ‖WithLp.toLp 2 z.1‖ := norm_nonneg _
        nlinarith [norm_nonneg z.1]
      calc _ ≤ Cg2 * (1 + ‖WithLp.toLp 2 z.1‖) ^ 2 := h1
        _ ≤ Cg2 * (4 * (1 + ‖z.1‖) ^ 2) := mul_le_mul_of_nonneg_left h2 hCg2
        _ = (4 * Cg2) * (1 + ‖z.1‖) ^ 2 := by ring
        _ ≤ max (4 * Cg2) Cder * (1 + ‖z.1‖) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · -- `tr (∂ᵢN)² ≤ C`
      have hgen : ∀ (v : Fin (2 + 1) → ℝ) (h : EuclideanSpace ℝ (Fin rH)), v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 →
          ‖h‖ ≤ 1 → (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
            (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h) *
            dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
            (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h)).trace ≤ Cder := by
        intro v h hv hh
        have hDs : (dirMat (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h))ᵀ =
            dirMat (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) := by
          ext i l
          exact congrArg (fun T : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)) →L[ℝ] ℝ => T (v, h))
            (congrArg (fun T => ContinuousLinearMap.comp T _)
              (affSigDer_symm_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n l i _))
        set Au := specCov volume (C.x n) (fun ω => C.F n (WithLp.toLp 2 z.1) η ω *
            (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) +
          (Δ n 2 * v 2 * Real.exp (Δ n 2 * z.1 2 / σ0sq)) • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ) with hAu
        set t := Da η (Lp h) with ht
        set Ae := specCov volume (C.x n) (fun ω => -(Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 z.1) 1) * t /
            (a η + ‖ω‖ ^ 2)) * C.F n (WithLp.toLp 2 z.1) η ω) with hAe
        have heq : dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) =
            Au + Ae := affSigDerP_dirMat_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ Da Lp n z hzh v h
        have hb1 := trace_dirMat_chaosDer_le_52j Cv (fun p => Lp p + Cv.η₀) hψ n
          (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z (v, h) hc (hbn z.1 hz1 η hηH) hDs
        have hb2 : (dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
            (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h) *
            dirMat (chaosDer_52j Cv (fun p => Lp p + Cv.η₀) 0 n
            (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n) z) (v, h)).trace ≤
            c⁻¹ ^ 4 * ((C.Sig n 0 C.η0)⁻¹ *
              dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) *
              (C.Sig n 0 C.η0)⁻¹ *
              dirMat (k := C.K n) (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h)).trace := hb1
        rw [heq] at hb2
        refine hb2.trans ?_
        have hAus : Auᵀ = Au := by
          rw [hAu, Matrix.transpose_add, specCov_symm]
          simp
        have hAes : Aeᵀ = Ae := specCov_symm _ _
        set Wm : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := Cv.wh n Cv.η₀ with hWm
        have hwh : Wm * C.Sig n 0 C.η0 * Wmᵀ = 1 := Cv.wh_whiten n Cv.η₀
        have hsplit := trace_inv_add_sq_le_52j hwh hAus hAes
        have hUb : ((C.Sig n 0 C.η0)⁻¹ * Au * (C.Sig n 0 C.η0)⁻¹ * Au).trace ≤ C₃ :=
          (hUn (WithLp.toLp 2 z.1) hz1 η hηH v).trans (by nlinarith)
        have ht2 : t ^ 2 ≤ (Ka * ‖Lp‖) ^ 2 := by
          have h1 : |t| ≤ Ka * ‖Lp‖ := by
            rw [← Real.norm_eq_abs, ht]
            calc ‖Da η (Lp h)‖ ≤ ‖Da η‖ * ‖Lp h‖ := (Da η).le_opNorm _
              _ ≤ Ka * (‖Lp‖ * ‖h‖) := mul_le_mul (hKa η hηH) (Lp.le_opNorm h) (norm_nonneg _)
                  ((norm_nonneg _).trans (hKa η hηH))
              _ ≤ Ka * (‖Lp‖ * 1) := by
                  have hKa0 : 0 ≤ Ka := (norm_nonneg _).trans (hKa η hηH)
                  gcongr
              _ = Ka * ‖Lp‖ := by ring
          have := pow_le_pow_left₀ (abs_nonneg t) h1 2
          rwa [sq_abs] at this
        have hEb : ((C.Sig n 0 C.η0)⁻¹ * Ae * (C.Sig n 0 C.η0)⁻¹ * Ae).trace ≤ Ce * (Ka * ‖Lp‖) ^ 2 :=
          (hEn (WithLp.toLp 2 z.1) (hz1.1 0) hz1.2 η hηH t).trans (mul_le_mul_of_nonneg_left ht2 hCe)
        have hc4 : 0 ≤ c⁻¹ ^ 4 := by positivity
        calc c⁻¹ ^ 4 * ((C.Sig n 0 C.η0)⁻¹ * (Au + Ae) * (C.Sig n 0 C.η0)⁻¹ * (Au + Ae)).trace
            ≤ c⁻¹ ^ 4 * (2 * ((C.Sig n 0 C.η0)⁻¹ * Au * (C.Sig n 0 C.η0)⁻¹ * Au).trace +
                2 * ((C.Sig n 0 C.η0)⁻¹ * Ae * (C.Sig n 0 C.η0)⁻¹ * Ae).trace) :=
              mul_le_mul_of_nonneg_left hsplit hc4
          _ ≤ Cder := by
              rw [hCder]
              refine mul_le_mul_of_nonneg_left ?_ hc4
              linarith
      intro i
      rcases i with k | k
      · rw [stdBasis_inl]
        refine (hgen _ _ ?_ (by simp)).trans (le_max_right _ _)
        fin_cases k <;> simp
      · rw [stdBasis_inr]
        refine (hgen _ _ (by simp) ?_).trans (le_max_right _ _)
        simp
  case h11 =>
    intro ε hε
    obtain ⟨T, hT1, hT⟩ := GaussianLean.TailLattice.exists_tail_cubeCtr_le hsq hε
    exact ⟨T, hT1, Eventually.of_forall fun n =>
      (GaussianLean.TailLattice.tsum_ctrOf_le _ (by linarith)).trans hT⟩

set_option maxHeartbeats 8000000 in
/-- **(ChH) for the (c) model on the paper's raw `Θ × S`, `d ≤ 3`, with no named input**: the far-region chaos bound
of Step 2 of `thm:lk-main`(d) uniformly over a compact convex nuisance set `H ∋ η₀` (`a` `C¹` on an open `O ⊇ H`,
prop:nlorders designs) — the input (ChH) of `affFamilyK_nlbeta_c_jointH_lip_52c`. -/
theorem affModelK_ChH_52j (hd3 : d ≤ 3) (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ENNReal}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      ProbabilityTheory.multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M 1 L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
            (C.chaosMat n u η).trace)|} ≤ ε := by
  intro M C U c' hc' ε hε
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  set B : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, |blo| + |bhi| + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBdef
  have hB : ∀ b, 0 < B b := by
    intro b
    fin_cases b
    · show 0 < max |tlo| |thi| + 4
      have := (abs_nonneg tlo).trans (le_max_left _ |thi|); linarith
    · show 0 < |blo| + |bhi| + 1
      positivity
    · show 0 < σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1
      have : 0 ≤ σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) := by positivity
      linarith
  have hUn : ∀ n (u : Fin (2 + 1) → ℝ), WithLp.toLp 2 u ∈ P2near M 1 L 2 U n →
      WithLp.toLp 2 u ∈ P2near M 1 L 2 (P2box Δ B) n := by
    intro n u hu
    refine ⟨fun b => ?_, hu.2⟩
    have h := rawV_near_box hσ hslo hΘr n (WithLp.toLp 2 u).ofLp hu.1 hu.2 b
    refine h.trans ?_
    fin_cases b
    · exact le_rfl
    · show max blo bhi + 1 ≤ |blo| + |bhi| + 1
      have h1 : blo ≤ |blo| + |bhi| := by have := le_abs_self blo; have := abs_nonneg bhi; linarith
      have h2 : bhi ≤ |blo| + |bhi| := by have := le_abs_self bhi; have := abs_nonneg blo; linarith
      have := max_le h1 h2
      linarith
    · exact le_rfl
  have hT := affCovK_tailHSBody_H_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    w Cn hB hHc hHcv hη0 hO hHO hDa hDac
  obtain ⟨T, hTn⟩ := farChaos_of_tailHSBody hT hc' hε
  refine ⟨T, ?_⟩
  filter_upwards [hTn] with n hn
  refine le_trans (measure_mono ?_) hn
  rintro y ⟨u, hu, hTu, η, hη, hcu⟩
  exact ⟨u, hUn n u hu, hTu, η, hη, hcu⟩

end MLEJets.NlBetaW
