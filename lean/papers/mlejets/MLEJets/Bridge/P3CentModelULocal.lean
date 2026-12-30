import MLEJets.Bridge.P3CentModelUNear
import MLEJets.Bridge.P3CentNuisRep

/-!
# The local inputs (`lem:pc-local`, E–G case) for the unclipped centred model

Paper: `supp/part3.tex`, `lem:pc-local` (E–G case), `ass:K`(i).

Re-run on `centModelU` (`Θ'ₙ = A_h⁻¹U`) of the (V2)/`LocalM` chain of `centModel`:

* `abs_centD2_le_U`: the dominating bound of `∂_a∂_bf^c` on `A_h⁻¹U` from the uniform `ass:K`(i) (exponent
  `s' = β₋ + d/2`; the clipped version reads `dist y ϑ₀ < 1`, `|β-β₀| < ε₀/2`);
* `centModelU_DrN_hasFDerivAt` (with exponent `min(sₙ, s')`), `centModelU_DrN_measurable`;
* `centModelU_ball_sub`: every closed ball lies eventually in
  `{u : ϑ₀+Δₙu ∈ A_h⁻¹U, |Δ_ββu_β| < ε₀/2, |Δ_ββu_β|log(1/h) ≤ 1}`;
* `centModelU_l2PcLocalSymbEnv`, `centModelU_localM_Cs`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The dominating bound for `∂_a∂_bf^c` on `A_h⁻¹U`** (from the uniform `ass:K`(i), no distance clipping):
`|centD2| ≤ K(1+2|log(1/h)|)²(1+|ω|)^{-s'}` with `s' = β₋ + d/2 > d`. -/
theorem abs_centD2_le_U {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hK : centAssKi L U γ) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ s' K : ℝ, (d : ℝ) < s' ∧ 0 ≤ K ∧ ∀ h : ℝ, ∀ v : P3Vec (p + 2), cent x₀.2.2 h v ∈ U → ∀ a b : Fin (p + 2), ∀ ω,
      |centD2 L x₀.2.2 h v a b ω| ≤
        K * (1 + 2 * |Real.log (1 / h)|) ^ 2 * (1 + ‖ω‖) ^ (-s') := by
  obtain ⟨⟨βm, hβm, hβU⟩, ⟨c0, C, hc0, hCb⟩, -, -⟩ := hK
  set B0 := max C 0
  have hB0 : 0 ≤ B0 := le_max_right _ _
  obtain ⟨C1, hC1, hC⟩ := abs_pd_le_of_comp hF hU hx₀ hLS
  obtain ⟨C2, hC2, hD⟩ := abs_pd2_le_of_comp hF hU hx₀ hLS
  have hd0 := Nat.cast_nonneg (α := ℝ) d
  set ε := (2 * βm - d) / 2 with hεdef
  have he : 0 < ε := by simp only [ε]; linarith
  set K1 := 1 + p * C1 + C1
  set K2 := (p + 1) * ((p + 1) * C2)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨2 * βm - ε, B0 * ((K1 + 4 / ε) ^ 2 + K2), by simp only [ε]; linarith, by positivity, fun h v hv a b ω => ?_⟩
  set y := cent x₀.2.2 h v
  set c := 1 + 2 * |Real.log (1 / h)|
  have hc : 0 ≤ c := by positivity
  have hy : y ∈ U := hv
  obtain ⟨ha1, ha2, ha3⟩ := centLin_single_bound h a
  obtain ⟨hb1, hb2, hb3⟩ := centLin_single_bound h b
  have hen := Partials19b.eNorm_nonneg ω
  set X := (1 + Partials19b.eNorm ω) ^ (ε / 2)
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by linarith)
  have hℓ := log_one_add_nsq_le_rpow (half_pos he) ω
  have hℓ0 : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
  have hlog : K1 + Real.log (1 + nsq ω) ≤ (K1 + 4 / ε) * X := by
    have : 2 / (ε / 2) = 4 / ε := by field_simp; ring
    rw [this] at hℓ; nlinarith [show 0 ≤ 4 / ε by positivity]
  have hpa : |pd L y (centLin h (EuclideanSpace.single a 1)) ω| ≤ c * ((K1 + 4 / ε) * X) :=
    (hC y hy _ c ha1 ha2 ha3 ω).trans (mul_le_mul_of_nonneg_left (by simpa [K1, add_assoc] using hlog) hc)
  have hpb : |pd L y (centLin h (EuclideanSpace.single b 1)) ω| ≤ c * ((K1 + 4 / ε) * X) :=
    (hC y hy _ c hb1 hb2 hb3 ω).trans (mul_le_mul_of_nonneg_left (by simpa [K1, add_assoc] using hlog) hc)
  have hp2 := hD y hy (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) c c
    hb2 hb3 ha2 ha3 ω
  have h1 : Real.exp (L y ω) ≤ B0 * (1 + Partials19b.eNorm ω) ^ (-2 * βm) := by
    refine (hCb y hy ω).2.trans ?_
    have hm : (1 + Partials19b.eNorm ω) ^ (-2 * y.2.2) ≤ (1 + Partials19b.eNorm ω) ^ (-2 * βm) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hβU y hy])
    exact mul_le_mul (le_max_left _ _) hm (by positivity) hB0
  have hY0 : 0 ≤ (1 + Partials19b.eNorm ω) ^ (-2 * βm) := by positivity
  have h2 : (1 + Partials19b.eNorm ω) ^ (-2 * βm) * (X * X) ≤
      (1 + ‖ω‖) ^ (-(2 * βm - ε)) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact onePlus_rpow_le (by simp only [ε]; linarith) (by linarith) ω
  have hin : |pd L y (centLin h (EuclideanSpace.single a 1)) ω * pd L y (centLin h (EuclideanSpace.single b 1)) ω +
      pd2 L y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω| ≤
      c ^ 2 * ((K1 + 4 / ε) ^ 2 + K2) * (X * X) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hA : 0 ≤ (K1 + 4 / ε) * X := by positivity
    have hXX : 1 ≤ X * X := by nlinarith
    calc _ ≤ c * ((K1 + 4 / ε) * X) * (c * ((K1 + 4 / ε) * X)) + c * c * K2 :=
          add_le_add (mul_le_mul hpa hpb (abs_nonneg _) (by positivity)) hp2
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hc hc) hK2]
  unfold centD2
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (L y ω) * |_| ≤ (B0 * (1 + Partials19b.eNorm ω) ^ (-2 * βm)) *
        (c ^ 2 * ((K1 + 4 / ε) ^ 2 + K2) * (X * X)) := mul_le_mul h1 hin (abs_nonneg _) (by positivity)
    _ = B0 * ((K1 + 4 / ε) ^ 2 + K2) * c ^ 2 *
        ((1 + Partials19b.eNorm ω) ^ (-2 * βm) * (X * X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

section centLocalU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **(V2), second `HasFDerivAt` clause for `centModelU`**: `∂_u(∂_{u_a}r_u) = D2rN centD2N` at every `u` with
`ϑ₀ + Δₙu ∈ Θ'ₙ`. -/
theorem centModelU_DrN_hasFDerivAt (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
      (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).Θ' n) (x : E × Fin 2) (a : Fin (p + 2)) :
    let M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
    HasFDerivAt (fun v => M.DrN n v M.η0 x (Pi.single a 1)) (M.D2rN (centD2N L x₀ h) n a u M.η0 x) u := by
  intro M
  set ω := WithLp.ofLp x.1
  set Z := M.toFoldCov.F n 0 M.toFoldCov.η0 x.1
  set θ₀ := WithLp.ofLp M.ϑ0
  obtain ⟨s', K, hs', hK0, hKb⟩ := abs_centD2_le_U hK hF hU hx₀ hLS
  set s2 := min (M.s n) s'
  have hs2 : (d : ℝ) < s2 := lt_min (M.s_gt n) hs'
  have hmono : ∀ (t : ℝ), s2 ≤ t → ∀ ξ : Fin d → ℝ, (1 + ‖ξ‖) ^ (-t) ≤ (1 + ‖ξ‖) ^ (-s2) := fun t ht ξ =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (by linarith)
  set c := 1 + 2 * |Real.log (1 / h n)|
  set B' := max (M.B n) (K * c ^ 2)
  have hB' : 0 ≤ B' := (M.B_nonneg n).trans (le_max_left _ _)
  let Θc : Set ((Fin (p + 2) → ℝ) × Unit) := {q | WithLp.toLp 2 q.1 ∈ M.Θ' n}
  have hS : IsOpen {t | (t, ()) ∈ Θc} := (M.isOpen n).preimage (PiLp.continuous_toLp 2 _)
  have hG : ∀ q ∈ Θc, ∀ ξ, HasFDerivAt (fun t => M.dθ n (WithLp.toLp 2 (t, q.2).1) a ξ)
      (∑ b, centD2N L x₀ h n (WithLp.toLp 2 q.1) a b ξ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) b) q.1 := fun q hq ξ =>
    hasFDerivAt_centD hF.smooth hU x₀.2.2 (h n) (v := WithLp.toLp 2 q.1) hq a ξ
  have hb : ∀ q ∈ Θc, ∀ ξ, |M.dθ n (WithLp.toLp 2 q.1) a ξ| ≤ B' * (1 + ‖ξ‖) ^ (-s2) ∧
      ∀ b, |centD2N L x₀ h n (WithLp.toLp 2 q.1) a b ξ| ≤ B' * (1 + ‖ξ‖) ^ (-s2) := fun q hq ξ =>
    ⟨(M.dhi n _ hq a ξ).trans (mul_le_mul (le_max_left _ _) (hmono _ (min_le_left _ _) ξ) (by positivity) hB'),
      fun b => (hKb (h n) _ hq a b ξ).trans (mul_le_mul (le_max_right _ _) (hmono _ (min_le_right _ _) ξ)
        (by positivity) hB')⟩
  have hu' : (p3Loc θ₀ (M.Δ n) u, ()) ∈ Θc := by
    show _ ∈ M.Θ' n; rw [← M.pt_toLp_eq]; exact hu
  have core := ((hasFDerivAt_foldSum_loc (G := fun q => M.dθ n (WithLp.toLp 2 q.1) a)
    (G1 := fun q b => centD2N L x₀ h n (WithLp.toLp 2 q.1) a b) hs2 (M.hh n) hB' hS hG hb
    θ₀ (M.Δ n) u hu' ω).mul_const Z⁻¹).const_mul (M.Δ n a)
  have hnhds := (M.isOpen_locSet n).mem_nhds hu
  refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
    (clm_ext_single fun b => ?_)
  · show M.DrN n v M.η0 x (Pi.single a 1) = _
    rw [P3FoldModelN.DrN_single, M.ptS_of_mem hv]; unfold foldE; ring
  · change M.Δ n a * (Z⁻¹ * (∑ c, _ : (Fin (p + 2) → ℝ) →L[ℝ] ℝ) (Pi.single b 1)) =
      M.D2rN (centD2N L x₀ h) n a u M.η0 x (Pi.single b 1)
    rw [FinRep.sum_smul_proj_single, P3FoldModelN.D2rN_single, M.ptS_of_mem hu]
    unfold foldE; ring

/-- the measurability clause of (V2) for `centModelU`: `x ↦ ∂_ar_u(x)` is measurable for every `u`. -/
lemma centModelU_DrN_measurable (n : ℕ) (u : Fin (p + 2) → ℝ) (a : Fin (p + 2)) :
    Measurable (fun x : E × Fin 2 =>
      (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).DrN n u η0 x (Pi.single a 1)) := by
  set M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
  simp_rw [P3FoldModelN.DrN_single]
  have hv : cent x₀.2.2 (h n) (M.ptS n (WithLp.toLp 2 u)) ∈ U := M.ptS_mem n _
  have hg : Measurable (M.dθ n (M.ptS n (WithLp.toLp 2 u)) a) := by
    show Measurable fun ω => Real.exp (L (cent x₀.2.2 (h n) (M.ptS n (WithLp.toLp 2 u))) ω) *
      pd L (cent x₀.2.2 (h n) (M.ptS n (WithLp.toLp 2 u))) (centLin (h n) (EuclideanSpace.single a 1)) ω
    exact (hE.cont _ hv).measurable.mul (measurable_pd_of_mem hE hF hU hv _)
  exact (((P3FoldModelN.foldE_meas hg (M.h n)).comp measurable_fst).const_mul _).div
    ((M.F_zero_meas n).comp measurable_fst)

/-- **(P)-type ball clause for the shrunken `𝒰ₙ`**: if `Δₙ → 0` and `Δ_ββlog(1/h) → 0`, every closed ball lies
eventually in `𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`. -/
theorem centModelU_ball_sub (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (p + 2) → ℝ) T ⊆
      {u | (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
        (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).Θ' n ∧
        |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
        |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have heps : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  set κ := min (min ρ 1) (cmEps d x₀ / 2)
  have hκ : 0 < κ := lt_min (lt_min hρ one_pos) (by linarith)
  have hκρ : κ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hκε : κ ≤ cmEps d x₀ / 2 := min_le_right _ _
  set T' := max T 0
  set S : ℕ → ℝ := fun n => ∑ a, |Δ n a| + |Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)|
  have hS : Tendsto S atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a, |Δ n a|) atTop (𝓝 (∑ _a : Fin (p + 2), |(0 : ℝ)|)) :=
      tendsto_finsetSum _ fun a _ => (hΔ0 a).abs
    have := h1.add hΔlog.abs
    simp only [abs_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  have hpos : 0 < κ / (3 * (T' + 1)) := div_pos hκ (by positivity)
  filter_upwards [hS.eventually (gt_mem_nhds hpos)] with n hn u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hT' : 0 ≤ T' := le_max_right _ _
  have hua : ∀ a, |u a| ≤ T' := fun a => ((norm_le_pi_norm u a).trans hu).trans (le_max_left _ _)
  have hS0 : ∀ a, |Δ n a| ≤ S n := fun a => by
    have := Finset.single_le_sum (f := fun a => |Δ n a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    simp only [S]; linarith [abs_nonneg (Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n))]
  have hSl : |Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)| ≤ S n := by
    simp only [S]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (Δ n a)]
  have hST : S n * T' < κ / 3 := by
    have h1 : S n * T' ≤ S n * (T' + 1) := by
      have : 0 ≤ S n := (abs_nonneg _).trans (hS0 0)
      nlinarith
    have h2 : S n * (T' + 1) < κ / 3 := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 3 * (T' + 1))).1 hn
      linarith
    linarith
  have hb : ∀ a, |Δ n a * u a| < κ / 3 := fun a => by
    rw [abs_mul]
    have := mul_le_mul (hS0 a) (hua a) (abs_nonneg _) ((abs_nonneg _).trans (hS0 a))
    linarith
  have hbl : |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) * Real.log (1 / h n)| < κ / 3 := by
    rw [mul_right_comm, abs_mul]
    have := mul_le_mul hSl (hua (Fin.succ (Fin.last p))) (abs_nonneg _) ((abs_nonneg _).trans hSl)
    linarith
  have hlog0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ (hh n)]; linarith [hh1 n])
  refine ⟨?_, by linarith [hb (Fin.succ (Fin.last p))], ?_⟩
  · set M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
    set y := cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 u))
    have hpt : ∀ i, WithLp.ofLp (M.pt n (WithLp.toLp 2 u)) i =
        WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) i + Δ n i * u i := fun i => rfl
    have j0 : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) 0 = x₀.1 := by simp [ofJet]
    have jθ : ∀ j, WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.castSucc j)) = x₀.2.1 j := fun j => by
      simp [ofJet]
    have jβ : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) = x₀.2.2 := by simp [ofJet]
    have e1 : y.1 - x₀.1 = Δ n 0 * u 0 +
        2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n) := by
      simp only [y, cent, jetOf, hpt, j0, jβ]; ring
    have e2 : ∀ j, y.2.1 j - x₀.2.1 j = Δ n (Fin.succ (Fin.castSucc j)) * u (Fin.succ (Fin.castSucc j)) := fun j => by
      simp only [y, cent, jetOf, hpt, jθ]; ring
    have e3 : y.2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
      simp only [y, cent, jetOf, hpt, jβ]; ring
    have hd : dist y x₀ < κ := by
      refine dist_lt_of_abs_sub hκ ?_ (fun j => ?_) ?_
      · rw [e1]
        have h1 := hb 0
        have h2 : |2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n)| < 2 * (κ / 3) := by
          rw [mul_assoc, abs_mul, abs_two]; linarith
        have := abs_add_le (Δ n 0 * u 0) (2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n))
        linarith
      · rw [e2]; linarith [hb (Fin.succ (Fin.castSucc j))]
      · rw [e3]; linarith [hb (Fin.succ (Fin.last p))]
    exact hball (hd.trans_le hκρ)
  · rw [← abs_of_nonneg hlog0, ← abs_mul]; linarith

/-- **(V2) of `lem:pc-local`, E–G case, for `centModel`** (`L2PcLocalSymbEnv`): with envelopes `M^h_a = centEnv`,
on `𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`, for any `C_s`, `ρ`, when `Δₙ → 0` and
`Δ_ββlog(1/h) → 0`. -/
theorem centModelU_l2PcLocalSymbEnv (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔlog : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n)) atTop (𝓝 0)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (Cs : ℝ) (ρ : ℕ → E × Fin 2 → ℝ),
      P3FoldCov.L2PcLocalSymbEnv
        ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).l2Rep
          (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).DrN
          ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h))
          (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) ρ)
        Δ (fun n a ω => centEnv γ (h n) a ω) Cb
        (fun n => {u | (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
          (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) := by
  obtain ⟨Cb, hCb, hR⟩ := centModelU_ratio_bounds_K hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm 1 zero_le_one
  refine ⟨Cb, hCb, fun Cs ρ => ⟨fun T => centModelU_ball_sub hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
    hΔ0 hΔlog T, fun n a u => (centModelU_DrN_measurable hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
      n u a).aestronglyMeasurable, Eventually.of_forall fun n u hu x => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hR n u hu.1 hu.2.1 hu.2.2 x
  exact ⟨centModelU_r_hasFDerivAt hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm _ _ ρ n u hu.1 x,
    fun a => centModelU_DrN_hasFDerivAt hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm n u hu.1 x a,
    h1, h2⟩

/-- **`centModel_localM` with any representation constant `C_s ≥ max(C_b,1)`**. -/
theorem centModelU_localM_Cs {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, max Cb 1 ≤ Cs → ∀ ρ : ℕ → E × Fin 2 → ℝ,
      ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).l2Rep
          (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).DrN
          ((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h))
          (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
          ρ).LocalM := by
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  obtain ⟨Cb, hCb, hS⟩ := centModelU_l2PcLocalSymbEnv hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
    (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES)
  refine ⟨Cb, hCb, fun Cs hCs ρ => ?_⟩
  set M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  exact M.l2Rep_localM_env hf0 hc (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hA (fun η => (hg η).1) (fun η => (hg η).2.2) hCb hCs hΔ0
    (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
    (hS Cs ρ)

end centLocalU

end MLEJets.Bridge
