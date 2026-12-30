import MLEJets.Bridge.P2NoisyEig
import MLEJets.NlNoiseBoundary

/-!
# `thm:part2`(a)(iii), second sentence, order form: the other coordinates and the noise variance estimated

Paper: `sections/part2.tex`, `thm:part2`(a)(iii): "on designs without large gaps the information about every jet term
is as large as the model allows. At the boundary order this holds on a wider class of designs, also when the other
coordinates and the noise variance are estimated."

Here, on designs without large gaps (the quasi-uniform designs of `rawInfo_jet_lower`), the **efficient** information
about every jet term `θ_j` (every other jet coordinate and `σ_ε²` unknown, `P2effInfo`) is as large as the model
allows: `I^eff_{n,j} ≥ cJ^ε_{n,j}`. Route (the proof of `prop:nlboundary`, *`σ_ε²` unknown*, at the level of orders):
`rawInfo_jet_lower` (jet span), `rawInfo_cross_le` and `rawInfo_ee_tendsto` (`prop:nlnoise`), the Cauchy–Schwarz step
`P2_nlbdry_cross`, and the Schur step `P2_schur` with `quad_split_coord`.

* `rawInfo_transpose`: `Iₙ` is symmetric;
* `ballVol_div_K_tendsto`: `|B_{N_n}|/Kₙ → 0`;
* **`noisy_effInfo_lower`**: `∃ c > 0`, eventually, for every `j`, `cJ^ε_{n,j} ≤ I^eff_{n,j}`.
* `Jε_ge_log`: at the boundary order `2γ_J = d`, `J^ε_{n,J} ≥ c_d s⁻¹ log Kₙ` (`log_le_bSqP_crit`);
* **`noisy_effInfo_boundary_log`**: at the boundary order, `I^eff_{n,J} ≥ c log Kₙ` (other coordinates and `σ_ε²`
  estimated).

Not covered: the sharp boundary constant on the wider class of designs (`ass:design`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Iₙ` is symmetric. -/
lemma rawInfo_transpose (n : ℕ) : (P.rawInfo K x σ0sq n)ᵀ = P.rawInfo K x σ0sq n := by
  have key : ∀ X Y Z : Matrix (Fin (K n)) (Fin (K n)) ℝ, (Z * X * Z * Y).trace = (Z * Y * Z * X).trace := by
    intro X Y Z
    rw [Matrix.mul_assoc (Z * X) Z Y, Matrix.mul_assoc (Z * Y) Z X, trace_mul_comm (Z * X)]
  ext a b
  rw [transpose_apply]
  unfold rawInfo
  rw [of_apply, of_apply, key]

/-- The weights `b_a = J^ε_{n,a}` on the jet coordinates, `0` on the noise coordinate. -/
def jetW (n : ℕ) (a : Fin (q + 1)) : ℝ := Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a

lemma jetW_nonneg (n : ℕ) (a : Fin (q + 1)) : 0 ≤ P.jetW K n a := by
  refine Fin.lastCases ?_ (fun j => ?_) a
  · simp [jetW]
  · simp only [jetW, Fin.lastCases_castSucc]; exact ENNReal.toReal_nonneg

/-- `|B_{N_n}|/Kₙ → 0`, `N_n = Kₙ^{1/(2β)}`. -/
theorem ballVol_div_K_tendsto [Nontrivial E] (hσ : 0 < σ0sq) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    Tendsto (fun n => volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) / ((K n : ℕ) : ℝ)) atTop (𝓝 0) := by
  set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
  have hNd := H.Nd_div_K_tendsto hK
  set vB := (volume (ball (0 : E) 1)).toReal
  have hV : ∀ n, volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) = H.Nd n * vB := fun n => by
    rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [H, P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp]
    rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
    rfl
  have := hNd.mul_const vB
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  rw [hV]
  show H.Nd n / ((K n : ℕ) : ℝ) * vB = H.Nd n * vB / ((K n : ℕ) : ℝ)
  ring

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(a)(iii), the other coordinates and the noise variance estimated, order form, designs without
large gaps**: under the hypotheses of `rawInfo_jet_lower` (`ass:nlnondeg`, `log f` slowly varying, fill distance
`≤ C_hK_n^{-1/d}`, `2γ_j ≤ d`) and locations in a bounded `D`, there is `c > 0` such that eventually, for every jet
coordinate `j`, the efficient information about `θ_j` with all other jet coordinates and `σ_ε²` unknown is as large
as the model allows: `cJ^ε_{n,j} ≤ I^eff_{n,j} = inf_{w_j=1} wᵀIₙw`. At the boundary order `J^ε_{n,J} ≍ log n`. -/
theorem noisy_effInfo_lower (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hDi : (interior D).Nonempty)
    (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set e : Fin (q + 1) := Fin.last q
  set I := P.rawInfo K x σ0sq
  obtain ⟨c, hc, hlow⟩ := P.rawInfo_jet_lower K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill
  obtain ⟨Cx, hCx, hcr⟩ := P.rawInfo_cross_le K x σ0sq hσ hD hxD hK
  have hee := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < ((K n : ℕ) : ℝ) := hK.eventually_gt_atTop 0
  have hJpos : ∀ᶠ n in atTop, ∀ j, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  set vol : ℕ → ℝ := fun n => volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹))
  have hvol0 : ∀ n, 0 ≤ vol n := fun n => measureReal_nonneg
  set bb : ℕ → Fin (q + 1) → ℝ := fun n a => P.jetW K n a
  set α : ℕ → Fin (q + 1) → ℝ := fun n a => Real.sqrt (Cx * (vol n * bb n a))
  have hcast : ∀ a : Fin (q + 1), a ≠ e → ∃ j : Fin q, a = Fin.castSucc j := fun a ha =>
    ⟨a.castPred ha, (Fin.castSucc_castPred a ha).symm⟩
  have hα : ∀ᶠ n in atTop, ∀ a, a ≠ e → |I n a e| ≤ α n a := by
    filter_upwards [eventually_all.2 hcr] with n hn a ha
    obtain ⟨j, rfl⟩ := hcast a ha
    refine Real.abs_le_sqrt ?_
    simp only [bb, jetW, Fin.lastCases_castSucc]
    exact hn j
  have hbb : ∀ᶠ n in atTop, ∀ a, a ≠ e → 0 < bb n a := by
    filter_upwards [hJpos] with n hn a ha
    obtain ⟨j, rfl⟩ := hcast a ha
    simp only [bb, jetW, Fin.lastCases_castSucc]
    exact hn j
  have hlow' : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v e = 0 →
      c * ∑ a ∈ Finset.univ.erase e, v a ^ 2 * bb n a ≤ v ⬝ᵥ (I n *ᵥ v) := by
    filter_upwards [hlow] with n hn v hv
    rw [Finset.sum_erase _ (by simp [bb, jetW, e])]
    exact hn v hv
  have hee' : ∀ᶠ n in atTop, 0 < ((K n : ℕ) : ℝ) ∧ 1 / (4 * σ0sq ^ 2) * ((K n : ℕ) : ℝ) ≤ I n e e := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hKpos] with n hn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hν] at hn
    refine ⟨hKn, ?_⟩
    have : 1 / (4 * σ0sq ^ 2) * ((K n : ℕ) : ℝ) = 1 / 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := by
      field_simp; ring
    simp only [I, e]; linarith
  have hrate : Tendsto (fun n => (∑ a ∈ Finset.univ.erase e, α n a ^ 2 / bb n a) / ((K n : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hv := (P.ballVol_div_K_tendsto K x σ0sq hσ hD hxD hK).const_mul ((q + 1 : ℝ) * Cx)
    rw [mul_zero] at hv
    refine squeeze_zero' ?_ ?_ hv
    · filter_upwards [hKpos] with n hKn
      exact div_nonneg (Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (P.jetW_nonneg K n a))
        hKn.le
    · filter_upwards [hKpos, hbb] with n hKn hbn
      have hterm : ∀ a ∈ Finset.univ.erase e, α n a ^ 2 / bb n a ≤ Cx * vol n := fun a ha => by
        have hb := hbn a (Finset.ne_of_mem_erase ha)
        simp only [α]
        rw [Real.sq_sqrt (by have := P.jetW_nonneg K n a; positivity), div_le_iff₀ hb]
        exact le_of_eq (by ring)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : ((Finset.univ.erase e).card : ℝ) ≤ q + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      have hCv : 0 ≤ Cx * vol n := mul_nonneg hCx (hvol0 n)
      calc _ ≤ ((q + 1 : ℝ) * (Cx * vol n)) / ((K n : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_right hcard hCv)) hKn.le
        _ = (q + 1 : ℝ) * Cx * (vol n / ((K n : ℕ) : ℝ)) := by ring
  obtain ⟨δ, hδ, hcross⟩ := P2_nlbdry_cross (I := I) e α bb (fun n => ((K n : ℕ) : ℝ)) hc
    (show (0 : ℝ) < 1 / (4 * σ0sq ^ 2) by positivity) hα hbb hlow' hee' hrate
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hlow, hcross, hee', hδ.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with
    n hln hcr' hen hδn j
  have hIe : 0 < I n e e := lt_of_lt_of_le (by have := hen.1; positivity) hen.2
  have hJe : Fin.castSucc j ≠ e := Fin.castSucc_ne_last j
  have hsym := P.rawInfo_transpose K x σ0sq n
  have hlowW : ∀ w : {w : Fin (q + 1) → ℝ // w (Fin.castSucc j) = 1},
      c / 2 * P.Jε K n j ≤ w.1 ⬝ᵥ (I n *ᵥ w.1) := by
    rintro ⟨w, hw⟩
    set v := Function.update w e 0
    have hve : v e = 0 := by simp [v]
    have hvJ : v (Fin.castSucc j) = 1 := by simp [v, Function.update_of_ne hJe, hw]
    have hsplit := GaussianLean.quad_split_coord hsym w e
    have hQv := hln v hve
    have hJle : P.Jε K n j ≤ ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) := by
      have h1 := Finset.single_le_sum (f := fun a => v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ))
        (fun a _ => mul_nonneg (sq_nonneg _) (P.jetW_nonneg K n a)) (Finset.mem_univ (Fin.castSucc j))
      simpa [hvJ] using h1
    have hQ : c * P.Jε K n j ≤ v ⬝ᵥ (I n *ᵥ v) := (mul_le_mul_of_nonneg_left hJle hc.le).trans hQv
    have hQ0 : 0 ≤ v ⬝ᵥ (I n *ᵥ v) :=
      (mul_nonneg hc.le (Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (P.jetW_nonneg K n a))).trans hQv
    have hsch := P2_schur (v ⬝ᵥ (I n *ᵥ v)) (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) (I n e e) (w e) hIe
    have hc2 := hcr' v hve
    have hsub : (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 / I n e e ≤ 1 / 2 * (v ⬝ᵥ (I n *ᵥ v)) := by
      rw [div_le_iff₀ hIe]
      calc _ ≤ δ n * (v ⬝ᵥ (I n *ᵥ v)) * I n e e := hc2
        _ ≤ 1 / 2 * (v ⬝ᵥ (I n *ᵥ v)) * I n e e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδn hQ0) hIe.le
    show c / 2 * P.Jε K n j ≤ w ⬝ᵥ (I n *ᵥ w)
    rw [hsplit]
    nlinarith
  have : Nonempty {w : Fin (q + 1) → ℝ // w (Fin.castSucc j) = 1} := ⟨⟨Pi.single (Fin.castSucc j) 1, by simp⟩⟩
  exact le_ciInf hlowW

/-- **At the boundary order the model allows `log n`**: for `2γ_J = d` and `Kₙ ≥ 1`,
`c_d s⁻¹ log Kₙ ≤ J^ε_{n,J}` (`c_d = cLogCrit d`). -/
lemma Jε_ge_log (hd : 0 < d) (J : Fin q) (hγJ : 2 * P.γ J = d) (n : ℕ) (hK1 : 1 ≤ ((K n : ℕ) : ℝ)) :
    cLogCrit d * (P.s⁻¹ * Real.log ((K n : ℕ) : ℝ)) ≤ P.Jε K n J := by
  set R := ((K n : ℕ) : ℝ) ^ P.s⁻¹
  have hsP : 0 < P.s⁻¹ := inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt)
  have hR1 : 1 ≤ R := Real.one_le_rpow hK1 hsP.le
  have hlog : Real.log R = P.s⁻¹ * Real.log ((K n : ℕ) : ℝ) := Real.log_rpow (by linarith) _
  have h1 := log_le_bSqP_crit (d := d) hd hR1
  rw [hlog] at h1
  refine h1.trans ?_
  have hnn : ∀ ω : E, 0 ≤ (1 + ‖ω‖) ^ (-(2 * P.γ J)) := fun ω => by positivity
  have hint : IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ J))) (closedBall 0 R) :=
    ((continuous_const.add continuous_norm).rpow_const fun ω =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne').continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hJ : P.Jε K n J = ∫ ω in closedBall (0 : E) R, (1 + ‖ω‖) ^ (-(2 * P.γ J)) := by
    simp only [Jε]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.aestronglyMeasurable]
  have hγ : (d : ℝ) / 2 = P.γ J := by linarith
  rw [hJ, hγ, bSqP_eq]
  exact setIntegral_mono_set hint (Eventually.of_forall hnn) (Eventually.of_forall fun ω hω => by
    simp only [closedAnnulus, mem_ofPred_eq] at hω
    rw [mem_closedBall, dist_zero_right]; exact hω.2)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(a)(iii) at the boundary order, other coordinates and noise variance estimated, designs without
large gaps, `log` form**: there is `c > 0` such that eventually, for every jet coordinate `J` of the boundary order
(`2γ_J = d`), `c log Kₙ ≤ I^eff_{n,J}`. -/
theorem noisy_effInfo_boundary_log (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hDi : (interior D).Nonempty)
    (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
      c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J) := by
  obtain ⟨c, hc, h⟩ := P.noisy_effInfo_lower K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hx hK hfill
  have hd0 : 0 < d := hd
  have hsP : 0 < P.s⁻¹ := inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt)
  refine ⟨c * (cLogCrit d * P.s⁻¹), mul_pos hc (mul_pos (cLogCrit_pos hd0) hsP), ?_⟩
  filter_upwards [h, hK.eventually_ge_atTop 1] with n hn hK1 J hγJ
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (P.Jε_ge_log K hd0 J hγJ n hK1) hc.le).trans
    (hn J))

end MLEJets.Bridge.P1ScoreFamily
