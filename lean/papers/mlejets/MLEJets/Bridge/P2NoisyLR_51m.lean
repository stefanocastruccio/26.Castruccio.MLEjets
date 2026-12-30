import MLEJets.Bridge.NlPbLocReg_51m
import MLEJets.NlEffInfo
import MLEJets.Bridge.P2NoisyMleEta
import MLEJets.Bridge.P2NoisyEig
import MLEJets.Bridge.P2NoisyEta

/-!
# `thm:part2`(a)(iii), (b) on locally regular designs

Paper: `supp/part2.tex` l.204–223 (`prop:nlregular`: "Propositions `prop:nlorders` and `prop:nlkl` hold for every design
satisfying Assumption `ass:nlregular`"). Every clause built on the jet lower bound (`noisy_hinfo`,
`rawInfo_jet_lower`) is restated with the quasi-uniform fill condition replaced by `ass:nlregular` on a compact `K₁` with
nonempty interior (`NlRegularAt`, radii `r_n → 0` with `r_n ≤ n^{-1/d+o(1)}`, the paper's conditions on `m`); names
`…_LR`. The proofs are those of the originals with `noisy_hinfo_locreg`, `noisy_nlPbInputs_locreg` (Construction 4)
in place of the quasi-uniform lemmas (generated, a working file). Extra
(non-paper) input: distinct locations (`hx`).

No `sorry`, no `axiom`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreFamily
variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- **`prop:nlorders` on the noisy model, quasi-uniform designs, `v`-form**: `vᵀIₙv ≥ c∑_j v_j²J^ε_{n,j}` on the jet
span (`nlorders_lower` with `noisy_nlPbInputs`). -/
theorem rawInfo_jet_lower_LR (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) ≤
        v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  obtain ⟨Cg, hCg⟩ := hgrad
  have henv := envSys_pow_of_grad (s := fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) hdiff P.Cℓ_nonneg
    (fun b ω => P.Dℓ_le_wP b ω) hCg (fun b => ⟨P.γ_nonneg b, by linarith [hγd b]⟩)
  obtain ⟨b2, Sf, τ, hin⟩ := P.noisy_nlPbInputs_locreg K x σ0sq hσ hd hγd hslow henv hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL
  exact nlorders_lower hin

end P1ScoreFamily
end MLEJets.Bridge
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge.P1ScoreFamily
open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(a)(iii), the other coordinates and the noise variance estimated, order form, designs without
large gaps**: under the hypotheses of `rawInfo_jet_lower` (`ass:nlnondeg`, `log f` slowly varying, fill distance
`≤ C_hK_n^{-1/d}`, `2γ_j ≤ d`) and locations in a bounded `D`, there is `c > 0` such that eventually, for every jet
coordinate `j`, the efficient information about `θ_j` with all other jet coordinates and `σ_ε²` unknown is as large
as the model allows: `cJ^ε_{n,j} ≤ I^eff_{n,j} = inf_{w_j=1} wᵀIₙw`. At the boundary order `J^ε_{n,J} ≍ log n`. -/
theorem noisy_effInfo_lower_LR (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty)
    (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set e : Fin (q + 1) := Fin.last q
  set I := P.rawInfo K x σ0sq
  obtain ⟨c, hc, hlow⟩ := P.rawInfo_jet_lower_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL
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

end MLEJets.Bridge.P1ScoreFamily
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge.P1ScoreFamily
open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(a)(iii) at the boundary order, other coordinates and noise variance estimated, designs without
large gaps, `log` form**: there is `c > 0` such that eventually, for every jet coordinate `J` of the boundary order
(`2γ_J = d`), `c log Kₙ ≤ I^eff_{n,J}`. -/
theorem noisy_effInfo_boundary_log_LR (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty)
    (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
      c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J) := by
  obtain ⟨c, hc, h⟩ := P.noisy_effInfo_lower_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL
  have hd0 : 0 < d := hd
  have hsP : 0 < P.s⁻¹ := inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt)
  refine ⟨c * (cLogCrit d * P.s⁻¹), mul_pos hc (mul_pos (cLogCrit_pos hd0) hsP), ?_⟩
  filter_upwards [h, hK.eventually_ge_atTop 1] with n hn hK1 J hγJ
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (P.Jε_ge_log K hd0 J hγJ n hK1) hc.le).trans
    (hn J))

end MLEJets.Bridge.P1ScoreFamily
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open GaussianLean.L2Noisy GaussianLean.L2Compression MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper
open scoped ENNReal Matrix.Norms.L2Operator
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreFamily
section Rebase
variable {q' : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q' N d)
variable {η : N} (hη : η ∈ P.H')
end Rebase
section Noisy
variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- **`thm:part2`(b), one-step part, at every `η ∈ H'`, on quasi-uniform designs, from the paper's assumptions**
(those of `noisy_lamMinimax_paper`) with the natural norming `Δ = diag(Iₙ)^{-1/2}` of the truth, plus: `log f` is
`C²` in `θ` at `η` (`hD2c`), `Γₙ(η)` has eigenvalues in `[c,C]` (field (F4)), a pilot `O_P(1)` under `P_{ϑ₀,η}` and
an admissible `Î`. -/
theorem noisy_onestep_eta_paper_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U)
    (hEig : EigBdd fun n =>
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n η)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => Ihat n ω i j -
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) η i j)) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖oneStepEst X.sc Ihat T η n ω - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (oneStepEst X.sc Ihat T η) η := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL)
  exact P.noisy_onestep_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hη hD2c hEig hT hadm

end Noisy
end P1ScoreFamily
end MLEJets.Bridge
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open GaussianLean.L2Noisy GaussianLean.L2Compression MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper
open scoped ENNReal Matrix.Norms.L2Operator
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreFamily
section Rebase
variable {q' : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q' N d)
variable {η : N} (hη : η ∈ P.H')
end Rebase
section Noisy
variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- **`thm:part2`(b), the local asymptotic minimax bound at every nuisance value `η ∈ H'`, on quasi-uniform designs,
from the paper's assumptions** (the hypotheses of `noisy_lamMinimax_paper`): the experiment
`N(0, Σ[f_{θ₀+Δu,η}] + σ_ε²(u)I)` of the noisy data, with the norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, satisfies
`LamMinimaxAt` at every `η ∈ H'`: no estimator of the jet terms and the noise variance does better than the bound
of `thm:efficiency`, whatever the value of the nuisance. -/
theorem noisy_lamMinimax_eta_paper_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    ∀ η ∈ P.H', LamMinimaxAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η := by
  intro η hη
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL)
  exact P.noisy_lamMinimaxAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hη

end Noisy
end P1ScoreFamily
end MLEJets.Bridge
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreFamily
variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- **Field (F4) at every `η ∈ H'` on the noisy model** (`prop:nlorders` with `prop:nlnoise`): with the natural
norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the normed information `Γₙ(η)` has eigenvalues in a fixed `[c,C]` for
all large `n`. Hypotheses: those of `noisy_lamMinimax_paper` (the paper's conditions at the truth, quasi-uniform
designs), and the conditions of `ass:nlnondeg` (`SlowVar`, the score-symbol gradient bounds, `b_a(K)²`, the Gram
condition) at the true parameter `(ϑ₀,η)`. -/
theorem noisy_eigBdd_eta_LR (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2) :
    EigBdd fun n => (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set P' := P.rebase hη
  set C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  set I0 := P.rawInfo K x σ0sq
  set I1 := P'.rawInfo K x σ0sq
  set Δ := P.natΔ K x σ0sq
  have hJ : ∀ n j, P'.Jε K n j = P.Jε K n j := fun _ _ => rfl
  obtain ⟨c0, hc0, hlo0⟩ := P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL
  obtain ⟨c1, hc1, hlo1⟩ := P'.rawInfo_jet_lower_LR K x σ0sq hσ hd hγd hslowη hdiffη hgradη hblη hgrη hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL
  obtain ⟨Cu0, hCu0, hup0⟩ := P.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  obtain ⟨Cu1, hCu1, hup1⟩ := P'.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  have hee0 := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  have hee1 := P'.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  obtain ⟨Cx, hCx, hcr1⟩ := P'.rawInfo_cross_le K x σ0sq hσ hD hxD hK
  have hJpos : ∀ᶠ n in atTop, ∀ j, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < ((K n : ℕ) : ℝ) := hK.eventually_gt_atTop 0
  have hσ2 : 0 < 2 * σ0sq ^ 2 := by positivity
  -- `ν/2 ≤ I_εε ≤ 2ν`, `ν = Kₙ/(2σ⁴)`, at `η₀` and at `η`
  have hband : ∀ {f : ℕ → ℝ}, Tendsto (fun n => f n / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2))) atTop (𝓝 1) →
      ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 ≤ f n ∧
        f n ≤ 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := fun {f} hf => by
    filter_upwards [hf.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hKpos] with n hn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    obtain ⟨h1, h2⟩ := hn
    rw [lt_div_iff₀ hν] at h1
    rw [div_lt_iff₀ hν] at h2
    constructor <;> linarith
  have hb0 := hband hee0
  have hb1 := hband hee1
  have hpos0 : ∀ᶠ n in atTop, ∀ a, 0 < I0 n a a := by
    filter_upwards [hlo0, hJpos, hb0, hKpos] with n hl hJn hb hKn a
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact lt_of_lt_of_le (mul_pos hc0 (hJn j)) (hl j)
    · have : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
      exact lt_of_lt_of_le this hb.1
  have hΔsq : ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 = (I0 n a a)⁻¹ :=
    hpos0.mono fun n h a => P.natΔ_sq K x σ0sq (h a)
  have hΓ : ∀ n a b, C.covData.info n η a b = Δ n a * Δ n b * I1 n a b := fun n a b =>
    P.noisy_info_eta_eq K x σ0sq hσ hη n a b
  have hdiagΓ : ∀ᶠ n in atTop, ∀ a, C.covData.info n η a a = I1 n a a / I0 n a a := by
    filter_upwards [hΔsq] with n h a
    rw [hΓ, show Δ n a * Δ n a * I1 n a a = Δ n a ^ 2 * I1 n a a by ring, h a, inv_mul_eq_div]
  refine eigBdd_of_block (Fin.last q) (Eventually.of_forall fun n => CovData.info_posSemidef _ n η) ?_ ?_ ?_ ?_
  · -- bounded diagonal
    refine ⟨max (Cu1 / c0) 4, ?_⟩
    filter_upwards [hdiagΓ, hpos0, hlo0, hup1, hb0, hb1, hKpos] with n hd' hp hl hu hb hb' hKn a
    rw [hd' a, div_le_iff₀ (hp a)]
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · have h1 := hu j
      rw [hJ] at h1
      have h2 := hl j
      have : Cu1 * P.Jε K n j ≤ Cu1 / c0 * I0 n (Fin.castSucc j) (Fin.castSucc j) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith
      calc I1 n _ _ ≤ Cu1 / c0 * I0 n _ _ := h1.trans this
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _).le
    · calc I1 n (Fin.last q) (Fin.last q) ≤ 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := hb'.2
        _ ≤ 4 * I0 n (Fin.last q) (Fin.last q) := by linarith [hb.1]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _).le
  · -- the jet block
    refine ⟨c1 / Cu0, by positivity, ?_⟩
    filter_upwards [hlo1, hΔsq, hup0, hpos0] with n hl hsq hu hp v hv
    have hmat : C.covData.info n η = P2norm (Δ n) (I1 n) := by
      ext a b; rw [hΓ, P2norm_apply]; ring
    rw [hmat, P2norm_dot]
    refine le_trans ?_ (hl _ (by simp [hv]))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · simp only [Fin.lastCases_castSucc]
      rw [hJ, mul_pow, hsq]
      have hpj := hp (Fin.castSucc j)
      have h1 : 1 / Cu0 ≤ (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε K n j := by
        rw [inv_mul_eq_div, le_div_iff₀ hpj, div_mul_eq_mul_div, one_mul, div_le_iff₀ hCu0]
        linarith [hu j]
      have h2 : c1 / Cu0 * v (Fin.castSucc j) ^ 2 =
          c1 * (1 / Cu0 * v (Fin.castSucc j) ^ 2) := by ring
      rw [h2, show (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * v (Fin.castSucc j) ^ 2 * P.Jε K n j =
        (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε K n j * v (Fin.castSucc j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hc1.le
    · simp [hv]
  · -- the noise entry
    refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [hdiagΓ, hpos0, hb0, hb1] with n hd' hp hb hb'
    rw [hd' (Fin.last q), le_div_iff₀ (hp (Fin.last q))]
    linarith [hb.2, hb'.1]
  · -- the cross entries
    intro a ha
    obtain ⟨j, rfl⟩ : ∃ j, a = Fin.castSucc j := by
      rcases Fin.eq_castSucc_or_eq_last a with h | h
      · exact h
      · exact absurd h ha
    set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
    have hNd := H.Nd_div_K_tendsto hK
    set vB := (volume (ball (0 : E) 1)).toReal
    set B : ℕ → ℝ := fun n => 2 * Cx / c0 * (2 * σ0sq ^ 2) * vB * (H.Nd n / ((K n : ℕ) : ℝ))
    have hB : Tendsto B atTop (𝓝 0) := by
      have := hNd.const_mul (2 * Cx / c0 * (2 * σ0sq ^ 2) * vB)
      rw [mul_zero] at this
      exact this
    have hV : ∀ n, volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) = H.Nd n * vB := fun n => by
      rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp only [H, P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp]
      rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
      rfl
    have hsq : ∀ᶠ n in atTop, C.covData.info n η (Fin.castSucc j) (Fin.last q) ^ 2 ≤ B n := by
      filter_upwards [hΔsq, hcr1 j, hlo0, hb0, hpos0, hJpos, hKpos] with n hs hc hl hb hp hJn hKn
      have hI0j := hl j
      have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
      rw [hJ, show P'.s = P.s from rfl, hV] at hc
      have hNd0 : 0 ≤ H.Nd n := by simp only [H, P2CovData.P2NlMassHyp.Nd]; positivity
      have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
      calc C.covData.info n η (Fin.castSucc j) (Fin.last q) ^ 2
          = I1 n (Fin.castSucc j) (Fin.last q) ^ 2 / (I0 n (Fin.castSucc j) (Fin.castSucc j) * I0 n (Fin.last q) (Fin.last q)) := by
            rw [hΓ, mul_pow, mul_pow, hs, hs]; field_simp
        _ ≤ Cx * (H.Nd n * vB * P.Jε K n j) /
            (c0 * P.Jε K n j * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2)) :=
            div_le_div₀ (mul_nonneg hCx (mul_nonneg (mul_nonneg hNd0 hvB) (hJn j).le)) hc
              (mul_pos (mul_pos hc0 (hJn j)) hν) (mul_le_mul hI0j hb.1 hν.le (hp _).le)
        _ = B n := by
          simp only [B]
          have := hJn j
          field_simp
    have hsq' : Tendsto (fun n => Real.sqrt (B n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hB
      rw [Real.sqrt_zero] at this
      exact this
    exact squeeze_zero_norm' (hsq.mono fun n h => by rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt h) hsq'

end P1ScoreFamily
end MLEJets.Bridge
end

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal
variable {q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P1ScoreFamily
variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- **`thm:part2`(b), one-step part, at every `η ∈ H'`, on quasi-uniform designs, with field (F4) derived**
(`noisy_onestep_eta_paper` + `noisy_eigBdd_eta`): under the paper's conditions at the truth (those of
`noisy_lamMinimax_paper`) and the conditions of `ass:nlnondeg` at the true parameter `(ϑ₀,η)`, with `log f` `C²` in
`θ` at `η`, a pilot `O_P(1)` and an admissible `Î` under `P_{ϑ₀,η}`, the one-step estimator with the natural norming of
the truth satisfies `T₁ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` and attains the bound at `η`. -/
theorem noisy_onestep_eta_paper'_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => Ihat n ω i j -
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) η i j)) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖oneStepEst X.sc Ihat T η n ω - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (oneStepEst X.sc Ihat T η) η :=
  P.noisy_onestep_eta_paper_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL hD hxD hη hD2c
    (P.noisy_eigBdd_eta_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL hD hxD hη
      hslowη hdiffη hgradη hblη hgrη) hT hadm

end P1ScoreFamily
end MLEJets.Bridge
end

namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix ProbabilityTheory Set GaussianLean GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.HSAnalysis
open scoped ENNReal
set_option linter.unusedSectionVars false
section Generic
variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {X : Type*} [MeasurableSpace X]
end Generic
section Singleton
variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X) (𝒰 : ℕ → Set (Fin q → ℝ)) (η : N)
end Singleton
open GaussianLean.Skeleton Metric MLEJets.NlMass Module GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
set_option autoImplicit false
noncomputable section
namespace P1ScoreFamily
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
local notation "E" => EuclideanSpace ℝ (Fin d)
section Paper

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed, at every `η ∈ H'`, from the paper's conditions**
(those of `noisy_lamMinimax_paper` at the truth, the `ass:nlnondeg` conditions at `(ϑ₀,η)` as in
`noisy_eigBdd_eta`; for `η = η₀` they are the conditions at the truth): with the natural norming
`Δₙ = diag(Iₙ)^{-1/2}` of the truth and data from `P_{ϑ₀,η}` (the re-based family `P.rebase hη`, whose noisy
covariance is that of `P` with reference point `η`), every maximiser selection of the likelihood over `Uₙ × {η}`
satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`.
Remaining hypotheses besides the paper's: the parameter sets (`hUball`, `hhull`), `ass:identeps` at `η` (`hkl`) and
(F5) of `noisyRepM` (`h5`, named; see `noisy_mle_fixed`). -/
theorem noisy_mle_fixed_eta_paper_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {C₀ : ℝ} {d' : ℕ}
    (h5 : ((P.rebase hη).noisyRepM K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).HF5 C₀ d')
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η) U {η} S) :
    let X := ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL)
  have hEig := P.noisy_eigBdd_eta_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL hD hxD hη
    hslowη hdiffη hgradη hblη hgrη
  have hEig' : EigBdd fun n => ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq
      hσ).covData.info n (P.rebase hη).η0 := by
    simpa only [P.covData_rebase_info K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη, rebase_η0] using hEig
  exact (P.rebase hη).noisy_mle_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hUball hhull hkl hEig' h5 hS

end Paper
end P1ScoreFamily
end
end MLEJets.Bridge

namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {N : ℕ} {w : V → ℝ}
end General
section Vol
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
end Vol
namespace P1ScoreFamily
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
local notation "E" => EuclideanSpace ℝ (Fin d)
section Paper
open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed, at every `η ∈ H'`**, (F5) and the parameter set
discharged (data from `P_{ϑ₀,η}`, the `ass:nlnondeg` conditions at `(ϑ₀,η)` as in `noisy_eigBdd_eta`). The only
hypothesis beyond the paper's conditions is `hkl` (`ass:identeps` at `η`). -/
theorem noisy_mle_fixed_eta_paper'_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S) :
    let X := ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL)
  obtain ⟨C₀, h5⟩ := (P.rebase hη).noisyRepM_hF5 K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hd hD hxD
  exact P.noisy_mle_fixed_eta_paper_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL hD hxD hη
    hslowη hdiffη hgradη hblη hgrη
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl h5 hS

end Paper
end P1ScoreFamily
end
end MLEJets.Bridge

namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace CovData
variable {m : ℕ → ℕ} {q' : ℕ} {N : Type*}
end CovData
namespace P1ScoreFamily
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {H : Set (P2Vec r)}
section Paper
open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at `η ∈ H'`, under `P_{ϑ₀,η}`, with attainment**:
`noisy_mle_fixed_eta_paper'` restated for the original bridge (the likelihood ratio relative to the truth `η₀`, which
has the same maximizers), plus `AttainsAt` at `η`. -/
theorem noisy_mle_fixed_eta_paper''_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL)
  have hC := P.covData_rebase_eq K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have hS' : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S := by
    exact (CovData.maxSel_of_eq hC η _ _ S).2 hS
  have hexp := P.noisy_mle_fixed_eta_paper'_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL hD hxD
    hη hslowη hdiffη hgradη hblη hgrη hΘ hΘU hkl hS'
  have h1 := (CovData.convP_withη hC (fun n ω => (S n ω).1) η).1 hexp
  exact ⟨h1, P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hη h1⟩

end Paper
end P1ScoreFamily
end
end MLEJets.Bridge

namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace CovData
variable {m : ℕ → ℕ} {q' : ℕ} {N : Type*}
end CovData
namespace P1ScoreFamily
variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {H : Set (P2Vec r)}
section Paper
open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:part2`(b), joint maximum likelihood "whatever the value of the nuisance", from the paper's conditions**:
natural norming of the truth, the parameter set `noisyLocSet Θ`, `H ⊆ H'` compact convex, data from `P_{ϑ₀,η}` with
`η ∈ H`. Conclusion: `ϑ̂ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and attainment of the bound at `η`.
Named, all paper assumptions: the conditions of `ass:nlnondeg` at `(ϑ₀,η₀)` and at `(ϑ₀,η)`, `hJ` (`ass:score`(a)),
`hkl` (`ass:identeps` at the truth `(ϑ₀,η)`). -/
theorem noisy_mle_joint_eta_paper_LR (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} {K₁L : Set E} (hK₁c : IsCompact K₁L) (hK₁i : (interior K₁L).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (mL : ℕ) (hmdL : d ≤ mL)
    (hsmL : P.s < 2 * (mL : ℝ) + 2 + d) (hamL : closeExp d mL < 1 - d / P.s)
    (rL : ℕ → ℝ) (hrL : ∀ n, 0 < rL n) (hr0L : Tendsto rL atTop (𝓝 0))
    (hrateL : ∀ δ > 0, ∀ᶠ n in atTop, rL n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) {c₁L C₁L : ℝ} (hc₁L : 0 < c₁L)
    (hregL : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt mL (x n) ((K n : ℕ) : ℝ) (rL n) c₁L C₁L K₁L)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) (hH : H ⊆ P.H') {η : P2Vec r} (hηH : η ∈ H)
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η' ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤
        ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η')
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL)
  have hEig := P.noisy_eigBdd_eta_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK mL hmdL hsmL hamL rL hrL hr0L hrateL hc₁L hregL hD hxD (hH hηH)
    hslowη hdiffη hgradη hblη hgrη
  exact P.noisy_mle_joint_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hJ hHc hHv hηH hH
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig hS

end Paper
end P1ScoreFamily
end
end MLEJets.Bridge
