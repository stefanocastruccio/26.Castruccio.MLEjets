import MLEJets.NlEffDesignRate
import MLEJets.NlSharpDesign

/-!
# `prop:nlboundary` with `σ_ε²` unknown on `ass:design` designs: the sharp constant of `thm:part2`(a)(iii)

Paper: `supp/part2.tex`, Proposition `prop:nlboundary` and its proof (*`σ_ε²` unknown*);
`sections/part2.tex`, `thm:part2`(a)(iii), second sentence.

**`noisy_effInfo_sharp_design`**: under `ass:nlnondeg` at `η₀` (`NlNondegAt`), `2γ_J = d`, `2γ_a < d` (`a ≠ J`),
`|ω|^ds_J² → A > 0`, `D` bounded with `|∂D| = 0`, `|D̄| > 0`, and `n` distinct points in `D` with `ass:design`,
the efficient information about `θ_J` with all other jet coordinates and `σ_ε²` estimated satisfies
`I^eff_{n,J}/log n → κ_Jd/(2β)`, `κ_J = |D̄|A|S^{d-1}|/(2d(2π)^d)`.

Proof: the `σ_ε²`-known limit (`noisy_jet_sharp_design`), the Schur step `wᵀIₙw ≥ vᵀIₙv − (vᵀI_{·ε})²/I_{εε}`
(`quad_split_coord`, `P2_schur`) and the cross step `P2_nlbdry_cross`, with `vᵀIₙv ≥ cB(v)` at `K' = h^{-d/(2β)}`
(`noisy_jet_lower_B_design`), `I²_{aε} ≤ C|B_{N_n}|J^ε_{n,a}` (`rawInfo_cross_le`), `I_{εε} ~ n/(2σ⁴)`,
and the rate `J^ε_{n,a}/b_a(K')² ≤ C max(N_n/K',1)^d` (`Jε_le_tail`, `bSqP_ge_pow_all`, `rate_aux`).
The upper bound is `I^eff ≤ I_{JJ}` and `noisy_info_JJ_upper`.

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

/-- `∑_{a ≠ last} g a = ∑_j g(castSucc j)`. -/
lemma sum_erase_last {q : ℕ} (g : Fin (q + 1) → ℝ) :
    ∑ a ∈ Finset.univ.erase (Fin.last q), g a = ∑ j : Fin q, g j.castSucc := by
  have h1 := Finset.sum_erase_add Finset.univ g (Finset.mem_univ (Fin.last q))
  have h2 := Fin.sum_univ_castSucc g
  linarith

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(a)(iii) at the boundary order on `ass:design` designs, the other coordinates and `σ_ε²` estimated**
(`prop:nlboundary`): `I^eff_{n,J}/log n → κ_Jd/(2β)`. -/
theorem noisy_effInfo_sharp_design (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) (J : Fin q) (hγJ : 2 * P.γ J = d) (hγa : ∀ a, a ≠ J → 2 * P.γ a < d) {A : ℝ}
    (hA : 0 < A) (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ →
      |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η)
    (hx : ∀ n, Function.Injective (x n)) {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, x n j ∈ D)
    (hdes : AssDesign D x) :
    Tendsto (fun n : ℕ => P2effInfo (P.rawInfo K x σ0sq n) J.castSucc / Real.log n) atTop
      (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hs0 : 0 < P.s := by have := P.s_gt; linarith
  have hB := P.boundaryScoreAss_of_nlNondegAt hd0 J hnd hγJ hγa hlim
  obtain ⟨hslow, hdiff, hgrad, hbl, hgr⟩ := hnd
  obtain ⟨Cg, hCg⟩ := hgrad
  have henv := envSys_pow_of_grad hdiff P.Cℓ_nonneg (fun a ω => P.Dℓ_le_wP a ω) hCg
    (fun a => ⟨P.γ_nonneg a, by linarith [hγd a]⟩)
  -- `D°` is nonempty (a taper with `∫χ² > 0` lives in it)
  have hDi : (interior D).Nonempty := by
    obtain ⟨χ, -, hts, -, hint⟩ := TaperChristoffel.exists_taper_interior hD hfr (half_pos hvol)
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ y, χ y = 0 := fun y => by
      by_contra hy
      have := hts (subset_tsupport _ hy)
      rw [hne] at this; exact this
    simp [h0] at hint
    linarith
  have hKn' : ∀ᶠ n in atTop, 0 < K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hKn n]; omega
  have hKT : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := by
    simp only [hKn]; exact tendsto_natCast_atTop_atTop
  -- `σ_ε²` known
  obtain ⟨-, hjet⟩ := P.noisy_jet_sharp_design K x σ0sq hσ hd J hB hA hslow hx hD hfr hvol hKn hxD hdes
  set κ := (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) with hκ
  have hκ0 : 0 < κ := by have := Vd_pos hd0; positivity
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `vᵀIₙv ≥ cB(v)` on `ass:design`
  obtain ⟨Kp, hKpT, ⟨oh, hoh, hlogKp⟩, c, hc, hlowB⟩ :=
    P.noisy_jet_lower_B_design K x σ0sq hσ hd hγd hslow henv hbl hgr hDi hx hdes hKn'
  set e : Fin (q + 1) := Fin.last q
  set I := P.rawInfo K x σ0sq
  obtain ⟨Cx, hCx, hcr⟩ := P.rawInfo_cross_le K x σ0sq hσ hD hxD hKT
  have hee := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hKT
  set vol : ℕ → ℝ := fun n => volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹))
  set bb : ℕ → Fin (q + 1) → ℝ := fun n a => Fin.lastCases (0 : ℝ) (fun j => bSqP d (P.γ j) (Kp n)) a
  set α : ℕ → Fin (q + 1) → ℝ := fun n a => Real.sqrt (Cx * (vol n * P.jetW K n a))
  have hcast : ∀ a : Fin (q + 1), a ≠ e → ∃ j : Fin q, a = Fin.castSucc j := fun a ha =>
    ⟨a.castPred ha, (Fin.castSucc_castPred a ha).symm⟩
  have hα : ∀ᶠ n in atTop, ∀ a, a ≠ e → |I n a e| ≤ α n a := by
    filter_upwards [eventually_all.2 hcr] with n hn a ha
    obtain ⟨j, rfl⟩ := hcast a ha
    refine Real.abs_le_sqrt ?_
    simp only [jetW, Fin.lastCases_castSucc]
    exact hn j
  have hbpos : ∀ᶠ n in atTop, ∀ j : Fin q, 0 < bSqP d (P.γ j) (Kp n) :=
    eventually_all.2 fun j => ((bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT).eventually_gt_atTop 0
  have hbb : ∀ᶠ n in atTop, ∀ a, a ≠ e → 0 < bb n a := by
    filter_upwards [hbpos] with n hn a ha
    obtain ⟨j, rfl⟩ := hcast a ha
    simp only [bb, Fin.lastCases_castSucc]
    exact hn j
  have hlow' : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v e = 0 →
      c * ∑ a ∈ Finset.univ.erase e, v a ^ 2 * bb n a ≤ v ⬝ᵥ (I n *ᵥ v) := by
    filter_upwards [hlowB] with n hn v hv
    rw [Finset.sum_erase _ (by simp [bb, e])]
    exact hn v hv
  have hee' : ∀ᶠ n in atTop, 0 < ((K n : ℕ) : ℝ) ∧ 1 / (4 * σ0sq ^ 2) * ((K n : ℕ) : ℝ) ≤ I n e e := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hKT.eventually_gt_atTop 0]
      with n hn hKn0
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hν] at hn
    refine ⟨hKn0, ?_⟩
    have : 1 / (4 * σ0sq ^ 2) * ((K n : ℕ) : ℝ) = 1 / 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := by
      field_simp; ring
    simp only [I, e]; linarith
  -- the rate
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB := GaussianLean.Christoffel.ball_real_pos
  set f : ℕ → ℝ := fun n => ((n : ℝ) ^ P.s⁻¹) ^ d * max ((n : ℝ) ^ P.s⁻¹ / Kp n) 1 ^ d / n
  have hKp0 : ∀ᶠ n in atTop, 1 ≤ Kp n := hKpT.eventually_ge_atTop 1
  -- `Kp` positive everywhere for `rate_aux`
  set Kp' : ℕ → ℝ := fun n => max (Kp n) 1
  have hf' : Tendsto (fun n : ℕ => ((n : ℝ) ^ P.s⁻¹) ^ d * max ((n : ℝ) ^ P.s⁻¹ / Kp' n) 1 ^ d / n) atTop
      (𝓝 0) := by
    refine rate_aux hd0 P.s_gt (fun n => lt_of_lt_of_le one_pos (le_max_right _ _)) hoh ?_
    filter_upwards [hlogKp, hKp0] with n hn hn1
    simp only [Kp', max_eq_left hn1]; exact hn
  have hf : Tendsto f atTop (𝓝 0) := by
    refine hf'.congr' ?_
    filter_upwards [hKp0] with n hn1
    simp only [Kp', f, max_eq_left hn1]
  have hterm : ∀ j : Fin q, ∃ Cj : ℝ, ∀ᶠ n in atTop,
      α n j.castSucc ^ 2 / bb n j.castSucc / ((K n : ℕ) : ℝ) ≤ Cj * f n := fun j => by
    obtain ⟨cj, hcj, hcjK⟩ := bSqP_ge_pow_all hd0 (P.γ_nonneg j) (hγd j)
    set V1 := ∫ ω in (closedAnnulus 0 1 : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ j))
    refine ⟨Cx * vB * (2 + vB / cj), ?_⟩
    filter_upwards [hKpT.eventually hcjK, hKp0, hbpos,
      ((bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hKpT).eventually_ge_atTop V1,
      eventually_ge_atTop 1] with n hcn hKp1 hbn hV1 hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hKnR : ((K n : ℕ) : ℝ) = n := by rw [hKn]
    set N := (n : ℝ) ^ P.s⁻¹
    have hN1 : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hn1) (inv_nonneg.2 hs0.le)
    have hKpp : 0 < Kp n := by linarith
    set b := bSqP d (P.γ j) (Kp n)
    have hb0 : 0 < b := hbn j
    set M := max (N / Kp n) 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hJ := P.Jε_le_tail K n j (by rw [hKnR]; exact hN1) hKp1
    rw [hKnR] at hJ
    -- `Kp^{-2γ}vB R^d ≤ (vB/c)·M^d·b`
    have hR : max N (Kp n) = M * Kp n := by
      simp only [M]; rw [max_mul_of_nonneg _ _ hKpp.le, div_mul_cancel₀ _ hKpp.ne', one_mul]
    have htail : Kp n ^ (-(2 * P.γ j)) * (vB * max N (Kp n) ^ d) ≤ vB / cj * M ^ d * b := by
      rw [hR, mul_pow]
      have e1 : Kp n ^ (-(2 * P.γ j)) * Kp n ^ d = Kp n ^ ((d : ℝ) - 2 * P.γ j) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hKpp]; ring_nf
      have h2 : cj * Kp n ^ ((d : ℝ) - 2 * P.γ j) ≤ b := hcn
      have h3 : Kp n ^ ((d : ℝ) - 2 * P.γ j) ≤ b / cj := by rw [le_div_iff₀ hcj]; linarith
      calc Kp n ^ (-(2 * P.γ j)) * (vB * (M ^ d * Kp n ^ d)) = vB * M ^ d * Kp n ^ ((d : ℝ) - 2 * P.γ j) := by
            rw [← e1]; ring
        _ ≤ vB * M ^ d * (b / cj) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = vB / cj * M ^ d * b := by ring
    have hJb : P.Jε K n j ≤ (2 + vB / cj) * M ^ d * b := by
      have hMd : 1 ≤ M ^ d := one_le_pow₀ hM1
      have : V1 ≤ M ^ d * b := le_trans hV1 (le_mul_of_one_le_left hb0.le hMd)
      have : b ≤ M ^ d * b := le_mul_of_one_le_left hb0.le hMd
      nlinarith
    have hvol : vol n = vB * N ^ d := by
      simp only [vol, hKnR]
      rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, mul_comm]; rfl
    have hJ0 : 0 ≤ P.Jε K n j := by have := P.jetW_nonneg K n j.castSucc; simpa [jetW] using this
    have hα2 : 0 ≤ Cx * (vol n * P.Jε K n j) := by rw [hvol]; positivity
    simp only [α, bb, Fin.lastCases_castSucc, jetW]
    rw [Real.sq_sqrt hα2, hKnR, hvol]
    rw [div_div, div_le_iff₀ (by positivity)]
    simp only [f]
    have hfeq : Cx * vB * (2 + vB / cj) * (N ^ d * M ^ d / n) * (b * n) =
        Cx * (vB * N ^ d) * ((2 + vB / cj) * M ^ d * b) := by field_simp
    rw [hfeq, mul_assoc Cx (vB * N ^ d)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJb (by positivity)) hCx
  choose Cj hCj using hterm
  have hrate : Tendsto (fun n => (∑ a ∈ Finset.univ.erase e, α n a ^ 2 / bb n a) / ((K n : ℕ) : ℝ)) atTop
      (𝓝 0) := by
    have hlim0 : Tendsto (fun n => (∑ j, |Cj j|) * f n) atTop (𝓝 0) := by
      simpa using hf.const_mul (∑ j, |Cj j|)
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [hbb, hKT.eventually_gt_atTop 0] with n hbn hK0
      refine div_nonneg (Finset.sum_nonneg fun a ha => div_nonneg (sq_nonneg _)
        (hbn a (Finset.ne_of_mem_erase ha)).le) hK0.le
    · filter_upwards [eventually_all.2 hCj] with n hn
      have hfn0 : 0 ≤ f n := by simp only [f]; positivity
      rw [sum_erase_last, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => (hn j).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hfn0)
  obtain ⟨δ, hδ, hcross⟩ := P2_nlbdry_cross (I := I) e α bb (fun n => ((K n : ℕ) : ℝ)) hc
    (show (0 : ℝ) < 1 / (4 * σ0sq ^ 2) by positivity) hα hbb hlow' hee' hrate
  -- the lower bound on the full information
  have hjetlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (κ * Real.log n) ≤ P2effInfo (P.jetInfo K x σ0sq n) J := fun ε hε => by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 - ε) * κ < P2effInfo (P.jetInfo K x σ0sq n) J / Real.log n ∨ ε ≤ 0 :=
      (hjet.eventually (lt_mem_nhds (by nlinarith : (1 - ε) * κ < κ))).mono fun n h => Or.inl h
    filter_upwards [h1, hL.eventually_gt_atTop 0] with n hn hLn
    rcases hn with hn | hn
    · rw [lt_div_iff₀ hLn] at hn; linarith
    · linarith
  have hlo : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * (κ * Real.log n) ≤ P2effInfo (I n) J.castSucc := by
    intro ε hε
    set ε' := ε / 2
    have hε' : 0 < ε' := by positivity
    filter_upwards [hjetlow ε' hε', hcross, hee', hδ.eventually (ge_mem_nhds hε'),
      hL.eventually_gt_atTop 0] with n hjn hcr' hen hδn hLn
    have hIe : 0 < I n e e := lt_of_lt_of_le (by have := hen.1; positivity) hen.2
    have hsym := P.rawInfo_transpose K x σ0sq n
    have hJe : Fin.castSucc J ≠ e := Fin.castSucc_ne_last J
    have hbddJ : BddBelow (Set.range fun w : {w : Fin q → ℝ // w J = 1} =>
        w.1 ⬝ᵥ (P.jetInfo K x σ0sq n *ᵥ w.1)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact P.jetInfo_psd K x σ0sq hσ n w.1⟩
    have hlowW : ∀ w : {w : Fin (q + 1) → ℝ // w (Fin.castSucc J) = 1},
        (1 - ε) * (κ * Real.log n) ≤ w.1 ⬝ᵥ (I n *ᵥ w.1) := by
      rintro ⟨w, hw⟩
      set v := Function.update w e 0
      have hve : v e = 0 := by simp [v]
      set vj : Fin q → ℝ := fun b => w b.castSucc
      have hvj : vj J = 1 := by simp [vj, hw]
      have hsnoc : (Fin.snoc vj 0 : Fin (q + 1) → ℝ) = v := by
        funext a
        refine Fin.lastCases ?_ (fun b => ?_) a
        · simp [v, e]
        · simp [v, vj, e, Fin.castSucc_ne_last]
      have hQv : P2effInfo (P.jetInfo K x σ0sq n) J ≤ v ⬝ᵥ (I n *ᵥ v) := by
        have := ciInf_le hbddJ ⟨vj, hvj⟩
        rw [jetInfo_quad, hsnoc] at this
        exact this
      have hQ0 : 0 ≤ v ⬝ᵥ (I n *ᵥ v) := P.rawInfo_quad_nonneg K x σ0sq hσ n v
      have hsplit := GaussianLean.quad_split_coord hsym w e
      have hsch := P2_schur (v ⬝ᵥ (I n *ᵥ v)) (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) (I n e e) (w e) hIe
      have hc2 := hcr' v hve
      have hsub : (v ⬝ᵥ (I n *ᵥ Pi.single e 1)) ^ 2 / I n e e ≤ ε' * (v ⬝ᵥ (I n *ᵥ v)) := by
        rw [div_le_iff₀ hIe]
        calc _ ≤ δ n * (v ⬝ᵥ (I n *ᵥ v)) * I n e e := hc2
          _ ≤ ε' * (v ⬝ᵥ (I n *ᵥ v)) * I n e e :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδn hQ0) hIe.le
      show (1 - ε) * (κ * Real.log n) ≤ w ⬝ᵥ (I n *ᵥ w)
      have hw0 := P.rawInfo_quad_nonneg K x σ0sq hσ n w
      rw [hsplit] at hw0
      rw [hsplit]
      have hκL : 0 ≤ κ * Real.log n := by positivity
      have hε1 : (1 - ε) ≤ (1 - ε') * (1 - ε') := by simp only [ε']; nlinarith
      rcases le_or_gt (1 - ε') 0 with h0 | h0
      · have : (1 - ε) ≤ 0 := by simp only [ε'] at h0 ⊢; linarith
        nlinarith
      · have : (1 - ε') * ((1 - ε') * (κ * Real.log n)) ≤ (1 - ε') * (v ⬝ᵥ (I n *ᵥ v)) :=
          mul_le_mul_of_nonneg_left (hjn.trans hQv) h0.le
        nlinarith
    have : Nonempty {w : Fin (q + 1) → ℝ // w (Fin.castSucc J) = 1} :=
      ⟨⟨Pi.single (Fin.castSucc J) 1, by simp⟩⟩
    exact le_ciInf hlowW
  -- the upper bound
  have hlimU : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η :=
    fun η hη => by
      obtain ⟨R, hR⟩ := hlim η hη
      exact ⟨R, fun ω hω => by have := (abs_le.1 (hR ω hω)).2; linarith⟩
  have hup := P.noisy_info_JJ_upper K x σ0sq hσ J hA.le hlimU hslow hD hvol hxD
  have hupε : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, P2effInfo (I n) J.castSucc ≤ (κ + ε) * Real.log n := fun ε hε => by
    obtain ⟨N, hN⟩ := hup ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN n (by rw [hKn]; exact hn)
    rw [hKn] at h1
    have hbdd : BddBelow (Set.range fun w : {w : Fin (q + 1) → ℝ // w J.castSucc = 1} => w.1 ⬝ᵥ (I n *ᵥ w.1)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact P.rawInfo_quad_nonneg K x σ0sq hσ n w.1⟩
    have h2 : P2effInfo (I n) J.castSucc ≤ I n J.castSucc J.castSucc := by
      refine (ciInf_le hbdd ⟨Pi.single J.castSucc 1, by simp⟩).trans (le_of_eq ?_)
      simp [dotProduct, mulVec, Pi.single_apply]
    exact h2.trans h1
  exact tendsto_ratio_of_bounds hκ0 hL hlo (fun n => le_rfl) hupε

end MLEJets.Bridge.P1ScoreFamily
