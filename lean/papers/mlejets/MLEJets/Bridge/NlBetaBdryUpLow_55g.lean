import MLEJets.Bridge.NlBetaCrossJ_55g
import MLEJets.Bridge.Part2SharpRep_51m

/-!
# the sharp first-order bounds for one boundary score (`prop:qucommute`, first step)

Paper: `supp/part1.tex` l.712–713: "By the sharp bounds for `I_{n,JJ}` […], `½‖S_JΠ‖² = ½∫s_J²dμ` and
`I_{n,JJ} = ½‖ΠS_JΠ‖²` agree to first order".

* `NlBetaFamily.auxFam_55g`: the one-coordinate known-smoothness family `log f₀ + ts_J` (`f₀`, `s_J` those of the general
  family at the truth, smoothness `β₀`). Its information about `t` is `I_{n,JJ}`, so the known-smoothness theorem
  (`prop:nlboundary`, `noisy_jet_sharp_design_S51`) gives **`NlBetaFamily.info_JJ_sharp_55g`**:
  `I_{n,JJ}/log n → κ_Jd/(2β₀)`.
* **`NlBetaFamily.sq_int_J_sharp_55g`**: `½∫s_J²dμ^ε_T ≤ (κ_Jd/(2β₀) + ε)log n` eventually.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.R1 MLEJets.Bridge Module
open GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `κ_J d/(2β₀)`, `κ_J = |D̄|A|S^{d-1}|/(2d(2π)^d)` (`Vd d = |S^{d-1}|`). -/
def kapJ_55g (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) (A β₀ : ℝ) : ℝ :=
  (volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / (2 * β₀))

/-- `ass:boundary` score conditions for a single boundary score. -/
lemma oneScore_bdry_55g (hd : 1 ≤ d) {s : E → ℝ} {C Cg A : ℝ} (hC : 0 ≤ C) (hdiff : Differentiable ℝ s)
    (hs : ∀ ω : E, |s ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)))
    (hg : ∀ ω : E, ‖fderiv ℝ s ω‖ ≤ Cg * R1.wP ((d : ℝ) / 2 + 1) ω)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * s ω ^ 2 - A| ≤ ε) :
    BoundaryScoreAss d 1 0 (fun _ => s) (fun _ => (d : ℝ) / 2) A := by
  have hne : ∀ a : Fin 1, a ≠ 0 → False := fun a ha => ha (Subsingleton.elim _ _)
  refine ⟨fun _ => hdiff, ⟨C, fun a ω => ?_⟩, rfl, fun a ha => (hne a ha).elim,
    ⟨Cg, fun a ω => hg ω⟩, hlim, ⟨0, fun a ha => (hne a ha).elim⟩,
    ⟨1, one_pos, Eventually.of_forall fun _ a ha => (hne a ha).elim⟩, ⟨1, one_pos, Eventually.of_forall fun R x => ?_⟩⟩
  · exact (hs ω).trans (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg ω]) (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                                        linarith)))
  · have : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => hne i.1 i.2⟩
    simp [dotProduct]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The score `s_J` at the truth. -/
def sJ_55g (J : Fin q) (ω : E) : ℝ := P.Dℓ P.ϑ0 P.η0 ω (Pi.single J 1)

lemma sJ_even_55g (J : Fin q) (ω : E) : P.sJ_55g J (-ω) = P.sJ_55g J ω := by
  have h1 := P.d1 P.ϑ0 P.η0 (-ω)
  have h2 : (fun t => P.ℓ t P.η0 (-ω)) = fun t => P.ℓ t P.η0 ω := funext fun t => P.even t P.η0 ω
  rw [h2] at h1
  unfold sJ_55g; rw [h1.unique (P.d1 P.ϑ0 P.η0 ω)]

lemma sJ_meas_55g (J : Fin q) : Measurable (P.sJ_55g J) := P.measurable_Dℓ _ _ _

/-- **The one-coordinate family `log f₀ + ts_J`** with known smoothness `β₀`. -/
def auxFam_55g (hd : 1 ≤ d) (J : Fin q) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ ω : E, |P.sJ_55g J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) : P1ScoreFamily 1 (P2Vec r) d where
  ℓ θ _ ω := P.ℓ P.ϑ0 P.η0 ω + θ 0 * P.sJ_55g J ω
  Dℓ _ _ ω := P.sJ_55g J ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ _ := 0
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := 2 * P.β0
  γ _ := (d : ℝ) / 2
  γ' := d
  U := closedBall 0 1
  H' := {0}
  Cℓ := C
  RU := 1
  RH := 0
  s_gt := P.dim_lt
  γ_nonneg _ := by positivity
  γ'_gt := by have : (0 : ℝ) < d := by exact_mod_cast hd
              linarith
  U_convex := convex_closedBall _ _
  H'_convex := convex_singleton _
  θ0_mem := mem_closedBall_self zero_le_one
  η0_mem := rfl
  U_bd θ hθ := by simpa using hθ
  H'_bd η hη := by rw [mem_singleton_iff.1 hη]; simp
  Cℓ_nonneg := hC
  d1 θ η ω := by
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt (x := θ)).mul_const
      (P.sJ_55g J ω)
    exact h.const_add _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := hasFDerivAt_const _ _
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := (P.meas _ _).add ((P.sJ_meas_55g J).const_mul _)
  measD θ η a := by
    exact (P.sJ_meas_55g J).mul_const _
  even θ η ω := by rw [P.even, P.sJ_even_55g]
  c0 := P.c0
  C0 := P.C0
  c0_pos := P.c0_pos
  lo ω := by simpa using P.lo ω
  hi ω := by simpa using P.hi ω
  b1 θ _ η _ a ω := by
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simpa [wN, abs_of_nonneg (norm_nonneg ω)] using hs ω
  b2 θ _ η _ a b ω := by
    show |(0 : ℝ)| ≤ _
    rw [abs_zero]; unfold wN; positivity
  bη θ _ η _ ω := by simp only [norm_zero]; unfold wN; positivity
  bηd a θ _ η _ ω := by simp only [norm_zero]; unfold wN; positivity
  locDom θ η := by
    have hw : ∀ ω : E, |P.sJ_55g J ω| ≤ C := fun ω => (hs ω).trans (mul_le_of_le_one_right hC
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)))
    refine ⟨1, one_pos, max (P.C0 * Real.exp ((|θ 0| + 1) * C)) C, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have h1 : |t 0| ≤ |θ 0| + 1 := by
        have h2 : |t 0 - θ 0| ≤ 1 := by
          have := (norm_le_pi_norm (t - θ) 0).trans (by simpa [dist_eq_norm] using (mem_ball.1 ht).le)
          simpa using this
        have := abs_sub_abs_le_abs_sub (t 0) (θ 0); linarith
      have h3 : t 0 * P.sJ_55g J ω ≤ (|θ 0| + 1) * C :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h1 (hw ω) (abs_nonneg _) (by positivity))
      rw [Real.exp_add]
      have hp : (0 : ℝ) ≤ (1 + ‖ω‖) ^ (-(2 * P.β0)) := by positivity
      calc _ ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) * Real.exp ((|θ 0| + 1) * C) :=
            mul_le_mul (P.hi ω) (Real.exp_le_exp.2 h3) (Real.exp_pos _).le
              (mul_nonneg P.C0_pos.le hp)
        _ = P.C0 * Real.exp ((|θ 0| + 1) * C) * (1 + ‖ω‖) ^ (-(2 * P.β0)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      refine le_trans ?_ (le_max_right _ _)
      simpa using hw ω

lemma auxFam_D_55g (hd : 1 ≤ d) (J : Fin q) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ ω : EuclideanSpace ℝ (Fin d), |P.sJ_55g J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) (b : Fin 1) : (fun ω : E => (P.auxFam_55g hd J hC hs).Dℓ (P.auxFam_55g hd J hC hs).θ0
    (P.auxFam_55g hd J hC hs).η0 ω (Pi.single b 1)) = P.sJ_55g J := by
  have hb : b = 0 := Subsingleton.elim _ _
  subst hb
  funext ω
  show P.sJ_55g J ω * (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 = _
  rw [Pi.single_eq_same, mul_one]

lemma auxFam_f0_55g (hd : 1 ≤ d) (J : Fin q) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ ω : EuclideanSpace ℝ (Fin d), |P.sJ_55g J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) : (fun ω : E => Real.exp ((P.auxFam_55g hd J hC hs).ℓ (P.auxFam_55g hd J hC hs).θ0
    (P.auxFam_55g hd J hC hs).η0 ω)) = P.f0 := by
  funext ω
  show Real.exp (P.ℓ P.ϑ0 P.η0 ω + (0 : Fin 1 → ℝ) 0 * P.sJ_55g J ω) = _
  rw [Pi.zero_apply, zero_mul, add_zero]; rfl

lemma auxFam_rawInfo_55g (hd : 1 ≤ d) (J : Fin q) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ ω : EuclideanSpace ℝ (Fin d), |P.sJ_55g J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)))
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (n : ℕ) :
    (P.auxFam_55g hd J hC hs).rawInfo K xd σ0sq n (Fin.castSucc 0) (Fin.castSucc 0) =
      trB_55g (xd n) P.f0 σ0sq (P.sJ_55g J) (P.sJ_55g J) := by
  have hDF : (P.auxFam_55g hd J hC hs).rawDF (Fin.castSucc 0) = fun ω => P.sJ_55g J ω * P.f0 ω := by
    simp only [P1ScoreFamily.rawDF, Fin.castSucc_ne_last, dite_false, Fin.castPred_castSucc]
    funext ω
    rw [congrFun (P.auxFam_D_55g hd J hC hs 0) ω, congrFun (P.auxFam_f0_55g hd J hC hs) ω]
  simp only [P1ScoreFamily.rawInfo, Matrix.of_apply, P1ScoreFamily.rawDS, P1ScoreFamily.S0]
  rw [hDF, P.auxFam_f0_55g hd J hC hs]
  simp only [Fin.castSucc_ne_last, ite_false, zero_smul, add_zero, trB_55g]

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

lemma cs_eq_sJ_55g {J : Fin q} (hJβ : J ≠ P.iβ) (n : ℕ) : P.cs_55g L n J = P.sJ_55g J := by
  funext ω; unfold cs_55g sJ_55g; rw [P.uncentre_pow_55a hJβ]

lemma sJ_env_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {J : Fin q} (hJτ : J ≠ P.iτ)
    (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d) (ω : E) : |P.sJ_55g J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := by
  rw [show (d : ℝ) / 2 = γ J by linarith]
  exact NlBetaAss_52m.pow_score_55a P h J (P.mem_powS_55a.2 ⟨hJτ, hJβ⟩) ω

include hσ in
set_option maxHeartbeats 1000000 in
/-- **`I_{n,JJ}/log n → κ_Jd/(2β₀)`** (`prop:nlboundary`), general family with unknown smoothness, on `ass:design`
designs (locations may repeat). -/
theorem info_JJ_sharp_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d)
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (hJ0 : DifferentiableAt ℝ (P.sJ_55g J) 0) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D)
    (hdes : AssDesign D xd) :
    Tendsto (fun n : ℕ => P.rawInfo L K xd σ0sq n (Fin.castSucc J) (Fin.castSucc J) / Real.log n) atTop
      (𝓝 (kapJ_55g d D A P.β0)) := by
  have hC := h.C_nonneg_52m
  have hs := P.sJ_env_55g h hJτ hJβ hγJ
  have hθ0 : P.ϑ0 ∈ Θ' := h.sub (interior_subset h.mem_int)
  have hdiff : Differentiable ℝ (P.sJ_55g J) := fun ω => by
    by_cases h0 : ω = 0
    · subst h0; exact hJ0
    · exact hF.diffs P.ϑ0 hθ0 J ω h0
  have hgr : ∀ ω : E, ‖fderiv ℝ (P.sJ_55g J) ω‖ ≤
      max CG ‖fderiv ℝ (P.sJ_55g J) 0‖ * R1.wP ((d : ℝ) / 2 + 1) ω := fun ω => by
    have hw : (0 : ℝ) ≤ R1.wP ((d : ℝ) / 2 + 1) ω := by unfold R1.wP; positivity
    by_cases h0 : ω = 0
    · subst h0
      have h1 : R1.wP ((d : ℝ) / 2 + 1) (0 : E) = 1 := by simp [R1.wP]
      rw [h1, mul_one]; exact le_max_right _ _
    · refine (hF.gradj P.ϑ0 hθ0 J hJτ hJβ ω h0).trans ?_
      rw [show γ J = (d : ℝ) / 2 by linarith]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw
  have hB := oneScore_bdry_55g hd hC hdiff hs hgr hlim
  have hB' : BoundaryScoreAss d 1 0 (fun b ω => (P.auxFam_55g hd J hC hs).Dℓ (P.auxFam_55g hd J hC hs).θ0
      (P.auxFam_55g hd J hC hs).η0 ω (Pi.single b 1)) (P.auxFam_55g hd J hC hs).γ A := by
    rw [show (fun (b : Fin 1) (ω : E) => (P.auxFam_55g hd J hC hs).Dℓ (P.auxFam_55g hd J hC hs).θ0
      (P.auxFam_55g hd J hC hs).η0 ω (Pi.single b 1)) = fun _ => P.sJ_55g J from
        funext fun b => P.auxFam_D_55g hd J hC hs b]
    exact hB
  have hslow : SlowVar fun ω : E => Real.exp ((P.auxFam_55g hd J hC hs).ℓ (P.auxFam_55g hd J hC hs).θ0
      (P.auxFam_55g hd J hC hs).η0 ω) := by
    rw [P.auxFam_f0_55g hd J hC hs]; exact NlBetaAss_52m.slowVar_f0_53c P h
  have key := ((P.auxFam_55g hd J hC hs).noisy_jet_sharp_design_S51 K xd σ0sq hσ hd 0 hB' hA hslow trivial hD hfr
    hvol hKn hxD hdes).1
  rw [show (P.auxFam_55g hd J hC hs).s = 2 * P.β0 from rfl] at key
  unfold kapJ_55g
  refine key.congr fun n => ?_
  have e1 := P.auxFam_rawInfo_55g hd J hC hs K xd σ0sq n
  have e2 := P.rawInfo_eq_trB_55g L K xd σ0sq n J J
  rw [P.cs_eq_sJ_55g L hJβ n] at e2
  exact congrArg (fun y => y / Real.log (n : ℝ)) (e1.trans e2.symm)

include hσ in
set_option maxHeartbeats 1000000 in
/-- **`½∫s_J²dμ^ε_T ≤ (κ_Jd/(2β₀) + ε)log K_n`** for large `K_n`, every design in `D` (the proof of `thm:part2`(a)(i)). -/
theorem sq_int_J_sharp_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, xd n j ∈ D) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ K n → (∫ ω, P.sJ_55g J ω ^ 2 * P.kd_55g K xd σ0sq n ω) / 2 ≤
      (kapJ_55g d D A P.β0 + ε) * Real.log (K n) := by
  intro ε hε
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hC := h.C_nonneg_52m
  have hs := P.sJ_env_55g h hJτ hJβ hγJ
  set vB := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB := GaussianLean.Christoffel.ball_real_pos
  set δ : ℝ := (d : ℝ) / (2 * P.β0)
  have hδ : 0 < δ := by positivity
  set κδ := kapJ_55g d D A P.β0 with hκδ
  set c1 := (volume (closure D)).toReal / (2 * Real.pi) ^ d * vB * δ
  have hc1 : 0 ≤ c1 := by positivity
  set η := ε / (c1 + 1)
  have hη : 0 < η := by positivity
  have hηc : c1 * η < 2 * ε := by
    have : c1 * η ≤ ε := by
      simp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hκ : (volume (closure D)).toReal / (2 * Real.pi) ^ d * (A + η) * vB * ((d : ℝ) / (2 * P.β0)) =
      2 * κδ + c1 * η := by
    simp only [κδ, kapJ_55g, c1, δ, Vd, vB]
    field_simp
  obtain ⟨R, hR⟩ := hlim η hη
  have hs2 : ∀ ω : E, max R 1 ≤ ‖ω‖ → P.sJ_55g J ω ^ 2 ≤ (A + η) * ‖ω‖ ^ (-(finrank ℝ E : ℝ)) := by
    intro ω hω
    rw [hfr]
    have h1 : 0 < ‖ω‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hω)
    have h2 := (abs_le.1 (hR ω ((le_max_left _ _).trans hω))).2
    have hp : 0 < ‖ω‖ ^ d := pow_pos h1 d
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  have hsm := P.sJ_meas_55g J
  have hbd : ∀ ω : E, P.sJ_55g J ω ^ 2 ≤ C ^ 2 := fun ω => by
    have h1 : |P.sJ_55g J ω| ≤ C := (hs ω).trans (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [norm_nonneg ω]) (by linarith)))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hlow : ∫⁻ ω in {ω : E | ‖ω‖ < max R 1}, ENNReal.ofReal (P.sJ_55g J ω ^ 2) ≠ ∞ := by
    have hS : {ω : E | ‖ω‖ < max R 1} = ball 0 (max R 1) := by ext ω; simp
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' (measurableSet_lt measurable_norm measurable_const)
      (fun ω _ => ENNReal.ofReal_le_ofReal (hbd ω))) ?_)
    rw [setLIntegral_const, hS]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hslow' : ∀ R' η' : ℝ, 0 < η' → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R' →
      P.f0 ω ≤ (1 + η') * P.f0 (ω - ζ) := by
    intro R' η' hη'
    obtain ⟨ρ, hρ⟩ := NlBetaAss_52m.slowVar_f0_53c P h R' η' hη'
    exact ⟨ρ, fun ω hω ζ hζ => by
      have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
  have hK' : (volume (closure D)).toReal / (2 * Real.pi) ^ finrank ℝ E * (A + η) * vB *
      ((finrank ℝ E : ℝ) / (2 * P.β0)) < 2 * (κδ + ε) := by
    rw [hfr, hκ]; linarith
  obtain ⟨N, hN⟩ := MLEJets.NlMass.noisy_design_rate_eq hD hvol (div_nonneg P.C0_pos.le P.c0_pos.le)
    (Cf := P.C0) hσ (by rw [hfr]; exact P.dim_lt) P.f0_pos_55g
    (fun ω => by simp only [f0]; rw [P.even]) P.f0_meas hfi
    P.ratio0 hslow' P.hi hsm (by linarith) (le_max_right R 1) hs2 hlow (2 * (κδ + ε)) hK'
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ K n := (le_max_right _ _).trans hn
  have hk0 := P.kd_nonneg_55g K xd σ0sq hσ n
  have hkm := P.kd_meas_55g K xd σ0sq n
  have hb := hN (xd n) ((le_max_left _ _).trans hn) (hxD n)
  have hlogn : 0 ≤ Real.log (K n) := Real.log_nonneg (by exact_mod_cast hn1)
  have hKpos : 0 ≤ 2 * (κδ + ε) := by
    have : 0 ≤ κδ := by
      simp only [κδ, kapJ_55g, Vd]; have := ENNReal.toReal_nonneg (a := volume (closure D)); positivity
    linarith
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
    ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
  have hlw : ∫⁻ ω, ENNReal.ofReal (P.sJ_55g J ω ^ 2 * P.kd_55g K xd σ0sq n ω) =
      ∫⁻ ω, ENNReal.ofReal (P.sJ_55g J ω ^ 2)
        ∂(volume.withDensity fun ω => ENNReal.ofReal (P.kd_55g K xd σ0sq n ω)) := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hkm.ennreal_ofReal (hsm.pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hlw]
  have ht := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKpos hlogn) hb
  have e2 : (2 * (κδ + ε) * Real.log (K n)) / 2 = (κδ + ε) * Real.log (K n) := by ring
  calc _ ≤ (2 * (κδ + ε) * Real.log (K n)) / 2 := by gcongr; exact ht
    _ = _ := e2

end NlBetaFamily

end MLEJets.NlBeta
end
