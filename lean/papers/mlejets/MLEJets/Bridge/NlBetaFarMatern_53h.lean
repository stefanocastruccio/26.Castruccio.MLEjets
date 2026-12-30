import MLEJets.Bridge.NlBetaFarPaper_53h
import MLEJets.Bridge.MaternNlBetaBundle_52t
import MLEJets.Bridge.NlBetaNoisyID1Matern_53c
import MLEJets.Bridge.P1CorVerifyDWitness

/-!
# Satisfiability of the hypotheses of `cor:far`(c) for the general family: the Matérn instance

Vacuity guard for `NlBetaAss_52m.corFar_c_53h`: every hypothesis holds for

* the Matérn family `ℓ_ϑ(ω) = τ − β log(a + |ω|²)` with `ϑ = (τ, a, β)` (`maternJetNlBeta_52t` with affine-near
  links, `d ≥ 4`, truth `(0, 1, d)`, nuisance inert, `r = 0`);
* `Θ = [−½,½] × [15/16, 3/2] × [d − 1/16, d + ½]`, `Θ' = (−1,1) × (7/8, 2) × (d − 1/8, d + 1)`, `H = H' = {0}`;
* the cube design `cubePt d (n+1)` on `[0,1]^d` (fill distance `√d·Kₙ^{-1/d}`), `Lₙ = log N_n`;
* any positive norming, any `S = [σ₀²/2, 2σ₀²]`, `κ₀ = log 2`.

Declarations (namespace `MLEJets.Bridge.MaternNlBetaR53h`):
* `famW`, `thW`, `thWb`: the family and the parameter sets;
* **`famW_nlBetaAss`**: `NlBetaAss_52m` for the Matérn family (assembled from the 52t field lemmas);
* **`famW_quNearF3w`**: `QuNearF3w` (`maternOn_quNearF3w_53c`);
* **`corFar_c_witness`**: `cor:far`(c) holds for this instance (`corFar_c_53h` applied with every hypothesis
  discharged), i.e. the hypothesis set of `corFar_c_53h` is jointly satisfiable.

The `(τ, β)`-jet instance (range fixed at the truth) and the full witness of `nlbeta_c_paper_53h` are in
`NlBetaFarMaternTB_53h`. Not covered: ass:infoeps of `nlbeta_c_paper_J_53h` for power coordinates (53d's envelope
gap).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNlBetaR53h

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The lower end of the smoothness link: `β_m = (2d+1)/4`. -/
def βmW (d : ℕ) : ℝ := (2 * d + 1) / 4

lemma βmW_gt (d : ℕ) : (d : ℝ) < 2 * βmW d := by unfold βmW; linarith

lemma βmW_lt (hd : 1 ≤ d) : βmW d < d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold βmW; linarith

lemma ha0W : (1 : ℝ) - (1 - 1 / 2) / 2 < 1 := by norm_num

lemma hb0W (hd : 1 ≤ d) : (d : ℝ) - (d - βmW d) / 2 < d := by have := βmW_lt hd; linarith

lemma hdW (hd : 1 ≤ d) : (d : ℝ) < 2 * d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- **The Matérn `(τ, a, β)` family** (truth `(0, 1, d)`, inert nuisance, `r = 0`). -/
def famW (hd : 1 ≤ d) : NlBetaFamily 3 0 d :=
  maternJetNlBeta_52t (d := d) (affLinkData (show (1 / 2 : ℝ) < 1 by norm_num)) (affLinkData (βmW_lt hd))
    (by norm_num : (0 : ℝ) < 1 / 2) (βmW_gt d) 0 1 d (affLink_of_le ha0W.le) (affLink_of_le (hb0W hd).le)
    (affLinkD_of_le (hb0W hd).le) (hdW hd) 0

lemma famW_maternOn_star (hd : 1 ≤ d) :
    MaternOn_52t (famW hd) (thetaStar_52t (1 / 2) 1 (βmW d) d) :=
  maternJetNlBeta_maternOn_52t (by norm_num) (by norm_num) (βmW_lt hd) (βmW_gt d) 0 1 d ha0W (hb0W hd) 0

lemma famW_ϑ0 (hd : 1 ≤ d) : (famW hd).ϑ0 = ![0, 1, (d : ℝ)] := rfl
lemma famW_β0 (hd : 1 ≤ d) : (famW hd).β0 = d := rfl
lemma famW_iτ (hd : 1 ≤ d) : (famW hd).iτ = 0 := rfl
lemma famW_iβ (hd : 1 ≤ d) : (famW hd).iβ = 2 := rfl

/-- `Θ'`: the open box `(−1,1) × (7/8, 2) × (d − 1/8, d + 1)`. -/
def thW (d : ℕ) : Set (Fin 3 → ℝ) :=
  Set.pi univ fun i => Ioo (![-1, 7 / 8, (d : ℝ) - 1 / 8] i) (![1, 2, (d : ℝ) + 1] i)

/-- `Θ`: the closed box `[−½,½] × [15/16, 3/2] × [d − 1/16, d + ½]`. -/
def thWb (d : ℕ) : Set (Fin 3 → ℝ) := Icc ![-1 / 2, 15 / 16, (d : ℝ) - 1 / 16] ![1 / 2, 3 / 2, (d : ℝ) + 1 / 2]

lemma mem_thW {θ : Fin 3 → ℝ} : θ ∈ thW d ↔
    (-1 < θ 0 ∧ θ 0 < 1) ∧ (7 / 8 < θ 1 ∧ θ 1 < 2) ∧ ((d : ℝ) - 1 / 8 < θ 2 ∧ θ 2 < d + 1) := by
  simp only [thW, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
  simp

lemma mem_thWb {θ : Fin 3 → ℝ} : θ ∈ thWb d ↔
    (-1 / 2 ≤ θ 0 ∧ θ 0 ≤ 1 / 2) ∧ (15 / 16 ≤ θ 1 ∧ θ 1 ≤ 3 / 2) ∧ ((d : ℝ) - 1 / 16 ≤ θ 2 ∧ θ 2 ≤ d + 1 / 2) := by
  simp only [thWb, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
  simp
  tauto

lemma thWb_sub (d : ℕ) : thWb d ⊆ thW d := by
  intro θ hθ
  rw [mem_thWb] at hθ
  rw [mem_thW]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hθ.1.1, hθ.1.2, hθ.2.1.1, hθ.2.1.2, hθ.2.2.1, hθ.2.2.2]

lemma thW_sub_star (hd : 1 ≤ d) : thW d ⊆ thetaStar_52t (1 / 2) 1 (βmW d) d := by
  intro θ hθ
  rw [mem_thW] at hθ
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by linarith [hθ.2.1.1], ?_⟩
  unfold βmW; linarith [hθ.2.2.1]

lemma thW_open (d : ℕ) : IsOpen (thW d) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

lemma ϑ0_mem_thW (hd : 1 ≤ d) : (famW hd).ϑ0 ∈ thW d := by
  rw [famW_ϑ0, mem_thW]; simp; norm_num

lemma famW_maternOn (hd : 1 ≤ d) : MaternOn_52t (famW hd) (thW d) :=
  have h := famW_maternOn_star hd
  { iτ := h.iτ, iβ := h.iβ, isOpen := thW_open d, mem0 := ϑ0_mem_thW hd,
    a_pos := fun θ hθ => h.a_pos θ (thW_sub_star hd hθ), ell := fun θ hθ => h.ell θ (thW_sub_star hd hθ) }

/-- **`QuNearF3w` for the Matérn instance.** -/
theorem famW_quNearF3w (hd : 1 ≤ d) :
    ∃ CG, (famW hd).QuNearF3w (thW d) (fun _ => 2) CG := by
  refine ⟨_, maternOn_quNearF3w_53c (famW_maternOn hd) (al := 7 / 8) (B := d + 1) (by norm_num)
    (fun θ hθ => (le_of_lt (mem_thW.1 hθ).2.1.1)) (fun θ hθ => ?_)⟩
  have h := (mem_thW.1 hθ).2.2
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- The constants of the instance. -/
def cTw (d : ℕ) : ℝ := Real.exp (-1) * max 2 1 ^ (-((d : ℝ) + 1))
def CW (d : ℕ) : ℝ := Real.exp 1 * (2 / min (7 / 8) 1) ^ ((d : ℝ) + 1) + 100 * ((d : ℝ) + 2)

set_option maxHeartbeats 4000000 in
/-- **`NlBetaAss_52m` for the Matérn instance** (`d ≥ 4`). -/
theorem famW_nlBetaAss (hd4 : 4 ≤ d) :
    ∃ c : ℝ, (famW (by omega : 1 ≤ d)).NlBetaAss_52m (thWb d) (thW d) {0} {0} ((d : ℝ) - 1 / 8) ((d : ℝ) + 1)
      (fun _ => 2) d (fun θ _ ω a => mD2ℓ θ ω a) c (CW d) := by
  have hd : 1 ≤ d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4' : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  set P := famW hd with hPdef
  have hM := famW_maternOn hd
  have hβ0 : 0 < P.β0 := by rw [famW_β0]; linarith
  -- separation, Gram and identifiability constants
  obtain ⟨cs, hcs, hsep⟩ := hM.sep_52t (H := ({0} : Set (P2Vec 0))) (by omega) (thWb_sub d) (au := 2)
    (B := d + 1) (by rw [famW_ϑ0]; norm_num) hβ0 (fun θ hθ => by
      have h := mem_thWb.1 hθ
      refine ⟨by linarith [h.2.1.2], ?_⟩
      rw [abs_le]; constructor <;> linarith [h.2.2.1, h.2.2.2])
  obtain ⟨cg, hcg, hgram⟩ := hM.gram_52t hd4 hβ0
  set c : ℝ := min (min (cTw d) cs) (min cg (d ^ 2 / max 1 1 ^ 2))
  have hcTw : 0 < cTw d := by unfold cTw; positivity
  have hc0 : 0 < c := lt_min (lt_min hcTw hcs) (lt_min hcg (by positivity))
  have hc1 : c ≤ cTw d := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ cs := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ cg := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ d ^ 2 / max 1 1 ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hCW0 : 0 ≤ CW d := by unfold CW; positivity
  have hC100 : 100 * ((d : ℝ) + 2) ≤ CW d := by
    unfold CW
    have : 0 ≤ Real.exp 1 * (2 / min (7 / 8 : ℝ) 1) ^ ((d : ℝ) + 1) := by positivity
    linarith
  have hthW : ∀ θ ∈ thW d, (7 / 8 : ℝ) ≤ θ 1 ∧ θ 1 ≤ 2 ∧ 0 ≤ θ 2 ∧ θ 2 ≤ d + 1 ∧ -1 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ |θ 2| ≤ d + 1 :=
    fun θ hθ => by
      have h := mem_thW.1 hθ
      refine ⟨h.2.1.1.le, h.2.1.2.le, by linarith [h.2.2.1], h.2.2.2.le, h.1.1.le, h.1.2.le, ?_⟩
      rw [abs_le]; constructor <;> linarith [h.2.2.1, h.2.2.2]
  refine ⟨c, ?_⟩
  exact {
    box := ⟨_, _, rfl⟩
    mem_int := by
      rw [famW_ϑ0, thWb, ← Set.pi_univ_Icc, mem_interior_iff_mem_nhds]
      refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;> fin_cases i <;> simp <;> norm_num
    sub := thWb_sub d
    isOpen' := thW_open d
    convex' := convex_pi fun _ _ => convex_Ioo _ _
    bdd' := (Metric.isBounded_Icc ![-1, 7 / 8, (d : ℝ) - 1 / 8] ![1, 2, (d : ℝ) + 1]).subset fun θ hθ => by
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      have h := mem_thW.1 hθ
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2]
    βrange := fun θ hθ => by
      have h := mem_thW.1 hθ
      rw [famW_iβ]; exact ⟨h.2.2.1.le, h.2.2.2.le⟩
    βlo_gt := by linarith
    Hcpt := isCompact_singleton
    Hconv := convex_singleton _
    η0mem := rfl
    c_pos := hc0
    twoSided := fun θ hθ η _ ω => by
      obtain ⟨ha1, ha2, hb0, hb1, ht0, ht1, -⟩ := hthW θ hθ
      have h := hM.twoSided_52t (al := 7 / 8) (au := 2) (βu := d + 1) (τl := -1) (τu := 1) (by norm_num) hθ ha1
        ha2 hb0 hb1 ht0 ht1 η ω
      have hm : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by positivity
      constructor
      · refine le_trans ?_ h.1
        exact mul_le_mul_of_nonneg_right hc1 hm
      · refine h.2.trans (mul_le_mul_of_nonneg_right ?_ hm)
        unfold CW
        have : 0 ≤ 100 * ((d : ℝ) + 2) := by positivity
        linarith
    γ_nonneg := fun _ => by norm_num
    γ_le := fun _ => by linarith
    Fβ := fun θ hθ η _ ω => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hthW θ hθ
      refine ((hM.F1_52t (al := 7 / 8) (by norm_num) hθ ha1 hB η ω).1).trans ?_
      have h1 : |1 - θ 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h2 : |1 - θ 1| / min 1 (7 / 8 : ℝ) ≤ 8 / 7 := by
        rw [show min 1 (7 / 8 : ℝ) = 7 / 8 by norm_num, div_le_iff₀ (by norm_num)]; linarith
      linarith
    Fj := fun θ hθ η _ j hj1 hj2 ω => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hthW θ hθ
      refine ((hM.F1_52t (al := 7 / 8) (by norm_num) hθ ha1 hB η ω).2 j hj1 hj2).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (MLEJets.NlBeta.NlBetaFamily.wP_nonneg _ _)
      norm_num; nlinarith
    D2 := fun θ hθ η _ ω a => hM.D2_52t hθ η ω a
    F2jk := fun θ hθ η _ ω j k hj1 hj2 hk1 hk2 => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hthW θ hθ
      refine (((hM.F2_52t (al := 7 / 8) (by norm_num) ha1 hB ω).1 j k hj1 hj2 hk1 hk2)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (MLEJets.NlBeta.NlBetaFamily.wP_nonneg _ _) (MLEJets.NlBeta.NlBetaFamily.wP_nonneg _ _))
      norm_num; nlinarith
    F2jβ := fun θ hθ η _ ω j hj1 hj2 => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hthW θ hθ
      obtain ⟨h1, h2⟩ := (hM.F2_52t (al := 7 / 8) (by norm_num) ha1 hB ω).2.1 j hj1 hj2
      have hw := MLEJets.NlBeta.NlBetaFamily.wP_nonneg (2 : ℝ) ω
      have hk : 2 * (1 + 1 / (7 / 8 : ℝ)) ≤ CW d := by norm_num; linarith
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hk hw), h2.trans (mul_le_mul_of_nonneg_right hk hw)⟩
    F2ββ := fun θ hθ η _ ω => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hthW θ hθ
      rw [(hM.F2_52t (al := 7 / 8) (by norm_num) ha1 hB ω).2.2, abs_zero]; exact hCW0
    D2cont := fun η _ ω a => mD2ℓ_continuousOn_52t (fun θ hθ => hM.a_pos θ hθ) ω a
    nuis := ⟨1, 0, maternJet_nuisScoreBound_52t _ _ _ _ 0 1 d _ _ _ _ 0 (convex_singleton _) le_rfl rfl
      (fun η hη => by rw [hη, sub_self, norm_zero]) (γ' := d) (by linarith) zero_le_one⟩
    nuisMixed := fun η hη ω a => by
      obtain ⟨G, hG, hGn⟩ := maternJet_nuisMixed_52t (d := d) _ _ _ _ 0 1 d _ _ _ _ 0 (H' := ({0} : Set (P2Vec 0)))
        (γ' := d) (C := CW d) hCW0 η hη ω a
      exact ⟨G, hG, hGn⟩
    gradω := fun θ hθ η _ ω => by
      obtain ⟨ha1, -, hb0, hb1, -, -, -⟩ := hthW θ hθ
      obtain ⟨G, hG, hGn⟩ := hM.gradω_52t (al := 7 / 8) (by norm_num) hθ ha1 η ω
      refine ⟨G, hG, hGn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
      rw [abs_of_nonneg hb0]; norm_num; nlinarith
    nondeg_b := Eventually.of_forall fun K j hj1 hj2 => by
      have h := hM.nondeg_b_52t hβ0 K j hj1 hj2
      have e : P.ϑ0 2 ^ 2 / max (P.ϑ0 1) 1 ^ 2 = d ^ 2 / max 1 1 ^ 2 := by rw [famW_ϑ0]; simp
      rw [e] at h
      refine le_trans (mul_le_mul_of_nonneg_right hc4 (integral_nonneg fun ω => sq_nonneg _)) h
    gram := hgram.mono fun K hK v => by
      have e1 : ∀ a ω, P.gramSys_52m K a ω = MaternOn_52t.gs_52t P K a ω := fun a ω => rfl
      have e2 : (NlBetaFamily.bandK_52m (d := d) K) = bandK K := rfl
      simp only [e1, e2]
      refine le_trans ?_ (hK v)
      refine mul_le_mul_of_nonneg_right hc3 (Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _)
        (integral_nonneg fun ω => sq_nonneg _))
    sep := hsep.mono fun K hK θ hθ η hη hβ a => le_trans (mul_le_mul_of_nonneg_right hc2 (by positivity))
      (hK θ hθ η hη hβ a)
    nearID := fun C0 => by
      obtain ⟨c', C1, hc', hC1, hev⟩ := hM.nearID_52t hd4 (thWb_sub d) (al := 15 / 16) (au := 3 / 2) (T := 1)
        (by norm_num) hβ0 (by rw [famW_ϑ0]; norm_num) (fun θ hθ => by
          have h := mem_thWb.1 hθ
          refine ⟨h.2.1.1, h.2.1.2, ?_⟩
          rw [famW_ϑ0]; simp only [Matrix.cons_val_zero, sub_zero]
          rw [abs_le]; constructor <;> linarith [h.1.1, h.1.2]) C0
      refine ⟨c', C1, hc', hC1, hev.mono fun K hK θ hθ hβ => ?_⟩
      have e : P.QK_52m (fun _ => 2) K θ = QK (d := d) K P.ϑ0 θ := by
        simp only [hPdef, NlBetaFamily.QK_52m, QK, NlBetaFamily.centK_52m, centK, NlBetaFamily.envK_52m, envK,
          famW_iτ, famW_iβ, famW_β0, famW_ϑ0]
        refine Finset.sum_congr rfl fun x _ => ?_
        fin_cases x <;> simp
      rw [e]; exact hK θ hθ hβ }

lemma abs_log_le_log_two {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : |Real.log x| ≤ Real.log 2 := by
  have hx : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this
    linarith
  · exact Real.log_le_log hx h2

open MLEJets.Part1Lower in
set_option maxHeartbeats 4000000 in
/-- **The hypotheses of `NlBetaAss_52m.corFar_c_53h` are jointly satisfiable**: `cor:far`(c) for the Matérn
`(τ, a, β)` instance (`d ≥ 4`, `Θ = thWb`, `Θ' = thW`), on the cube design `cubePt d (n+1)` of `[0,1]^d`, with
`Lₙ = log N_n`, any positive norming `Δ`, `S = [σ₀²/2, 2σ₀²]`, `κ₀ = log 2` and any atoms. -/
theorem corFar_c_witness (hd4 : 4 ≤ d) (Δ : ℕ → Fin (3 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A : P2Atoms (3 + 1) 0 (fun n => n + 1)) :
    P2FarBound (((famW (by omega : 1 ≤ d)).noisyCov (fun n => Lsc (famW (by omega : 1 ≤ d)).β0 (n + 1))
        (fun n => n + 1) (fun n => cubePt d (n + 1)) Δ hΔ σ0sq hσ).toModel A)
      (P2far (((famW (by omega : 1 ≤ d)).noisyCov (fun n => Lsc (famW (by omega : 1 ≤ d)).β0 (n + 1))
        (fun n => n + 1) (fun n => cubePt d (n + 1)) Δ hΔ σ0sq hσ).toModel A)
        (Fin.castSucc (famW (by omega : 1 ≤ d)).iβ) (fun n => Lsc (famW (by omega : 1 ≤ d)).β0 (n + 1)) 2
        ((famW (by omega : 1 ≤ d)).noisyRawSet_52m (fun n => Lsc (famW (by omega : 1 ≤ d)).β0 (n + 1)) Δ σ0sq
          (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))) {(famW (by omega : 1 ≤ d)).η0}) := by
  have hd : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := famW_nlBetaAss hd4
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d (n + 1) i) y ≤
      √(d : ℝ) * max (((n + 1 : ℕ) : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ))) := Eventually.of_forall fun n => by
    have hm : max (((n + 1 : ℕ) : ℕ) : ℝ) 1 = ((n + 1 : ℕ) : ℝ) := max_eq_left (by exact_mod_cast Nat.le_add_left 1 n)
    rw [hm]
    exact cubePt_fill hd0 (Nat.le_add_left 1 n)
  exact h.corFar_c_53h hd (fun n => Lsc (famW hd).β0 (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1)) Δ hΔ
    σ0sq hσ (fun n => rfl) (tendsto_add_atTop_nat 1) hS hSκ unitCube_interior_nonempty
    (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill A

end MLEJets.Bridge.MaternNlBetaR53h
