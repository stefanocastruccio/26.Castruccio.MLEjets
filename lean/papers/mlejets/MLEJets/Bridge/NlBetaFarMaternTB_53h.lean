import MLEJets.Bridge.NlBetaFarMatern_53h
import MLEJets.Bridge.P2CRawPartC_51m

/-!
# Satisfiability of the full hypothesis set of `nlbeta_c_paper_53h`: the Matérn `(τ, β)` instance

The Matérn family with the range fixed at the truth `a₀ = 1`: `ℓ_{(τ,β)}(ω) = τ − β log(1 + |ω|²)`, obtained from the
`(τ, a, β)` instance `famW` of `NlBetaFarMatern_53h` through the embedding `(τ, β) ↦ (τ, 1, β)` (`d ≥ 4`, truth
`(0, d)`, inert nuisance, `r = 0`). Every field of `NlBetaAss_52m` and `QuNearF3w` is transferred from `famW`
(`famW_nlBetaAss`, `famW_quNearF3w`) along the embedding (the range coordinate contributes `0` to `Q^{(K)}`, and the
`(τ, β)` Gram system is the corresponding sub-system).

* `embL`, `emb`, `fam2W`, `th2W`, `th2Wb`;
* **`fam2W_nlBetaAss`**, **`fam2W_quNearF3w`**;
* **`nlbeta_c_paper_witness_53h`**: the conclusion of `nlbeta_c_paper_53h` for this instance on the cube design
  `cubePt d (n+1)` of `[0,1]^d` (`Lₙ = log N_n`, `S = [σ₀²/2, 2σ₀²]`, `κ₀ = log 2`, LPR degree `m = 4d`, design atoms
  `trivDesign`): every hypothesis of `nlbeta_c_paper_53h` is discharged, so the hypothesis set is jointly satisfiable.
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

/-- The linear part of the embedding: `v ↦ (v₀, 0, v₁)`. -/
def embL : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0, ContinuousLinearMap.proj 1]

lemma embL_apply (v : Fin 2 → ℝ) : embL v = ![v 0, 0, v 1] := by
  ext i; fin_cases i <;> simp [embL]

/-- The embedding `(τ, β) ↦ (τ, 1, β)`. -/
def emb (θ : Fin 2 → ℝ) : Fin 3 → ℝ := ![θ 0, 1, θ 1]

lemma emb_eq (θ : Fin 2 → ℝ) : emb θ = ![0, 1, 0] + embL θ := by
  ext i; fin_cases i <;> simp [emb, embL_apply]

lemma hasFDerivAt_emb (θ : Fin 2 → ℝ) : HasFDerivAt emb embL θ :=
  (embL.hasFDerivAt.const_add ![0, 1, 0]).congr_of_eventuallyEq (Eventually.of_forall fun t => emb_eq t)

lemma continuous_emb : Continuous emb := (hasFDerivAt_emb · |>.continuousAt) |> continuous_iff_continuousAt.2

/-- The coordinate map `τ ↦ τ`, `β ↦ β`. -/
def ι : Fin 2 → Fin 3 := ![0, 2]

lemma embL_single (a : Fin 2) : embL (Pi.single a 1) = Pi.single (ι a) 1 := by
  rw [embL_apply]; ext i; fin_cases a <;> fin_cases i <;> simp [ι]

lemma dist_emb_le (t θ : Fin 2 → ℝ) : dist (emb t) (emb θ) ≤ dist t θ := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  fin_cases i
  · exact dist_le_pi_dist t θ 0
  · simp [emb]
  · exact dist_le_pi_dist t θ 1

/-- **The Matérn `(τ, β)` family** (range fixed at `a₀ = 1`). -/
def fam2W (hd : 1 ≤ d) : NlBetaFamily 2 0 d where
  ℓ θ η ω := (famW hd).ℓ (emb θ) η ω
  Dℓ θ η ω := ((famW hd).Dℓ (emb θ) η ω).comp embL
  ϑ0 := ![0, (d : ℝ)]
  η0 := 0
  iτ := 0
  iβ := 1
  τβ := by decide
  β0 := d
  β0_eq := by simp
  dim_lt := hdW hd
  d1 θ η ω := ((famW hd).d1 (emb θ) η ω).comp θ (hasFDerivAt_emb θ)
  meas θ η := (famW hd).meas _ _
  measD θ η a := (famW hd).measurable_Dℓ (emb θ) η (embL (Pi.single a 1))
  even θ η ω := (famW hd).even _ _ _
  c0 := (famW hd).c0
  C0 := (famW hd).C0
  c0_pos := (famW hd).c0_pos
  lo ω := (famW hd).lo ω
  hi ω := (famW hd).hi ω
  score_τ θ η ω := by
    show (famW hd).Dℓ (emb θ) η ω (embL (Pi.single 0 1)) = 1
    rw [embL_single]; exact (famW hd).score_τ _ _ _
  Cβ := (famW hd).Cβ
  score_β ω := by
    show |(famW hd).Dℓ (emb ![0, (d : ℝ)]) 0 ω (embL (Pi.single 1 1)) + _| ≤ _
    rw [embL_single]; exact (famW hd).score_β ω
  locDom θ η := by
    obtain ⟨ε, hε, K, s', hs', hK⟩ := (famW hd).locDom (emb θ) η
    refine ⟨ε, hε, K, s', hs', fun t ht ω => ⟨(hK (emb t) ?_ ω).1, fun a => ?_⟩⟩
    · rw [mem_ball] at ht ⊢; exact (dist_emb_le t θ).trans_lt ht
    · show |(famW hd).Dℓ (emb t) η ω (embL (Pi.single a 1))| ≤ _
      rw [embL_single]
      have hm : emb t ∈ ball (emb θ) ε := by rw [mem_ball] at ht ⊢; exact (dist_emb_le t θ).trans_lt ht
      exact (hK (emb t) hm ω).2 (ι a)

lemma fam2W_iτ (hd : 1 ≤ d) : (fam2W hd).iτ = 0 := rfl
lemma fam2W_β0 (hd : 1 ≤ d) : (fam2W hd).β0 = d := rfl
lemma fam2W_ϑ0 (hd : 1 ≤ d) : (fam2W hd).ϑ0 = ![0, (d : ℝ)] := rfl
lemma fam2W_iβ (hd : 1 ≤ d) : (fam2W hd).iβ = 1 := rfl
lemma fam2W_Dℓ (hd : 1 ≤ d) (θ : Fin 2 → ℝ) (η : P2Vec 0) (ω : E) (a : Fin 2) :
    (fam2W hd).Dℓ θ η ω (Pi.single a 1) = (famW hd).Dℓ (emb θ) η ω (Pi.single (ι a) 1) := by
  show (famW hd).Dℓ (emb θ) η ω (embL (Pi.single a 1)) = _
  rw [embL_single]

/-- `Θ'`: `(−1, 1) × (d − 1/8, d + 1)`. -/
def th2W (d : ℕ) : Set (Fin 2 → ℝ) :=
  Set.pi univ fun i => Ioo (![-1, (d : ℝ) - 1 / 8] i) (![1, (d : ℝ) + 1] i)

/-- `Θ`: `[−½, ½] × [d − 1/16, d + ½]`. -/
def th2Wb (d : ℕ) : Set (Fin 2 → ℝ) := Icc ![-1 / 2, (d : ℝ) - 1 / 16] ![1 / 2, (d : ℝ) + 1 / 2]

lemma mem_th2W {θ : Fin 2 → ℝ} : θ ∈ th2W d ↔ (-1 < θ 0 ∧ θ 0 < 1) ∧ ((d : ℝ) - 1 / 8 < θ 1 ∧ θ 1 < d + 1) := by
  simp only [th2W, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Fin.forall_fin_succ]
  simp

lemma mem_th2Wb {θ : Fin 2 → ℝ} : θ ∈ th2Wb d ↔
    (-1 / 2 ≤ θ 0 ∧ θ 0 ≤ 1 / 2) ∧ ((d : ℝ) - 1 / 16 ≤ θ 1 ∧ θ 1 ≤ d + 1 / 2) := by
  simp only [th2Wb, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
  simp
  tauto

lemma emb_mem {θ : Fin 2 → ℝ} (hθ : θ ∈ th2W d) : emb θ ∈ thW d := by
  rw [mem_th2W] at hθ; rw [mem_thW]
  exact ⟨hθ.1, ⟨by norm_num [emb], by norm_num [emb]⟩, hθ.2⟩

lemma emb_memb {θ : Fin 2 → ℝ} (hθ : θ ∈ th2Wb d) : emb θ ∈ thWb d := by
  rw [mem_th2Wb] at hθ; rw [mem_thWb]
  exact ⟨hθ.1, ⟨by norm_num [emb], by norm_num [emb]⟩, hθ.2⟩

lemma th2Wb_sub (d : ℕ) : th2Wb d ⊆ th2W d := by
  intro θ hθ
  rw [mem_th2Wb] at hθ
  rw [mem_th2W]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hθ.1.1, hθ.1.2, hθ.2.1, hθ.2.2]

set_option maxHeartbeats 4000000 in
/-- **`NlBetaAss_52m` for the Matérn `(τ, β)` instance** (`d ≥ 4`). -/
theorem fam2W_nlBetaAss (hd4 : 4 ≤ d) :
    ∃ c : ℝ, (fam2W (by omega : 1 ≤ d)).NlBetaAss_52m (th2Wb d) (th2W d) {0} {0} ((d : ℝ) - 1 / 8) ((d : ℝ) + 1)
      (fun _ => 2) d (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL) c (CW d) := by
  have hd : 1 ≤ d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c, h3⟩ := famW_nlBetaAss hd4
  refine ⟨c, ?_⟩
  exact {
    box := ⟨_, _, rfl⟩
    mem_int := by
      show ![(0 : ℝ), d] ∈ interior (th2Wb d)
      rw [th2Wb, ← Set.pi_univ_Icc, mem_interior_iff_mem_nhds]
      refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;> fin_cases i <;> simp <;> norm_num
    sub := th2Wb_sub d
    isOpen' := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    convex' := convex_pi fun _ _ => convex_Ioo _ _
    bdd' := (Metric.isBounded_Icc ![-1, (d : ℝ) - 1 / 8] ![1, (d : ℝ) + 1]).subset fun θ hθ => by
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      have h := mem_th2W.1 hθ
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    βrange := fun θ hθ => by
      have h := mem_th2W.1 hθ
      rw [fam2W_iβ]; exact ⟨h.2.1.le, h.2.2.le⟩
    βlo_gt := by linarith
    Hcpt := isCompact_singleton
    Hconv := convex_singleton _
    η0mem := rfl
    c_pos := h3.c_pos
    twoSided := fun θ hθ η hη ω => h3.twoSided (emb θ) (emb_mem hθ) η hη ω
    γ_nonneg := fun _ => by norm_num
    γ_le := fun _ => by have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
                        linarith
    Fβ := fun θ hθ η hη ω => by
      rw [fam2W_iβ, fam2W_Dℓ]; exact h3.Fβ (emb θ) (emb_mem hθ) η hη ω
    Fj := fun θ hθ η hη j hj1 hj2 ω => by
      rw [fam2W_iτ] at hj1; rw [fam2W_iβ] at hj2
      exact absurd hj2 (by fin_cases j <;> simp_all)
    D2 := fun θ hθ η hη ω a => by
      have h := (h3.D2 (emb θ) (emb_mem hθ) η hη ω (ι a)).comp θ (hasFDerivAt_emb θ)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show (fam2W hd).Dℓ t η ω (Pi.single a 1) = (famW hd).Dℓ (emb t) η ω (Pi.single (ι a) 1)
      exact fam2W_Dℓ hd t η ω a
    F2jk := fun θ hθ η hη ω j k hj1 hj2 => by
      rw [fam2W_iτ] at hj1; rw [fam2W_iβ] at hj2
      exact absurd hj2 (by fin_cases j <;> simp_all)
    F2jβ := fun θ hθ η hη ω j hj1 hj2 => by
      rw [fam2W_iτ] at hj1; rw [fam2W_iβ] at hj2
      exact absurd hj2 (by fin_cases j <;> simp_all)
    F2ββ := fun θ hθ η hη ω => by
      show |(mD2ℓ (emb θ) ω (ι 1)) (embL (Pi.single 1 1))| ≤ CW d
      rw [embL_single]; exact h3.F2ββ (emb θ) (emb_mem hθ) η hη ω
    D2cont := fun η hη ω a => by
      have h := (h3.D2cont η hη ω (ι a)).comp continuous_emb.continuousOn (fun θ hθ => emb_mem hθ)
      exact h.clm_comp continuousOn_const
    nuis := ⟨1, 0, { gt := by linarith
                     convex := convex_singleton _
                     sub := le_rfl
                     mem := rfl
                     bd := fun η hη => by
                       rw [hη]; show ‖(0 : P2Vec 0) - 0‖ ≤ 0; simp
                     deriv := fun η hη ω => ⟨0, hasFDerivWithinAt_const _ _ _, by
                       rw [norm_zero]; exact mul_nonneg zero_le_one (MLEJets.NlBeta.NlBetaFamily.wP_nonneg _ _)⟩ }⟩
    nuisMixed := fun η hη ω a => ⟨0, hasFDerivWithinAt_const _ _ _, by
      rw [norm_zero]; exact mul_nonneg (by unfold CW; positivity) (MLEJets.NlBeta.NlBetaFamily.wP_nonneg _ _)⟩
    gradω := fun θ hθ η hη ω => h3.gradω (emb θ) (emb_mem hθ) η hη ω
    nondeg_b := Eventually.of_forall fun K j hj1 hj2 => by
      rw [fam2W_iτ] at hj1; rw [fam2W_iβ] at hj2
      exact absurd hj2 (by fin_cases j <;> simp_all)
    gram := h3.gram.mono fun K hK v => by
      have hv := hK ![v 0, 0, v 1]
      have e0 : ∀ ω : E, (fam2W hd).gramSys_52m K 0 ω = (famW hd).gramSys_52m K 0 ω := fun ω => by
        simp [NlBetaFamily.gramSys_52m, fam2W_iτ, famW_iτ]
      have e1 : ∀ ω : E, (fam2W hd).gramSys_52m K 1 ω = (famW hd).gramSys_52m K 2 ω := fun ω => by
        have h1 : (fam2W hd).gramSys_52m K 1 ω = (fam2W hd).sβK_52m K ω := by
          simp [NlBetaFamily.gramSys_52m, fam2W_iτ, fam2W_iβ]
        have h2 : (famW hd).gramSys_52m K 2 ω = (famW hd).sβK_52m K ω := by
          simp [NlBetaFamily.gramSys_52m, famW_iτ, famW_iβ]
        rw [h1, h2]
        simp only [NlBetaFamily.sβK_52m]
        rw [fam2W_iβ, fam2W_Dℓ]
        rfl
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hv ⊢
      simp only [e0, e1]
      simpa using hv
    sep := h3.sep.mono fun K hK θ hθ η hη hβ a => hK (emb θ) (emb_memb hθ) η hη hβ a
    nearID := fun C0 => by
      obtain ⟨c', C1, hc', hC1, hev⟩ := h3.nearID C0
      refine ⟨c', C1, hc', hC1, hev.mono fun K hK θ hθ hβ => ?_⟩
      have e : (fam2W hd).QK_52m (fun _ => 2) K θ = (famW hd).QK_52m (fun _ => 2) K (emb θ) := by
        simp only [NlBetaFamily.QK_52m, Fin.sum_univ_three, Fin.sum_univ_two, NlBetaFamily.centK_52m,
          NlBetaFamily.envK_52m, fam2W_iτ, fam2W_iβ, famW_iτ, famW_iβ]
        simp [emb, famW_ϑ0, famW_β0, fam2W_ϑ0, fam2W_β0]
      rw [e]; exact hK (emb θ) (emb_memb hθ) hβ }

/-- **`QuNearF3w` for the Matérn `(τ, β)` instance.** -/
theorem fam2W_quNearF3w (hd : 1 ≤ d) : ∃ CG, (fam2W hd).QuNearF3w (th2W d) (fun _ => 2) CG := by
  obtain ⟨CG, h⟩ := famW_quNearF3w hd
  have hf : ∀ θ a, (fun ω' => (fam2W hd).Dℓ θ (fam2W hd).η0 ω' (Pi.single a 1)) =
      fun ω' => (famW hd).Dℓ (emb θ) (famW hd).η0 ω' (Pi.single (ι a) 1) := fun θ a => funext fun ω' =>
    fam2W_Dℓ hd θ _ ω' a
  refine ⟨CG, ⟨h.nonneg, fun θ hθ a ω hω => ?_, fun θ hθ ω hω => ?_, fun θ hθ j hj1 hj2 => ?_⟩⟩
  · rw [hf]; exact h.diffs (emb θ) (emb_mem hθ) (ι a) ω hω
  · rw [hf]; exact h.gradβ (emb θ) (emb_mem hθ) ω hω
  · rw [fam2W_iτ] at hj1; rw [fam2W_iβ] at hj2
    exact absurd hj2 (by fin_cases j <;> simp_all)

lemma closeExp_witness (hd : 1 ≤ d) : GaussianLean.Taper.closeExp d (4 * d) < 1 - d / (2 * (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (d : ℝ) / (2 * d) = 1 / 2 := by field_simp
  rw [e]
  unfold GaussianLean.Taper.closeExp
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  linarith

open MLEJets.Part1Lower MLEJets.NlBeta.NlBetaFamily in
set_option maxHeartbeats 4000000 in
/-- **The full hypothesis set of `nlbeta_c_paper_53h` is satisfiable**: its conclusion for the Matérn `(τ, β)`
instance `fam2W` (`d ≥ 4`, `Θ = th2Wb`, `Θ' = th2W`), the cube design `cubePt d (n+1)` on `[0,1]^d`,
`Lₙ = log N_n`, `S = [σ₀²/2, 2σ₀²]`, `κ₀ = log 2`, LPR degree `m = 4d`, design atoms `trivDesign`, every
`σ₀² > 0`, atoms `A₀`, `w_N ≥ 0`, `C_n ≥ 0`, `κ > log 2` and `C_s` large: every maximiser of the likelihood over
`Uₙ × {η₀}` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem nlbeta_c_paper_witness_53h (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (2 + 1) 0 (fun n => n + 1)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ uh eh, ((fam2W hd).modelG_52m (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL)
        (fun _ => GaussianLean.R1.wP 2) (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ κ Cs A0 wN Cn).IsMax
      ((fam2W hd).modelG_52m (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL)
        (fun _ => GaussianLean.R1.wP 2) (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ κ Cs A0 wN Cn).L
      ((fam2W hd).noisyRawSet_52m (fun n => Lsc (d : ℝ) (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq) σ0sq (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq)))
      {(fam2W hd).η0} uh eh →
    ((fam2W hd).modelG_52m (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL)
        (fun _ => GaussianLean.R1.wP 2) (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ κ Cs A0 wN Cn).Expand uh (fam2W hd).η0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := fam2W_nlBetaAss hd4
  obtain ⟨CG, hF3⟩ := fam2W_quNearF3w hd
  have h2 : ∀ b : Fin 2, b = (fam2W hd).iτ ∨ b = (fam2W hd).iβ := fun b => by
    rw [fam2W_iτ, fam2W_iβ]; fin_cases b <;> simp
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d (n + 1) i) y ≤
      √(d : ℝ) * max (((n + 1 : ℕ) : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ))) := Eventually.of_forall fun n => by
    have hm : max (((n + 1 : ℕ) : ℕ) : ℝ) 1 = ((n + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.le_add_left 1 n)
    rw [hm]
    exact cubePt_fill hd0 (Nat.le_add_left 1 n)
  obtain ⟨Cs0, hmain⟩ := nlbeta_c_paper_53h (fun n => Lsc (d : ℝ) (n + 1)) (fun n => n + 1)
    (fun n => cubePt d (n + 1)) (fun θ _ ω a => (mD2ℓ (emb θ) ω (ι a)).comp embL) σ0sq hσ h hF3 h2 hS hSκ
    (fun n => rfl) (tendsto_add_atTop_nat 1)
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn => ?_⟩
  have hβm : 2 * (fam2W hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 := by
    rw [fam2W_β0]; push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hcl : GaussianLean.Taper.closeExp d (4 * d) < 1 - d / (2 * (fam2W hd).β0) := by rw [fam2W_β0]; exact closeExp_witness hd
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd unitCube_bounded (fun n j => cubePt_mem j)
    (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) unitCube_interior_nonempty (4 * d) (by omega) hβm hcl
    (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill trivial (Or.inl trivial)

end MLEJets.Bridge.MaternNlBetaR53h
