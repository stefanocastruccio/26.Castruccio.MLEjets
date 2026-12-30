import MLEJets.Bridge.SemiparPaperF
import MLEJets.Bridge.P1MainWitness

/-!
# `thm:semipar`, branch (i): a non-vacuity witness

Working family `instLocal1` (`log f_{τ,η}(ω) = τ + ηw_{γ'}(ω) − s log(1+|ω|)`, `d = 1`, `s > 1`, `2γ' > 1`,
`τ₀ = η₀ = 0`), deviation `h*(ω) = w_{γ'}(ω)/2` (nonzero at every frequency, so the truth
`f⋆ = f_{0,0}(1 + w_{γ'}/2)` is not in the working family's slice through `η₀`), grid `{j/(n+1)} ⊂ D = [-1,1]`,
`Θ = H = [-1/2,1/2]`, `R = 2`, `η* = 0`, pilot `T̃ = 0`, `Î = Iₙ(0,(η*,0))`.

* `wHs`: the deviation (`HStar`); `wHs_ne`: `h* ≠ 0` everywhere.
* **`semipar_witness`**: every hypothesis of `semipar_paper_F` holds (`ass:info` and `ass:ident` for the `h*`-model at
  the truth are **derived**, not assumed: `infoAss_unit_ret`, `klG_ret_ge` on the augmented family), and hence its
  conclusion (a)–(c).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

section Witness

variable (s γ' : ℝ) (hs : (1 : ℝ) < s) (hγ' : (1 : ℝ) < 2 * γ')

/-- The deviation `h*(ω) = w_{γ'}(|ω|)/2`: `|h*| ≤ w_{γ'}/2`, `1 + h* ≥ 1`. -/
noncomputable def wHs : HStar 1 (wP s γ' hs hγ').γ' where
  h ω := wN γ' ‖ω‖ / 2
  C := 1 / 2
  c := 1
  meas := by unfold wN; fun_prop
  even ω := by rw [norm_neg]
  c_pos := one_pos
  bd ω := by
    show |wN γ' ‖ω‖ / 2| ≤ 1 / 2 * wN γ' ‖ω‖
    rw [abs_of_nonneg (by have := wN_nonneg γ' ‖ω‖; positivity)]; ring_nf; rfl
  lo ω := by have := wN_nonneg γ' ‖ω‖; linarith [show 0 ≤ wN γ' ‖ω‖ / 2 by positivity]

lemma wHs_ne (ω : EuclideanSpace ℝ (Fin 1)) : (wHs s γ' hs hγ').h ω ≠ 0 := by
  show wN γ' ‖ω‖ / 2 ≠ 0
  have : 0 < wN γ' ‖ω‖ := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- The augmented witness family. -/
noncomputable abbrev wPA : P1ScoreLocal' 1 (ℝ × ℝ) 1 := (wP s γ' hs hγ').aug (wHs s γ' hs hγ')

/-- Its `retΘ` retraction data (`Θ = [-1/2,1/2]`). -/
noncomputable abbrev wDA : (wPA s γ' hs hγ').toLocal.RetData :=
  P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (wPA s γ' hs hγ')) wΘ_compact wΘ_convex
    (wΘ_U s γ' hs hγ') (mem_of_mem_nhds (wΘ_nhds s γ' hs hγ'))

/-- The `retΘ` extension of the augmented witness family, `R = 2`. -/
noncomputable abbrev wPAe : P1ScoreFamily 1 (ℝ × ℝ) 1 := (wDA s γ' hs hγ').extend 2 two_pos

/-- The model of `thm:semipar` on the witness (the augmented experiment: nuisance `(η,t)`, truth `(0,1)`). -/
noncomputable abbrev wSM :=
  P1ScoreFamily.model (wPAe s γ' hs hγ') (fun n => n + 1) gridDesign1 gridDesign1_injective wΘ (closedBall 0 1)
    (P1ScoreFamily.fieldO (wPAe s γ' hs hγ') _ gridDesign1 gridDesign1_injective (closedBall 0 1))
    (P1ScoreFamily.trG (wPAe s γ' hs hγ') _ gridDesign1 gridDesign1_injective)
    (P1ScoreFamily.klG (wPAe s γ' hs hγ') _ gridDesign1 gridDesign1_injective)
    (P1ScoreFamily.klM' (wPAe s γ' hs hγ') _ gridDesign1 gridDesign1_injective)

/-- **`thm:semipar` (a)–(c), branch (i), non-vacuity**: on the witness every hypothesis of `semipar_paper_F` holds
— with `ass:info` and `ass:ident` (KL part) for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` derived — and so does its
conclusion. -/
theorem semipar_witness :
    let P := wP s γ' hs hγ'
    let M := wSM s γ' hs hγ'
    let Ihat : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin 1) (Fin 1) ℝ := fun n _ => M.E.I n 0 (0, 0)
    let T : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ := fun _ _ => 0
    -- the hypotheses (the paper's)
    ((∀ ω, (wHs s γ' hs hγ').h ω ≠ 0) ∧ P.ScoreC2 ∧ (∀ a, 2 * P.γ a ≤ (1 : ℕ)) ∧ InfoAss M ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ M.Uθ n, c * ‖u‖ ^ 2 - C ≤ M.R.kl₁ n u) ∧
      wH ⊆ P.H' ∧ wH ⊆ ball P.η0 2) ∧
    -- (a)
    (LANAt M.E M.E.η₀ ∧
      (∀ i j, Tendsto (fun n => M.E.Γ n ((0 : ℝ), (0 : ℝ)) i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n (0, 0) ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E (0, 0))) ∧
    -- (b)
    (LamMinimaxAt M.E M.E.η₀ ∧
      (∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin 1) (Fin 1) ℝ), StrictMono φ ∧
        Tendsto (fun k => M.E.Γ (φ k) M.E.η₀) atTop (𝓝 Γ) ∧ Γ.PosDef) ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin 1) (Fin 1) ℝ), StrictMono φ →
        (Tendsto (fun k => M.E.Γ (φ k) (0, 0)) atTop (𝓝 Γ) ↔
          Tendsto (fun k => M.E.Γ (φ k) M.E.η₀) atTop (𝓝 Γ))) ∧
    -- (c)
    (∀ H₁ ∈ ({{((0 : ℝ), (0 : ℝ))}, wH ×ˢ {0}} : Set (Set (ℝ × ℝ))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 1 → ℝ) × (ℝ × ℝ),
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ExpandsUnder M.E (fun n ω => (S n ω).1) M.E.η₀ M.E.η₀ ∧
      AttainsAt M.E (fun n ω => (S n ω).1) M.E.η₀) ∧
    ((∀ n, Measurable (oneStepEst M.E.sc Ihat T (0, 0) n)) ∧
      ExpandsUnder M.E (oneStepEst M.E.sc Ihat T (0, 0)) M.E.η₀ M.E.η₀ ∧
      AttainsAt M.E (oneStepEst M.E.sc Ihat T (0, 0)) M.E.η₀) := by
  intro P M Ihat T
  have hD : Bornology.IsBounded (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := isBounded_closedBall
  have hK : ∀ n : ℕ, 1 ≤ n + 1 := fun n => Nat.le_add_left 1 n
  have hKt : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hγd : ∀ a, 2 * P.γ a ≤ (1 : ℕ) := fun a => by show 2 * (0 : Fin 1 → ℝ) a ≤ (1 : ℕ); simp
  have hC2 : P.ScoreC2 := instLocal1_scoreC2 s γ' _ _
  have hH : wH ⊆ P.H' := fun η hη => (wH_HR s γ' hs hγ' hη).1
  have hHR : wH ⊆ ball P.η0 2 := fun η hη => ball_subset_ball (by norm_num) (wH_HR s γ' hs hγ' hη).2
  have hu : ∀ ω, (wPA s γ' hs hγ').Dℓ (wPA s γ' hs hγ').θ0 (wPA s γ' hs hγ').η0 ω (Pi.single 0 1) = 1 :=
    wP_unit s γ' hs hγ'
  have hinfo : InfoAss M :=
    (wPA s γ' hs hγ').infoAss_unit_ret (wDA s γ' hs hγ') two_pos gridDesign1_injective rfl hu hK
  have hΘW : wΘ ⊆ (wDA s γ' hs hγ').W := fun θ hθ => by
    have hΘU2 : wΘ ⊆ (P1ScoreLocal'.toLocal (wPA s γ' hs hγ')).U := wΘ_U s γ' hs hγ'
    obtain ⟨ε, hε, h⟩ := P1ScoreLocal.retΘ_margin (P1ScoreLocal'.toLocal (wPA s γ' hs hγ')) wΘ_compact wΘ_convex
      hΘU2 (mem_of_mem_nhds (wΘ_nhds s γ' hs hγ'))
    exact h θ hθ θ (lt_of_le_of_lt (le_of_eq ((congrArg norm (sub_self _)).trans norm_zero)) hε)
  have hscale : ∀ θ ∈ wΘ, ∀ ω, (wPA s γ' hs hγ').ℓ θ (wPA s γ' hs hγ').η0 ω =
      (θ 0 - (wPA s γ' hs hγ').θ0 0) + (wPA s γ' hs hγ').ℓ (wPA s γ' hs hγ').θ0 (wPA s γ' hs hγ').η0 ω := by
    intro θ hθ ω
    show P.ℓ θ P.η0 ω + Real.log (1 + 1 * (wHs s γ' hs hγ').h ω) =
      (θ 0 - P.θ0 0) + (P.ℓ P.θ0 P.η0 ω + Real.log (1 + 1 * (wHs s γ' hs hγ').h ω))
    rw [wP_scale s γ' hs hγ' θ hθ ω]; ring
  have hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ M.Uθ n, c * ‖u‖ ^ 2 - C ≤ M.R.kl₁ n u :=
    ⟨Real.exp (-2 * (1 / 2)) / (Real.sqrt (Real.exp (1 / 2)) + 1) ^ 2, 0, by positivity,
      Eventually.of_forall fun n u hu' => by
        rw [sub_zero]
        exact (wPA s γ' hs hγ').klG_ret_ge (wDA s γ' hs hγ') two_pos gridDesign1_injective hu hK hΘW hscale
          (wΘ_T s γ' hs hγ') n u hu'⟩
  have hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ 0 ω) P.U := fun _ _ => continuousOn_const
  have hmain := semipar_paper_F P (wHs s γ' hs hγ') two_pos gridDesign1_injective wΘ_compact wΘ_convex
    (wΘ_U s γ' hs hγ') (wΘ_nhds s γ' hs hγ') (Dset := closedBall 0 1) hC2 hD gridDesign1_mem hK hKt hγd
    (isCompact_closedBall _ _) (convex_closedBall _ _) wH_zero hH hHR (by norm_num) wH_zero hinfo hkl hD2c
    (T := T) (fun _ => measurable_const) (fun ε _ => ⟨0, Eventually.of_forall fun n => by simp [T]⟩)
    (Ihat := Ihat) (fun _ _ _ => measurable_const) (fun i j ε hε => ?_)
  · exact ⟨⟨wHs_ne s γ' hs hγ', hC2, hγd, hinfo, hkl, hH, hHR⟩, hmain⟩
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have he : {ω : EuclideanSpace ℝ (Fin (n + 1)) |
        ε ≤ |M.E.I n 0 (0, 0) i j - M.E.I n (T n ω) (0, 0) i j|} = ∅ := by
      ext ω; simp [T, not_le.2 hε]
    exact (congrArg _ he).trans measure_empty |>.symm

end Witness

end MLEJets.Bridge
