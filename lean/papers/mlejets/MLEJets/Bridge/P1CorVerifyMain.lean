import MLEJets.Bridge.P1CorVerifyIdent

/-!
# `cor:verify`(a) ⇒ `thm:main1`(b) on the concrete Part 1 model, with `ass:ident` derived

Paper: `supp/part1.tex`, Corollary `cor:verify`(a) (l.243-262).

* `P1ScoreLocal'.identAss_ret_boundary`: `ass:ident` for the model of the `retΘ` extension (designs `T_{n+1}`), from
  `identAss_boundary` (`lem:gdkl` on the concrete model) with `I_{θθ}/log(n+1) → κ` from `cor_verify_a_boundary`.
* **`P1ScoreLocal'.cor_verify_a_main1b_full`**: `cor:verify`(a) for `τ` and one boundary coordinate: `ass:info`
  and `ass:ident` derived, and the maximum-likelihood clause of `thm:main1`(b), from the paper's assumptions only
  (no `hid`). Extra hypotheses relative to `cor_verify_a_main1b`: the scale structure `f_ϑ = e^{τ-τ₀}f_{(τ₀,θ)}`
  on `Θ`, `Θ` stable under `ϑ ↦ (τ₀, θ)` (e.g. a box), and `H` compact convex with nonempty intrinsic interior.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' 2 N d)

/-- A compact set has bounded coordinate deviations from `ϑ₀`. -/
lemma coord_bound_of_compact {Θ : Set (Fin 2 → ℝ)} (hΘc : IsCompact Θ) (θ0 : Fin 2 → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ϑ ∈ Θ, |ϑ 0 - θ0 0| ≤ T ∧ |ϑ 1 - θ0 1| ≤ T := by
  obtain ⟨r, hr⟩ := hΘc.isBounded.subset_closedBall θ0
  refine ⟨max r 0, le_max_right _ _, fun ϑ hϑ => ?_⟩
  have h := hr hϑ
  rw [mem_closedBall, dist_eq_norm] at h
  have hc : ∀ a, |ϑ a - θ0 a| ≤ max r 0 := fun a => by
    have := norm_le_pi_norm (ϑ - θ0) a
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith [le_max_left r 0]
  exact ⟨hc 0, hc 1⟩

/-- **`ass:ident` on the concrete model of `cor_verify_a_main1b`** (the `retΘ` extension, designs `T_{n+1}`):
`identAss_boundary` with the boundary limit of `cor_verify_a_boundary` shifted to `Kₙ = n+1`. -/
theorem identAss_ret_boundary [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E} {Θ : Set (Fin 2 → ℝ)}
    (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0) (hγ1 : P.γ 1 = (d : ℝ) / 2)
    (hdiff : Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1))
    (hgrad : ∃ C, ∀ ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1)) ω‖ ≤
      C * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1) ^ 2 - A| ≤ η)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hΘproj : ∀ ϑ ∈ Θ, P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ Θ)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) P.η0 ω)
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) :
    IdentAss (P1ScoreFamily.model ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
      (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))) H := by
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  set Pe := Dr.extend R hR with hPe
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P.ret_sc Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := P.ret_ℓ_truth Dr hR
  have hγ1' : Pe.γ 1 = (d : ℝ) / 2 := hγ1
  have hmain := Pe.cor_verify_a_boundary hd hx hD hfr hvol hxD hdes (fun ω => (hsc 0 ω).trans (hu ω)) hγ0 hγ1'
    (by rw [hscf]; exact hdiff) (by rw [hscf]; exact hgrad) hA (fun η hη => by simpa only [hsc] using hlim η hη)
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) Θ Dset
    (P1ScoreFamily.fieldO Pe (fun n => n) x hx Dset) (P1ScoreFamily.trG Pe (fun n => n) x hx)
    (P1ScoreFamily.klG Pe (fun n => n) x hx) (P1ScoreFamily.klM' Pe (fun n => n) x hx)
  obtain ⟨hκ, -, hθ, -, -, -⟩ := hmain
  -- `Θ ⊆ W`
  have hΘW : ∀ ϑ ∈ Θ, ϑ ∈ Dr.W := fun ϑ hϑ => by
    obtain ⟨ε, hε, hW⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hW ϑ hϑ ϑ (by simpa using hε)
  have hη0R : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  obtain ⟨T, hT0, hT⟩ := coord_bound_of_compact hΘc P.θ0
  have hscaleE : ∀ ϑ ∈ Θ, ∀ ω, Pe.ℓ ϑ Pe.η0 ω =
      (ϑ 0 - Pe.θ0 0) + Pe.ℓ (Pe.θ0 + (ϑ 1 - Pe.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) Pe.η0 ω := by
    intro ϑ hϑ ω
    show Dr.ℓe R ϑ P.η0 ω = (ϑ 0 - P.θ0 0) + Dr.ℓe R (P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ))) P.η0 ω
    rw [Dr.ℓe_eq R hR (hΘW ϑ hϑ) hη0R, Dr.ℓe_eq R hR (hΘW _ (hΘproj ϑ hϑ)) hη0R]
    exact hscale ϑ hϑ ω
  have hθ' : Tendsto (fun n => Pe.Iθ (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) n 1 1 /
      Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 _) := hθ.comp (tendsto_add_atTop_nat 1)
  exact Pe.identAss_boundary hd (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) hD
    (fun n j => hxD (n + 1) j) (fun n => Nat.le_add_left 1 n)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (fun ω => (hsc 0 ω).trans (hu ω)) hγ1' hκ hθ'
    hT0 (fun ϑ hϑ => hΘW _ (hΘproj ϑ hϑ)) hscaleE hT Dset _ _ _ (fun h hh => ⟨hH hh, hHR hh⟩) hHc hHv hη₀ hint

/-- **`cor:verify`(a) for `τ` and one boundary coordinate, complete** (`supp/part1.tex`, Corollary `cor:verify`(a):
"Assumptions `ass:info` and `ass:ident` hold, and Theorem `M-thm:main1`(b) applies"), on the concrete Part 1 model
of `genmle_paper_F5` (the `retΘ` extension, designs `T_{n+1}` of `ass:design`). `ass:info` is derived
(`cor_verify_a_boundary`), `ass:ident` is derived (`identAss_ret_boundary`, `lem:gdkl` on the model with the genuine
Gaussian divergence), and the maximum-likelihood clause of `thm:main1`(b) follows. Hypotheses beyond
`cor_verify_a_boundary`: the scale structure `ℓ(ϑ) = (τ-τ₀) + ℓ(τ₀,θ)` on `Θ`, `(τ₀,θ) ∈ Θ` for `ϑ ∈ Θ`, and `H`
compact convex with nonempty intrinsic interior (`thm:gdmle`(b)). -/
theorem cor_verify_a_main1b_full [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E} {Θ : Set (Fin 2 → ℝ)}
    (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0) (hγ1 : P.γ 1 = (d : ℝ) / 2)
    (hdiff : Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1))
    (hgrad : ∃ C, ∀ ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1)) ω‖ ≤
      C * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1) ^ 2 - A| ≤ η)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hΘproj : ∀ ϑ ∈ Θ, P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ Θ)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) P.η0 ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe M
  have hid := P.identAss_ret_boundary hR hd hx hΘc hΘcv hΘU hΘ hD hfr hvol hxD hdes hu hγ0 hγ1 hdiff hgrad hA hlim
    hslow hΘproj hscale hH hHR hHc hHv hη₀ hint
  obtain ⟨h1, h2⟩ := P.cor_verify_a_main1b hR hd hx hΘc hΘcv hΘU hΘ hC2 hD hfr hvol hxD hdes hu hγ0 hγ1 hdiff hgrad
    hA hlim hslow hid hH hHR hηs
  exact ⟨h1, hid, h2⟩

end P1ScoreLocal'

end MLEJets.Bridge
