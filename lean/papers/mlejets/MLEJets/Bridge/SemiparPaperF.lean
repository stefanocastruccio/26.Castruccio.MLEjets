import MLEJets.Bridge.SemiparAug
import MLEJets.Bridge.GenmleSubL2
import MLEJets.Bridge.P1OneStepMeas
import MLEJets.Bridge.P1GenlanLam

/-!
# `thm:semipar` (a)–(c), fixed-design branch (`thm:main1`(b)), from the paper's assumptions only

Branch (i) of `thm:semipar` (`supp/semipar.tex`): the working family satisfies the hypotheses of `thm:main1`(b)
(`ass:ellip`, `ass:score`(a) with the `C²` clause: `P : P1ScoreLocal'`, `P.ScoreC2`; a design of distinct points in a
bounded `D`; `2γ_a ≤ d`; `Θ`, `H` of `ass:ident`), `h*` is as in the Setting (`HStar`), and `ass:info`, `ass:ident`
hold for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` at the truth. Route (proof of `thm:semipar`): the augmented family
`P.aug hs` (`lem:semiaug`, `SemiparAug`) is a `P1ScoreLocal'` with nuisance `(η,t)`, so the Part 1 concrete `L²`
verification (`pa-lem:verify` for `P1ScoreLocal'`) applies to it with nuisance set `H × [0,1]` and truth `(η₀,1)`;
`thm:lk-main`(d1) with `H₁ = {(η*,0)}` or `H × {0}` (`genmle_sub_paper_F5`), (b) for the one-step estimator held at
`(η*,0)`, (a) and (c1)–(c3) (`genlan_P1Score_model`), and the minimax bound (`genlam_P1Score_model`).

* `semipar_model_slice`: on `Uₙ × (H × {0})` the model's spectral densities are `f_{ϑ₀+Δₙu,η}` of the **working
  family** (the likelihood maximised in (c) is the working likelihood); `semipar_model_truth`: at the truth they are
  `f_{ϑ₀+Δₙu,η₀}(1+h*)`.
* `semipar_identAss`: `ass:ident` for the augmented nuisance set `H × [0,1]` from the paper's `ass:ident` (KL part for
  the `h*`-model; `H` compact convex with `η₀ ∈ H`, `H ⊆ H' ∩ B(η₀,R)`, `R > 1`).
* **`semipar_paper_F`**: (a), (b), (c) of `thm:semipar` for branch (i).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

section SemiparF

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) (hs : HStar d P.γ') {R : ℝ}
  (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "PA" => P1ScoreLocal'.aug P hs

local notation "DR" => P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (PA)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)

local notation "Pe" => P1ScoreLocal.RetData.extend (DR) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

local notation "𝓜t" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldOt (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- `H × [0,1] ⊆ H' × (-δ,1+δ) ∩ B((η₀,1),R)` when `H ⊆ H' ∩ B(η₀,R)` and `R > 1`. -/
lemma semipar_HA_sub {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) :
    H ×ˢ Icc (0 : ℝ) 1 ⊆ (PA).toLocal.HR R := by
  rintro ⟨η, t⟩ ⟨hη, ht⟩
  have hδ := hs.δ_pos
  refine ⟨⟨hH hη, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
  show dist (η, t) (P.η0, (1 : ℝ)) < R
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
  refine ⟨hHR hη, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]

/-- **The slice `t = 0`: on `Θ × H` the model's spectral densities are those of the working family.** -/
lemma semipar_model_slice {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) (n : ℕ)
    {u : Fin q → ℝ} (hu : u ∈ (𝓜).Uθ n) {η : N} (hη : η ∈ H) :
    ((Pe).cov K x (𝓜).Δ).F n u (η, 0) =
      fun ω => Real.exp (P.ℓ (p3Loc P.θ0 ((𝓜).Δ n) u) η ω) := by
  funext ω
  have hΘU2 : Θ ⊆ (P1ScoreLocal'.toLocal (PA)).U := hΘU
  have hθ : p3Loc P.θ0 ((𝓜).Δ n) u ∈ (DR).W := by
    obtain ⟨ε, hε, h⟩ := P1ScoreLocal.retΘ_margin (P1ScoreLocal'.toLocal (PA)) hΘc hΘcv hΘU2 (mem_of_mem_nhds hΘ)
    exact h _ hu _ (lt_of_le_of_lt (le_of_eq ((congrArg norm (sub_self _)).trans norm_zero)) hε)
  have hηR : ((η, 0) : N × ℝ) ∈ (PA).toLocal.HR R :=
    semipar_HA_sub P hs hH hHR hR1 ⟨hη, ⟨le_rfl, zero_le_one⟩⟩
  exact (congrArg Real.exp ((DR).ℓe_eq R hR hθ hηR ω)).trans (congrArg Real.exp (P.aug_ℓ_zero hs _ η ω))

/-- **At the truth `(η₀,1)` the model's spectral densities are `f_{ϑ₀+Δₙu,η₀}(1+h*)`** (`u ∈ Uₙ`). -/
lemma semipar_model_truth (hR1 : 1 < R) (n : ℕ) {u : Fin q → ℝ} (hu : u ∈ (𝓜).Uθ n) :
    ((Pe).cov K x (𝓜).Δ).F n u (P.η0, 1) =
      fun ω => Real.exp (P.ℓ (p3Loc P.θ0 ((𝓜).Δ n) u) P.η0 ω) * (1 + hs.h ω) := by
  funext ω
  have hΘU2 : Θ ⊆ (P1ScoreLocal'.toLocal (PA)).U := hΘU
  have hθ : p3Loc P.θ0 ((𝓜).Δ n) u ∈ (DR).W := by
    obtain ⟨ε, hε, h⟩ := P1ScoreLocal.retΘ_margin (P1ScoreLocal'.toLocal (PA)) hΘc hΘcv hΘU2 (mem_of_mem_nhds hΘ)
    exact h _ hu _ (lt_of_le_of_lt (le_of_eq ((congrArg norm (sub_self _)).trans norm_zero)) hε)
  have hηR : ((P.η0, 1) : N × ℝ) ∈ (PA).toLocal.HR R := ⟨(PA).η0_mem, mem_ball_self hR⟩
  exact (congrArg Real.exp ((DR).ℓe_eq R hR hθ hηR ω)).trans (P.aug_exp_truth hs _ ω)

/-- **`ass:ident` for the augmented nuisance set `H × [0,1]`** from the paper's `ass:ident`: the KL lower bound for the
model `ϑ ↦ f_{ϑ,η₀}(1+h*)` at the truth (`hkl`), `H` compact convex with `η₀ ∈ H`, `H ⊆ H' ∩ B(η₀,R)`, `R > 1`.
(The relative interior of `H × [0,1]` is nonempty because it is convex and nonempty.) -/
lemma semipar_identAss [FiniteDimensional ℝ N] {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R)
    (hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c * ‖u‖ ^ 2 - C ≤ (𝓜).R.kl₁ n u) :
    IdentAss (𝓜) (H ×ˢ Icc (0 : ℝ) 1) := by
  have hconv : Convex ℝ (H ×ˢ Icc (0 : ℝ) 1) := hHv.prod (convex_Icc 0 1)
  have hmem : ((P.η0, 1) : N × ℝ) ∈ H ×ˢ Icc (0 : ℝ) 1 := ⟨hη₀, ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨c, C, hc, hk⟩ := hkl
  exact ⟨semipar_HA_sub P hs hH hHR hR1, hHc.prod isCompact_Icc, hconv, hmem,
    Set.Nonempty.intrinsicInterior hconv ⟨_, hmem⟩, c, C, hc, hk⟩

/-- **`thm:semipar` (a)–(c), branch (i) (`thm:main1`(b), fixed design), from the paper's assumptions only.**

Hypotheses (each the paper's):
* `P : P1ScoreLocal'`, `hC2` — the working family satisfies `ass:ellip` (at `(ϑ₀,η₀)`) and `ass:score`(a) with
  nuisance order `γ'` (`2γ' > d`), `C²` in the parameters;
* `hs : HStar d P.γ'` — the deviation: `f⋆ = f_{ϑ₀,η₀}(1+h*)`, `|h*| ≤ Cw_{γ'}`, `1+h* ≥ c` (measurable, even);
* `hD`, `hxD`, `hx`, `hK`, `hKt` — the design; `hγd` — `2γ_a ≤ d`;
* `hΘc`, `hΘcv`, `hΘU`, `hΘ`; `H` compact convex, `η₀, η* ∈ H`, `H ⊆ H' ∩ B(η₀,R)` (`R > 1`) — the sets of `ass:ident`;
* `hinfo` — `ass:info` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)` at the truth; `hkl` — `ass:ident` (KL part) for that model;
* for the one-step clause: `hD2c` (continuity of the second jet derivatives of the working family at `η*`), a
  measurable pilot `T̃` with `Δ⁻¹(T̃-ϑ₀) = O_P(1)` and a measurable admissible information estimate `Î`.

The experiment `𝓜.E` is that of the augmented family (nuisance `(η,t)`, truth `(η₀,1)`); by `semipar_model_slice` its
laws at `(η,0)`, `η ∈ H`, are the working family's. Conclusions:
(a) LAN at the truth; `Γₙ(η*,0) - Γₙ → 0` and `Zₙ(η*,0) - Zₙ = o_P(1)` (the working family at `η*` has, to first
    order, the same `Γₙ` and score); contiguity;
(b) `LamMinimaxAt 𝓜.E 𝓜.E.η₀` — the local asymptotic minimax bound `Γ⁻¹` in the model with `h*` (and `η₀`) known, along
    every subsequence with `Γ_{φk} → Γ ≻ 0`; such subsequences exist; and along any `φ`,
    `Γ_{φk}(η*,0) → Γ ↔ Γ_{φk} → Γ` (the bound in terms of the working family's information);
(c) for `H₁ = {(η*,0)}` (nuisance fixed) or `H₁ = H × {0}` (maximised over `H`) — the working MLE — every maximiser
    selection over `Θ × H₁` has `Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands under `P⋆` and attains the bound
    (`AttainsAt`) at the truth; the one-step estimator with the working score at `(η*,0)` is measurable, expands and
    attains the bound at the truth. -/
theorem semipar_paper_F (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) {ηs : N} (hηs : ηs ∈ H)
    (hinfo : InfoAss (𝓜))
    (hkl : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (𝓜).Uθ n, c * ‖u‖ ^ 2 - C ≤ (𝓜).R.kl₁ n u)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) (ηs, 0) i j)) :
    -- (a)
    (LANAt (𝓜).E (𝓜).E.η₀ ∧
      (∀ i j, Tendsto (fun n => (𝓜).E.Γ n (ηs, 0) i j - (𝓜).E.Γ n (𝓜).E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(𝓜).E.Z n (ηs, 0) ω - (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      MutContig (Pb (𝓜).E (𝓜).E.η₀) (Pb (𝓜).E (ηs, 0))) ∧
    -- (b)
    (LamMinimaxAt (𝓜).E (𝓜).E.η₀ ∧
      (∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
        Tendsto (fun k => (𝓜).E.Γ (φ k) (𝓜).E.η₀) atTop (𝓝 Γ) ∧ Γ.PosDef) ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
        (Tendsto (fun k => (𝓜).E.Γ (φ k) (ηs, 0)) atTop (𝓝 Γ) ↔
          Tendsto (fun k => (𝓜).E.Γ (φ k) (𝓜).E.η₀) atTop (𝓝 Γ))) ∧
    -- (c)
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × (N × ℝ),
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) (𝓜).E.η₀ (𝓜).E.η₀ ∧
      AttainsAt (𝓜).E (fun n ω => (S n ω).1) (𝓜).E.η₀) ∧
    ((∀ n, Measurable (oneStepEst (𝓜).E.sc Ihat T (ηs, 0) n)) ∧
      ExpandsUnder (𝓜).E (oneStepEst (𝓜).E.sc Ihat T (ηs, 0)) (𝓜).E.η₀ (𝓜).E.η₀ ∧
      AttainsAt (𝓜).E (oneStepEst (𝓜).E.sc Ihat T (ηs, 0)) (𝓜).E.η₀) := by
  -- the augmented nuisance set and its properties
  have hHA := semipar_HA_sub P hs hH hHR hR1
  have hmem : ((P.η0, 1) : N × ℝ) ∈ H ×ˢ Icc (0 : ℝ) 1 := ⟨hη₀, ⟨zero_le_one, le_rfl⟩⟩
  have hsl : ((ηs, 0) : N × ℝ) ∈ H ×ˢ Icc (0 : ℝ) 1 := ⟨hηs, ⟨le_rfl, zero_le_one⟩⟩
  have hHAc : IsCompact (H ×ˢ Icc (0 : ℝ) 1) ∧ Convex ℝ (H ×ˢ Icc (0 : ℝ) 1) ∧
      H ×ˢ Icc (0 : ℝ) 1 ⊆ H ×ˢ Icc (0 : ℝ) 1 ∧ H ×ˢ Icc (0 : ℝ) 1 ⊆ (Pe).H' :=
    ⟨hHc.prod isCompact_Icc, hHv.prod (convex_Icc 0 1), subset_rfl, hHA⟩
  have hid := semipar_identAss P hs hR hx hΘc hΘcv hΘU hΘ hHc hHv hη₀ hH hHR hR1 hkl
  have hΘU2 : Θ ⊆ (P1ScoreLocal'.toLocal (PA)).U := hΘU
  have hΘU' := (P1ScoreLocal'.toLocal (PA)).retΘ_margin hΘc hΘcv hΘU2 (mem_of_mem_nhds hΘ)
  have hinfo' : InfoAss (𝓜t) := hinfo
  have hF := (Pe).fieldThm_t hx hD hxD hK hΘ hΘU' hKt hγd hinfo'
  -- (a)
  have hA := genlan_P1Score_model (Pe) hx hD hxD hK hΘ hΘU' hF hKt hγd hinfo' hHAc hmem
  have hc1 := hA.2.1 _ hsl
  -- (b)
  have hlam := genlam_P1Score_model (Pe) hx (O := P1ScoreFamily.fieldO (Pe) K x hx Dset)
    hD hxD hK hΘ hΘU' hKt hγd hinfo hHAc hmem
  -- (c) MLE
  have hmle := genmle_sub_paper_F5 (PA) hR hx hΘc hΘcv hΘU hΘ (P.aug_scoreC2 hs hC2) hD hxD hK hKt hγd hinfo
    hid (fun p hp => (hHA hp).1) (fun p hp => (hHA hp).2)
  -- (c) one-step
  have hηR : ((ηs, 0) : N × ℝ) ∈ (PA).toLocal.HR R := hHA hsl
  have hD2c' : ∀ a ω, ContinuousOn (fun θ => (Pe).D2ℓ a θ (ηs, 0) ω) (DR).W := fun a ω =>
    ((hD2c a ω).mono fun θ hθ => (DR).W_sub hθ).congr fun θ hθ => (DR).D2ℓe_eq R hR hθ hηR a ω
  have hone := genmle_a_P1Score_model (Pe) hx (O := P1ScoreFamily.fieldO (Pe) K x hx Dset)
    hD hxD hK hΘ hΘU' hKt hγd hinfo hHAc hmem hsl ((DR).W_open.mem_nhds (DR).θ0_mem) hD2c' hT hadm
  refine ⟨⟨hA.1.1, hc1.1, hc1.2.1, hc1.2.2⟩, ⟨hlam _ hmem,
    (Pe).exists_subseq_model hx hKt hγd hinfo (η := (𝓜).E.η₀)
      (fun i j => tendsto_const_nhds.congr fun n => (sub_self _).symm), fun φ Γ hφ => ?_⟩,
    fun H₁ hH₁ S hS => ?_, (Pe).measurable_oneStepEst_model hx hTm hIm, hone _ hmem⟩
  · have hd : Tendsto (fun k => (𝓜).E.Γ (φ k) (ηs, 0) - (𝓜).E.Γ (φ k) (𝓜).E.η₀) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      exact (hc1.1 i j).comp hφ.tendsto_atTop
    constructor
    · intro h'
      simpa using h'.sub hd
    · intro h'
      simpa using h'.add hd
  · have hsub : H₁ ⊆ H ×ˢ Icc (0 : ℝ) 1 ∧ IsClosed H₁ ∧ H₁.Nonempty := by
      rcases hH₁ with h | h
      · rw [h]; exact ⟨singleton_subset_iff.2 hsl, isClosed_singleton, singleton_nonempty _⟩
      · rw [mem_singleton_iff.1 h]
        exact ⟨prod_mono subset_rfl (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩),
          hHc.isClosed.prod isClosed_singleton, ⟨(ηs, 0), hηs, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hmle H₁ hsub.1 hsub.2.1 hsub.2.2 S hS
    exact ⟨h1, h2 _ hmem⟩

end SemiparF

end MLEJets.Bridge
