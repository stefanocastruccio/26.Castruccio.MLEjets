import MLEJets.Bridge.P1JointC1

/-!
# Part 1, maximum likelihood: `SigC1Hyp` and `LkTailHS` derived on the `L²` route

For the Part 1 model of a family `P : P1ScoreFamily` (`P.model`) whose log density is jointly `C²` on `U × H'`
(`JointC2`, the regularity clause of `ass:score`(a)):

* `P1ScoreFamily.sigC1Hyp_model`: **`SigC1Hyp`** (the `C¹` derivative fields of `Σₙ(u,ψp)` within every `K_T` and the
  uniform smallness of the residual, `ResUnifSmall`) for every admissible `(U,𝒰,H,H₁)` and every affine
  parametrization `ψ` of `H`: `sigC1Within_of_l2`, `der_small_l2`, `res_of_der` for the `L²` representation
  `P.rep` (envelopes `C_*Δₐm_a`) with the inputs `rep_HC1on`, `rep_HNmixOn`, `rep_RegDer`, `rep_HN1on`, `rep_BddOn`,
  `rep_RegEnv` (`P1JointC1`), (F1), (E) from `AllHyp`, (F2) at `η₀` and (F4) from `l2Rep_LocalM`, (F5), `HW`;
* `P1ScoreFamily.lkTailHS_model`: **`LkTailHS`** by `lkTailHS_l2` with the same inputs;
* `P1ScoreLocal'.ScoreC2`, `P1ScoreLocal'.jointC2_extend`: the paper's `C²` clause for `P : P1ScoreLocal'`, inherited by
  the extension along the retraction of `Θ`;
* `genmle_paper_F4`: `genmle_paper_F3` with `SigC1Hyp` and `LkTailHS` discharged; only `thm:lk-field`(iv) (joint dense
  conclusion) remains as a named input.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression
open MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.HSAnalysis
open AsymptoticStats (MatC1On)
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

section Model

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] [FiniteDimensional ℝ N] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- The local hypotheses (`LocalM`: (F2) at `η₀`, (F4)) of `P.rep`, from `ass:info` (as in `fieldThm_of_iv`). -/
lemma rep_localM (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜)) :
    (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).LocalM ∧ ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ P.locSet (P.Δn K x hx) P.U n := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hballs := P.balls_locSet hnorm.2.1 hU
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hη0H : {P.η0} ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  have I := P.symbInputs (𝓜) K x (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U) hΔ0 (le_max_left _ _)
    (le_max_right _ _) (fun _ _ hu => hu) hη0H hballs hL2
    (P1ScoreFamily.nuis_base_mono (M := 𝓜) rfl (fun _ => subset_rfl) hη0H)
  exact ⟨l2Rep_LocalM (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) I (mem_singleton _) (P.hdr _)
    (P.hC2 K x _) P.measurable_m hnorm.2.1, hballs⟩

/-- `Δₙ ≥ 0`. -/
lemma Δn_nonneg (n : ℕ) (a : Fin q) : 0 ≤ P.Δn K x hx n a := by
  show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity

/-- **`SigC1Hyp` for the Part 1 model of a jointly `C²` family** (see the module docstring). -/
theorem sigC1Hyp_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (𝓜)) : SigC1Hyp (𝓜).E (𝓜).R ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))) := by
  obtain ⟨hLoc, -⟩ := P.rep_localM hx hD hxD hK hU hKt hγd hinfo
  intro U 𝒰 H H₁ hAll r L hL
  obtain ⟨hP, hF1, -, -, -, -, hE, hN, -, -, hB⟩ := hAll
  obtain ⟨h𝒰c, hball, -, -, hcpt, hconv, hη₀, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  set Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx
  have hW : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).WhitensCov ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).Sig Wh.W := (P.cov K x (P.Δn K x hx)).l2Rep_whitens _ _ _
  have hdv : ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).IsDeriv := P1CovData.isDeriv_toCovData hx _ _ (fun n u η ω => (P.hC2 K x _ n u η ω).1)
    (fun n η a => P.hdr _ n a 0 η) (P.hdom K x _)
  have hspec : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hE' : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).HE 𝒰 H := hE.mono fun n hn u hu η hη y => hn u hu η hη y.1
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx))
    (P.hdens K x _ hD hx hxD) (envP1 (P.Δn K x hx) P.m P.Cs)
  have hw : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).HW (wN P.γ') := l2Rep_HW P.γ'_gt _
  have hC1 := P.rep_HC1on K x _ Wh h𝒰' hHH' hJ
  have hbdd := P.rep_BddOn K x _ Wh h𝒰' hHH'
  obtain ⟨S', S0', hS⟩ := sigC1Within_of_l2 hW hball hC1 hbdd L hL.convex
  have hder' := der_small_l2 hW rfl hdv hLoc.1 h𝒰c hball hconv hcpt hη₀ hc₁ hspec hLoc.2.1 h5 hw
    (P.rep_RegEnv K x _ Wh) hbdd (P.rep_HN1on K x _ Wh h𝒰' hHH') hE'
    (P.rep_HNmixOn K x _ Wh h𝒰' hHH' hJ (P.Δn_nonneg hx)) (P.rep_RegDer K x _ Wh h𝒰' hHH') hL hS
  have hreg' : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On (kT T (parSet L ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).η₀ H))
      (fun w => (((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).comp (fun p => L p + ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).η₀) 0).resMat n w.1 w.2)
      (resM' (((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).comp (fun p => L p + ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).η₀) 0) S' S0' n)
      (fun w => (((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).comp (fun p => L p + ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).η₀) 0).resConst n w.1 w.2)
      (resC' (((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).comp (fun p => L p + ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).η₀) 0) S' S0' n) := fun T =>
    (hS T).mono fun n hn => Res.matC1On_resMat hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  exact ⟨S', S0', hS, ⟨res_of_der _ (stdBasis q r) hL.convex hreg' hder', hder'⟩⟩

/-- **`LkTailHS` for the Part 1 model of a jointly `C²` family** (`lkTailHS_l2`). -/
theorem lkTailHS_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (𝓜)) [MeasurableSpace N] [BorelSpace N] : LkTailHS (𝓜).E (𝓜).R ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))) := by
  obtain ⟨hLoc, -⟩ := P.rep_localM hx hD hxD hK hU hKt hγd hinfo
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, hF1, -, -, -, -, hE, hN, -, -, hB⟩ := hAll
  obtain ⟨h𝒰c, hball, -, hcube, hcpt, hconv, hη₀, -, hsub, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  set Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx
  have hW : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).WhitensCov ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).Sig Wh.W := (P.cov K x (P.Δn K x hx)).l2Rep_whitens _ _ _
  have hspec : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hE' : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).HE 𝒰 H := hE.mono fun n hn u hu η hη y => hn u hu η hη y.1
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx))
    (P.hdens K x _ hD hx hxD) (envP1 (P.Δn K x hx) P.m P.Cs)
  have hw : (P.rep K x (P.Δn K x hx) ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx)).HW (wN P.γ') := l2Rep_HW P.γ'_gt _
  exact lkTailHS_l2 hW rfl h𝒰c hball hcube hcpt hconv hη₀ hsub hc₁ hspec hLoc.2.1 h5 hw
    (P.rep_RegEnv K x _ Wh) (P.rep_BddOn K x _ Wh h𝒰' hHH') (P.rep_HN1on K x _ Wh h𝒰' hHH') hE'
    (P.rep_HC1on K x _ Wh h𝒰' hHH' hJ)

end Model

end P1ScoreFamily

/-! ### The paper's `C²` clause for `P1ScoreLocal'` and `thm:genmle`(b) without `SigC1Hyp`, `LkTailHS` -/

/-- **`ass:score`(a), regularity clause** for `P : P1ScoreLocal'`: "`log f` is twice continuously differentiable in
the parameters" on `U × H'`. -/
def P1ScoreLocal'.ScoreC2 (P : P1ScoreLocal' q N d) : Prop :=
  ∀ ω : EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => P.ℓ p.1 p.2 ω) (P.U ×ˢ P.H')

/-- **The extension inherits the joint `C²`**: on `W × (H' ∩ B(η₀,R))` (open, inside `U × H'`) the extension is
the family (`ℓe_eq`). -/
lemma P1ScoreLocal'.jointC2_extend (P : P1ScoreLocal' q N d) (hC : P.ScoreC2) (D : P.toLocal.RetData) {R : ℝ}
    (hR : 0 < R) : (D.extend R hR).JointC2 :=
  ⟨D.W_open, P.H'_open.inter Metric.isOpen_ball, fun ω =>
    ((hC ω).mono (Set.prod_mono (fun θ (hθ : θ ∈ D.W) => D.W_sub hθ)
      (fun η (hη : η ∈ P.toLocal.HR R) => hη.1))).congr fun p hp => D.ℓe_eq R hR hp.1 hp.2 ω⟩

/-- **Satisfiability of the `C²` clause**: the power-law instance `instLocal` (`ℓ` affine in `(ϑ,η)`) is jointly
`C²` (indeed `C^∞`). -/
lemma instLocal_scoreC2 (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') :
    (instLocal s γ₁ γ' hs hγ₁ hγ').ScoreC2 := by
  intro ω
  refine ContDiff.contDiffOn ?_
  simp only [instLocal, P1ScoreFamily.toLocal', instFamily, instℓ]
  fun_prop

section GenmleF4

open Matrix

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:genmle`(b) (`sections/part1.tex`, maximum-likelihood clause) for `P : P1ScoreLocal'`, the paper's `Θ`**,
with the maximum-likelihood inputs `SigC1Hyp` and `LkTailHS` **derived** (`sigC1Hyp_model`, `lkTailHS_model` on
the extension, `jointC2_extend`). Hypotheses, each the paper's:
* `P : P1ScoreLocal'` and `hC2 : P.ScoreC2` — `ass:ellip` (at the truth) and `ass:score`(a) on `U × H'` (bounds and
  "twice continuously differentiable in the parameters");
* `hD`, `hxD`, `hx`, `hK`, `hKt` — the design (bounded `D`, distinct points, `K_n ≥ 1`, `K_n → ∞`);
* `hγd` — jet coordinates `2γ_a ≤ d`;
* `hinfo` — `ass:info`;
* `hid`, `hH`, `hHR`, `hΘc`, `hΘcv`, `hΘU`, `hΘ` — `ass:ident` for `Θ × H` (`Θ` compact convex in `U` with `ϑ₀`
  interior, `H ⊆ H' ∩ B(η₀,R)`);
* `hiv` — `thm:lk-field`(iv), used only for the joint dense conclusion (`etaConv`). -/
theorem genmle_paper_F4 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N]
    (hiv : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), (𝓜).Dense → (𝓜).Equiv H →
      AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) U H₁ S → (𝓜).O.etaConv H₁ S)
    (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η) ∧
    ((𝓜).Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H S → (𝓜).O.etaConv H S) := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  exact genmle_paper_F3 P hR hx hΘc hΘcv hΘU hΘ hD hxD hK hKt hγd hiv hinfo
    ((Pe).sigC1Hyp_model hx hJ hD hxD hK hU hKt hγd hinfo)
    ((Pe).lkTailHS_model hx hJ hD hxD hK hU hKt hγd hinfo) hid hH hHR hηs

end GenmleF4

end MLEJets.Bridge
