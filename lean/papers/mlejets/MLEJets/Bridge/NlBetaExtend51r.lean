import MLEJets.NlBetaFamily
import GaussianLean.Calculus.ConvexRetract

/-!
# The global-domain convention of `NlBetaFamily`: a family given on `Θ' × H'` extends

Review 51o, issue 3. `NlBetaFamily` (`NlBetaFamily.lean`) asks its fields (`d1`, `meas`, `measD`, `even`,
`score_τ ≡ 1`, `locDom`) at **every** `(ϑ,η)`, while the paper's family (`supp/part2.tex`, `ass:nlbeta`(i)) only needs
to exist on a neighbourhood `Θ' × H'` of `Θ × H`. The conclusions of `prop:qumle` (`prop_qumle_paper_51o_gen_Full'`)
only involve parameters in `Θc` (the maximisation set `Θn ⊆ Θc`) and the truth, so any global family that agrees with
the paper's one near `Θc × H'` gives the paper's statement. This file proves that such an extension exists.

* `NlBetaLocal q r d`: the paper's family on `Θ' × H'`: `Θ'` open convex, invariant under shifts of the log-scale
  coordinate `τ` (`f = e^τ g`, `τ ∈ ℝ`), the fields of `NlBetaFamily` on `Θ' × H'` and the truth conditions at
  `(ϑ₀,η₀) ∈ Θ' × H'`.
* **`NlBetaLocal.exists_extend`**: for every compact `Θc ⊆ Θ'` with `ϑ₀ ∈ Θc` there are an `NlBetaFamily` `P` with the
  same truth, coordinates and constants, and `δ > 0`, such that `P.ℓ = ℓ` and `P.Dℓ = Dℓ` on
  `(Θc + B(0,δ)) × H'`. Construction (as `retΘ` for Part 1): `ℓ̃(ϑ,η) = ℓ(φ(ϑ), ψ(η))` with
  - `φ(ϑ) = φ₀(πϑ) + (ϑ_τ − φ₀(πϑ)_τ)e_τ`, `π` the projection killing `τ`, `φ₀` a `C¹` retraction into `Θ'` equal to
    the identity on the `δ`-thickening of `πΘc` (`exists_thickening_retract`); so `φ` keeps `τ` (`∂_τφ = e_τ`, whence
    `∂_τℓ̃ = 1`) and is the identity on `Θc + B(0,δ)`;
  - `ψ(η) = η` on `H'`, `η₀` off `H'` (no regularity in `η` is required by `NlBetaFamily`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean MLEJets.Bridge GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The paper's family on `Θ' × H'`** (`ass:nlbeta`(i) at the truth, with local domination on `Θ' × H'`). -/
structure NlBetaLocal (q r d : ℕ) where
  ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ℝ
  Dℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)
  ϑ0 : Fin q → ℝ
  η0 : P2Vec r
  iτ : Fin q
  iβ : Fin q
  τβ : iτ ≠ iβ
  β0 : ℝ
  β0_eq : ϑ0 iβ = β0
  dim_lt : (d : ℝ) < 2 * β0
  U : Set (Fin q → ℝ)
  U_open : IsOpen U
  U_convex : Convex ℝ U
  U_tau : ∀ θ ∈ U, ∀ t : ℝ, θ + t • (Pi.single iτ 1 : Fin q → ℝ) ∈ U
  H' : Set (P2Vec r)
  ϑ0_mem : ϑ0 ∈ U
  η0_mem : η0 ∈ H'
  d1 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, HasFDerivAt (fun t => ℓ t η ω) (Dℓ θ η ω) θ
  meas : ∀ θ ∈ U, ∀ η ∈ H', Measurable (ℓ θ η)
  measD : ∀ θ ∈ U, ∀ η ∈ H', ∀ a, Measurable fun ω => Dℓ θ η ω (Pi.single a 1)
  even : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ℓ θ η (-ω) = ℓ θ η ω
  c0 : ℝ
  C0 : ℝ
  c0_pos : 0 < c0
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β0)) ≤ Real.exp (ℓ ϑ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ ϑ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β0))
  score_τ : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, Dℓ θ η ω (Pi.single iτ 1) = 1
  Cβ : ℝ
  score_β : ∀ ω, |Dℓ ϑ0 η0 ω (Pi.single iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ
  locDom : ∀ θ ∈ U, ∀ η ∈ H', ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball θ ε, ∀ ω,
    Real.exp (ℓ t η ω) ≤ K * (1 + ‖ω‖) ^ (-s') ∧ ∀ a, |Dℓ t η ω (Pi.single a 1)| ≤ K * (1 + Real.log (1 + ‖ω‖))

namespace NlBetaLocal

variable {q r : ℕ}

/-- The projection killing the `τ` coordinate. -/
def piτ (iτ : Fin q) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj iτ).smulRight (Pi.single iτ (1 : ℝ) : Fin q → ℝ)

lemma piτ_apply (iτ : Fin q) (θ : Fin q → ℝ) :
    piτ iτ θ = θ - θ iτ • (Pi.single iτ (1 : ℝ) : Fin q → ℝ) := rfl

lemma piτ_shift (iτ : Fin q) (θ : Fin q → ℝ) (s : ℝ) :
    piτ iτ (θ + s • (Pi.single iτ (1 : ℝ) : Fin q → ℝ)) = piτ iτ θ := by
  ext i; by_cases h : i = iτ
  · subst h; simp [piτ_apply]
  · simp [piτ_apply, h]

lemma piτ_tau (iτ : Fin q) (θ : Fin q → ℝ) : piτ iτ θ iτ = 0 := by simp [piτ_apply]

lemma norm_piτ_sub_le (iτ : Fin q) (θ θ' : Fin q → ℝ) : ‖piτ iτ θ - piτ iτ θ'‖ ≤ ‖θ - θ'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  by_cases h : i = iτ
  · subst h; simp [piτ_apply]
  · have : (piτ iτ θ - piτ iτ θ') i = (θ - θ') i := by simp [piτ_apply, h]
    rw [this]; exact norm_le_pi_norm _ i

/-- The `τ`-preserving map built from a retraction `φ₀`. -/
def phiτ (iτ : Fin q) (φ0 : (Fin q → ℝ) → (Fin q → ℝ)) (θ : Fin q → ℝ) : Fin q → ℝ :=
  φ0 (piτ iτ θ) + (θ iτ - φ0 (piτ iτ θ) iτ) • (Pi.single iτ (1 : ℝ) : Fin q → ℝ)

lemma phiτ_contDiff (iτ : Fin q) {φ0 : (Fin q → ℝ) → (Fin q → ℝ)} (h : ContDiff ℝ 1 φ0) :
    ContDiff ℝ 1 (phiτ iτ φ0) := by
  have h1 : ContDiff ℝ 1 fun θ : Fin q → ℝ => φ0 (piτ iτ θ) := h.comp (piτ iτ).contDiff
  have h2 : ContDiff ℝ 1 fun θ : Fin q → ℝ => θ iτ := (ContinuousLinearMap.proj iτ : (Fin q → ℝ) →L[ℝ] ℝ).contDiff
  have h3 : ContDiff ℝ 1 fun θ : Fin q → ℝ => φ0 (piτ iτ θ) iτ := ((ContinuousLinearMap.proj iτ : (Fin q → ℝ) →L[ℝ] ℝ).contDiff).comp h1
  exact h1.add ((h2.sub h3).smul contDiff_const)

lemma phiτ_shift (iτ : Fin q) (φ0 : (Fin q → ℝ) → (Fin q → ℝ)) (θ : Fin q → ℝ) (s : ℝ) :
    phiτ iτ φ0 (θ + s • (Pi.single iτ (1 : ℝ) : Fin q → ℝ)) =
      phiτ iτ φ0 θ + s • (Pi.single iτ (1 : ℝ) : Fin q → ℝ) := by
  simp only [phiτ, piτ_shift]
  have : (θ + s • (Pi.single iτ (1 : ℝ) : Fin q → ℝ)) iτ = θ iτ + s := by simp
  rw [this, add_assoc, ← add_smul]; ring_nf

lemma phiτ_fderiv_tau (iτ : Fin q) {φ0 : (Fin q → ℝ) → (Fin q → ℝ)} (h : ContDiff ℝ 1 φ0) (θ : Fin q → ℝ) :
    fderiv ℝ (phiτ iτ φ0) θ (Pi.single iτ 1) = Pi.single iτ 1 := by
  set e : Fin q → ℝ := Pi.single iτ 1
  have hd : HasFDerivAt (phiτ iτ φ0) (fderiv ℝ (phiτ iτ φ0) θ) θ :=
    ((phiτ_contDiff iτ h).differentiable one_ne_zero θ).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => θ + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
  have h1 : HasDerivAt (fun s : ℝ => phiτ iτ φ0 (θ + s • e)) (fderiv ℝ (phiτ iτ φ0) θ e) 0 := by
    have hd' : HasFDerivAt (phiτ iτ φ0) (fderiv ℝ (phiτ iτ φ0) θ) (θ + (0 : ℝ) • e) := by simpa using hd
    exact hd'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun s : ℝ => phiτ iτ φ0 (θ + s • e)) e 0 := by
    have : (fun s : ℝ => phiτ iτ φ0 (θ + s • e)) = fun s => phiτ iτ φ0 θ + s • e := by
      funext s; exact phiτ_shift iτ φ0 θ s
    rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (phiτ iτ φ0 θ)
  exact h1.unique h2

lemma sum_abs_le (v : Fin q → ℝ) : ∑ b, |v b| ≤ q * ‖v‖ := by
  calc ∑ b, |v b| ≤ ∑ _b : Fin q, ‖v‖ := Finset.sum_le_sum fun b _ => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v b
    _ = q * ‖v‖ := by simp

lemma norm_single_le (a : Fin q) : ‖(Pi.single a (1 : ℝ) : Fin q → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = a
  · subst h; simp
  · simp [h]

lemma measurable_clm_apply {f : E → ((Fin q → ℝ) →L[ℝ] ℝ)} (hf : ∀ a, Measurable fun ω => f ω (Pi.single a 1))
    (v : Fin q → ℝ) : Measurable fun ω => f ω v := by
  have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.measurable_sum _ fun a _ => (hf a).const_mul _

variable (L : NlBetaLocal q r d)

/-- `ψ(η) = η` on `H'`, `η₀` off `H'`. -/
def psi (η : P2Vec r) : P2Vec r := by
  classical exact if η ∈ L.H' then η else L.η0

lemma psi_mem (η : P2Vec r) : L.psi η ∈ L.H' := by
  unfold psi; split_ifs with h
  · exact h
  · exact L.η0_mem

lemma psi_eq {η : P2Vec r} (h : η ∈ L.H') : L.psi η = η := by unfold psi; simp [h]

/-- **Extension of the paper's family on `Θ' × H'` to a global `NlBetaFamily`**, equal to it (with its derivative)
on `(Θc + B(0,δ)) × H'`; see the module docstring. -/
theorem exists_extend {Θc : Set (Fin q → ℝ)} (hΘc : IsCompact Θc) (hΘU : Θc ⊆ L.U) (h0 : L.ϑ0 ∈ Θc) :
    ∃ P : NlBetaFamily q r d, ∃ δ > 0,
      P.ϑ0 = L.ϑ0 ∧ P.η0 = L.η0 ∧ P.iτ = L.iτ ∧ P.iβ = L.iβ ∧ P.β0 = L.β0 ∧
      ∀ θ : Fin q → ℝ, (∃ θ' ∈ Θc, ‖θ - θ'‖ < δ) → ∀ η ∈ L.H', ∀ ω,
        P.ℓ θ η ω = L.ℓ θ η ω ∧ P.Dℓ θ η ω = L.Dℓ θ η ω := by
  classical
  set π := piτ L.iτ
  set eτ : Fin q → ℝ := Pi.single L.iτ 1
  have hK : IsCompact (π '' Θc) := hΘc.image π.continuous
  have hKU : π '' Θc ⊆ L.U := by
    rintro _ ⟨θ, hθ, rfl⟩
    have := L.U_tau θ (hΘU hθ) (-θ L.iτ)
    simpa [π, piτ_apply, sub_eq_add_neg, neg_smul] using this
  obtain ⟨δ, hδ, φ0, hφ0, hid, hmem, -⟩ :=
    exists_thickening_retract (k := 1) L.U_open L.U_convex hK hKU ⟨π L.ϑ0, L.ϑ0, h0, rfl⟩
  set φ := phiτ L.iτ φ0
  have hφc : ContDiff ℝ 1 φ := phiτ_contDiff L.iτ hφ0
  have hφd : ∀ θ, HasFDerivAt φ (fderiv ℝ φ θ) θ := fun θ => (hφc.differentiable one_ne_zero θ).hasFDerivAt
  have hφU : ∀ θ, φ θ ∈ L.U := fun θ => L.U_tau _ (hmem _) _
  -- `φ = id` on `Θc + B(0,δ)`
  set W : Set (Fin q → ℝ) := {θ | ∃ θ' ∈ Θc, ‖θ - θ'‖ < δ}
  have hWo : IsOpen W := by
    have : W = ⋃ θ' ∈ Θc, ball θ' δ := by
      ext θ; simp [W, dist_eq_norm]
    rw [this]; exact isOpen_biUnion fun _ _ => isOpen_ball
  have hφid : ∀ θ ∈ W, φ θ = θ := by
    rintro θ ⟨θ', hθ', hlt⟩
    have hth : π θ ∈ thickening δ (π '' Θc) := by
      refine mem_thickening_iff.2 ⟨π θ', ⟨θ', hθ', rfl⟩, ?_⟩
      rw [dist_eq_norm]; exact lt_of_le_of_lt (norm_piτ_sub_le _ _ _) hlt
    show φ0 (π θ) + (θ L.iτ - φ0 (π θ) L.iτ) • eτ = θ
    rw [hid _ hth, piτ_tau, sub_zero]
    ext i; by_cases h : i = L.iτ
    · subst h; simp [π, piτ_apply, eτ]
    · simp [π, piτ_apply, eτ, h]
  have hφD : ∀ θ ∈ W, fderiv ℝ φ θ = ContinuousLinearMap.id ℝ _ := fun θ hθ => by
    have : φ =ᶠ[𝓝 θ] id := Filter.mem_of_superset (hWo.mem_nhds hθ) fun y hy => hφid y hy
    rw [this.fderiv_eq, fderiv_id]
  have hW0 : L.ϑ0 ∈ W := ⟨L.ϑ0, h0, by simpa using hδ⟩
  have hφ0' : φ L.ϑ0 = L.ϑ0 := hφid _ hW0
  have hφτ : ∀ θ, fderiv ℝ φ θ eτ = eτ := phiτ_fderiv_tau L.iτ hφ0
  have hfc : Continuous fun θ => fderiv ℝ φ θ := hφc.continuous_fderiv one_ne_zero
  refine ⟨{
    ℓ := fun θ η ω => L.ℓ (φ θ) (L.psi η) ω
    Dℓ := fun θ η ω => (L.Dℓ (φ θ) (L.psi η) ω).comp (fderiv ℝ φ θ)
    ϑ0 := L.ϑ0
    η0 := L.η0
    iτ := L.iτ
    iβ := L.iβ
    τβ := L.τβ
    β0 := L.β0
    β0_eq := L.β0_eq
    dim_lt := L.dim_lt
    d1 := fun θ η ω => (L.d1 _ (hφU θ) _ (L.psi_mem η) ω).comp θ (hφd θ)
    meas := fun θ η => L.meas _ (hφU θ) _ (L.psi_mem η)
    measD := fun θ η a => measurable_clm_apply (L.measD _ (hφU θ) _ (L.psi_mem η)) _
    even := fun θ η ω => L.even _ (hφU θ) _ (L.psi_mem η) ω
    c0 := L.c0
    C0 := L.C0
    c0_pos := L.c0_pos
    lo := fun ω => by
      show _ ≤ Real.exp (L.ℓ (φ L.ϑ0) (L.psi L.η0) ω)
      rw [hφ0', L.psi_eq L.η0_mem]; exact L.lo ω
    hi := fun ω => by
      show Real.exp (L.ℓ (φ L.ϑ0) (L.psi L.η0) ω) ≤ _
      rw [hφ0', L.psi_eq L.η0_mem]; exact L.hi ω
    score_τ := fun θ η ω => by
      show L.Dℓ (φ θ) (L.psi η) ω (fderiv ℝ φ θ eτ) = 1
      rw [hφτ]; exact L.score_τ _ (hφU θ) _ (L.psi_mem η) ω
    Cβ := L.Cβ
    score_β := fun ω => by
      show |L.Dℓ (φ L.ϑ0) (L.psi L.η0) ω (fderiv ℝ φ L.ϑ0 (Pi.single L.iβ 1)) + _| ≤ _
      rw [hφD _ hW0, hφ0', L.psi_eq L.η0_mem]; exact L.score_β ω
    locDom := fun θ η => by
      obtain ⟨ε0, hε0, K, s', hs', hK⟩ := L.locDom _ (hφU θ) _ (L.psi_mem η)
      have hK0 : 0 ≤ K := by
        have h := (Real.exp_pos _).le.trans (hK _ (mem_ball_self hε0) 0).1
        have hp : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
        exact nonneg_of_mul_nonneg_left h hp
      obtain ⟨ε1, hε1, h1⟩ := Metric.continuous_iff.1 hφc.continuous θ ε0 hε0
      obtain ⟨ε2, hε2, h2⟩ := Metric.continuous_iff.1 hfc θ 1 one_pos
      refine ⟨min ε1 ε2, lt_min hε1 hε2, K * (1 + q * (‖fderiv ℝ φ θ‖ + 1)), s', hs', fun t ht ω => ?_⟩
      have ht1 : dist t θ < ε1 := lt_of_lt_of_le ht (min_le_left _ _)
      have ht2 : dist t θ < ε2 := lt_of_lt_of_le ht (min_le_right _ _)
      have hφt : φ t ∈ ball (φ θ) ε0 := h1 t ht1
      have hB : ‖fderiv ℝ φ t‖ ≤ ‖fderiv ℝ φ θ‖ + 1 := by
        have := h2 t ht2
        rw [dist_eq_norm] at this
        have := norm_sub_norm_le (fderiv ℝ φ t) (fderiv ℝ φ θ)
        linarith
      obtain ⟨hKe, hKs⟩ := hK _ hφt ω
      have hlog : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
        have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
      have hc : 0 ≤ (q : ℝ) * (‖fderiv ℝ φ θ‖ + 1) := by positivity
      refine ⟨hKe.trans ?_, fun a => ?_⟩
      · have hp : 0 ≤ (1 + ‖ω‖) ^ (-s') := by positivity
        nlinarith [mul_nonneg hK0 hc]
      · show |L.Dℓ (φ t) (L.psi η) ω (fderiv ℝ φ t (Pi.single a 1))| ≤ _
        refine (NlBetaFamily.abs_clm_le hKs _).trans ?_
        have hv : ∑ b, |fderiv ℝ φ t (Pi.single a 1) b| ≤ q * (‖fderiv ℝ φ θ‖ + 1) := by
          refine (sum_abs_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
          calc ‖fderiv ℝ φ t (Pi.single a 1)‖ ≤ ‖fderiv ℝ φ t‖ * ‖(Pi.single a (1 : ℝ) : Fin q → ℝ)‖ :=
                (fderiv ℝ φ t).le_opNorm _
            _ ≤ ‖fderiv ℝ φ t‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_le a) (norm_nonneg _)
            _ ≤ _ := by linarith
        have hKl : 0 ≤ K * (1 + Real.log (1 + ‖ω‖)) := mul_nonneg hK0 hlog
        calc (∑ b, |fderiv ℝ φ t (Pi.single a 1) b|) * (K * (1 + Real.log (1 + ‖ω‖)))
            ≤ (q * (‖fderiv ℝ φ θ‖ + 1)) * (K * (1 + Real.log (1 + ‖ω‖))) :=
              mul_le_mul_of_nonneg_right hv hKl
          _ ≤ K * (1 + q * (‖fderiv ℝ φ θ‖ + 1)) * (1 + Real.log (1 + ‖ω‖)) := by
              nlinarith [mul_nonneg hK0 hlog] },
    δ, hδ, rfl, rfl, rfl, rfl, rfl, fun θ hθ η hη ω => ?_⟩
  show L.ℓ (φ θ) (L.psi η) ω = L.ℓ θ η ω ∧ (L.Dℓ (φ θ) (L.psi η) ω).comp (fderiv ℝ φ θ) = L.Dℓ θ η ω
  rw [hφid θ hθ, hφD θ hθ, L.psi_eq hη]
  exact ⟨rfl, ContinuousLinearMap.comp_id _⟩

end NlBetaLocal

end MLEJets.NlBeta
