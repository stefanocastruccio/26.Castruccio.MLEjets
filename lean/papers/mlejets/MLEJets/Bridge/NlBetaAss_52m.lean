import MLEJets.Bridge.NlBetaNoisyLocal_52m
import MLEJets.Bridge.P2CNuisC3_51p
import MLEJets.NlBetaQuNuis51o

/-!
# `ass:nlbeta` and `ass:F` for a general `NlBetaFamily`: a paper-faithful hypothesis package

Paper: `supp/part2.tex` l.540–560 (`ass:nlbeta`), `supp/part3.tex` l.318–327 (`ass:F`, log-score bounds), l.323–327
(`ass:F`(ii)). `NlBetaFamily` carries only `ass:nlbeta`(i) at the truth (with local domination); it has no
second-derivative field and none of `ass:nlbeta`(ii)–(iv). Rather than changing that structure, this file states the
paper's assumption as a separate `Prop`-valued structure over a family:

**`NlBetaFamily.NlBetaAss_52m P Θ Θ' H H' βlo βhi γ γ' D2ℓ c C`** (all the constants explicit):
* setting (l.538, l.542): `Θ = [θ₋,θ₊]` a compact box with `ϑ₀` in its interior, `Θ ⊆ Θ'`, `Θ'` bounded, open, convex;
  the smoothness ranges over `[β₋,β₊]` on `Θ'`, `β₋ > d/2`; `H` compact convex, `η₀ ∈ H ⊆ H'`;
* (i): the two-sided bound `c(1+|ω|)^{-2β} ≤ f_{ϑ,η} ≤ C(1+|ω|)^{-2β}` on `Θ' × H'`; `ass:F`(i)
  (`|∂_βlog f + log(1+|ω|²)| ≤ C`, `|∂_jlog f| ≤ Cw_{γ_j}`, `γ_j ∈ [0,d/2]`) and `ass:F`(ii)
  (`D²ℓ` the derivative of the score, continuous (`log f` is `C²`), `|∂_j∂_k log f| ≤ Cw_jw_k`, `|∂_j∂_β log f| ≤ Cw_j`,
  `|∂²_β log f| ≤ C`) on `Θ' × H'`; the nuisance score bound `|∂_η log f_{ϑ₀,η}| ≤ Cw_{γ'}`, `2γ' > d`, on the bounded convex `H'`
  (`NuisScoreBound`, 51p) and the mixed bound `|∂_η∂_a log f_{ϑ₀,η}| ≤ Cw_{γ'}` (`ass:scorebounds`);
  `|∇_ω log f_{ϑ,η}| ≤ C(1+|ω|)^{-1}` on `Θ' × H'`;
* (ii) nondegeneracy: the normalised Gram matrix of `1`, `s^{(K)}_β = ∂_βlog f₀ + 2log K` and the `s_j` in
  `L²({1 ≤ |ω| ≤ K})` has eigenvalues bounded away from zero for large `K`, and `b_j(K)² ≥ c∫_{1≤|ω|≤K}w_{γ_j}²`;
* (iii) separation on bands, for `ϑ ∈ Θ`, `η ∈ H`, large `K`, `|β−β₀| ≥ 1/log K`;
* (iv) identifiability near the truth (nuisance at `η₀`), with `Q^{(K)}` in the coordinates centred at `K` and the
  envelope `1 + |log((1+|ω|)/K)|` for `β`.

Not included (not used by the results built on the package so far): `ass:F`(iii) (`ω`-regularity of the scores at
every point) and the gradient part of `ass:nlnondeg` for the `θ_j`. Leaving hypotheses out only makes the results
stronger.

Derived here:
* **`NlBetaAss_52m.quNearF_52m`**: `QuNearF Θ' H w R (C + log 2) (C_η R_H)` (the hypotheses of the general-family near
  region of `prop:qumle` and of `NlBetaNoisySymb_52m`), with `w_j = w_{γ_j}`;
* **`ell_add_tau_52m`**, **`Dℓ_add_tau_52m`**: `∂_τℓ ≡ 1` makes `τ` a free log-scale, `ℓ(ϑ+te_τ) = ℓ(ϑ)+t` and
  `Dℓ(ϑ+te_τ) = Dℓ(ϑ)`;
* **`NlBetaAss_52m.quNearF2_52m`**: `QuNearF2 Θ' H w C D²ℓ` — the second derivatives involving `τ` vanish ("derivatives
  of `∂_τ log f = 1` vanish", l.603), so the paper's three bounds give the `menv2` form.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The centred `β`-score at frequency `K`: `s^{(K)}_β = ∂_βlog f₀ + 2log K`. -/
def sβK_52m (K : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log K

/-- The score system of `ass:nlbeta`(ii) at frequency `K`: `1` for `τ`, `s^{(K)}_β` for `β`, `s_j` otherwise. -/
def gramSys_52m (K : ℝ) (a : Fin q) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if a = P.iτ then 1 else if a = P.iβ then P.sβK_52m K ω else P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1)

/-- The band `{1 ≤ |ω| ≤ K}`. -/
def bandK_52m (K : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {ω | 1 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K}

/-- The envelopes of `Q^{(K)}` (`ass:nlglobal`, `ass:nlbeta`(iv)): `1` for `τ`,
`1 + |log((1+|ω|)/K)|` for `β`, `w_{γ_j}` otherwise. -/
def envK_52m (γ : Fin q → ℝ) (K : ℝ) (a : Fin q) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if a = P.iτ then 1 else if a = P.iβ then 1 + |Real.log ((1 + ‖ω‖) / K)| else GaussianLean.R1.wP (γ a) ω

/-- The coordinates centred at `K`: `τ^c = τ − 2(β−β₀)log K`, the others unchanged. -/
def centK_52m (K : ℝ) (θ : Fin q → ℝ) : Fin q → ℝ :=
  fun a => if a = P.iτ then θ a - 2 * (θ P.iβ - P.β0) * Real.log K else θ a

/-- `Q^{(K)}(ϑ) = Σₐ(ϑ^c_a − ϑ^c_{0a})²∫_{|ω|≤K}(m^{(K)}_a)²`. -/
def QK_52m (γ : Fin q → ℝ) (K : ℝ) (θ : Fin q → ℝ) : ℝ :=
  ∑ a, (P.centK_52m K θ a - P.centK_52m K P.ϑ0 a) ^ 2 *
    ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≤ K}, P.envK_52m γ K a ω ^ 2

/-- **`ass:nlbeta` together with `ass:F` on `Θ'` (`supp/part2.tex` l.540–560)** for a general `NlBetaFamily`. -/
structure NlBetaAss_52m (Θ Θ' : Set (Fin q → ℝ)) (H H' : Set (P2Vec r)) (βlo βhi : ℝ) (γ : Fin q → ℝ)
    (γ' : ℝ) (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (c C : ℝ) : Prop where
  /-- `Θ` is a compact box containing `ϑ₀` in its interior. -/
  box : ∃ θlo θhi : Fin q → ℝ, Θ = Icc θlo θhi
  mem_int : P.ϑ0 ∈ interior Θ
  /-- `Θ'` a bounded open convex neighbourhood (of `Θ`). -/
  sub : Θ ⊆ Θ'
  isOpen' : IsOpen Θ'
  convex' : Convex ℝ Θ'
  bdd' : Bornology.IsBounded Θ'
  /-- The smoothness ranges over `[β₋,β₊]` on `Θ'`, `β₋ > d/2`. -/
  βrange : ∀ θ ∈ Θ', θ P.iβ ∈ Icc βlo βhi
  βlo_gt : (d : ℝ) < 2 * βlo
  /-- `H` compact convex with `η₀ ∈ H ⊆ H'`. -/
  Hcpt : IsCompact H
  Hconv : Convex ℝ H
  η0mem : P.η0 ∈ H
  c_pos : 0 < c
  /-- (i) two-sided power bound with the smoothness coordinate. -/
  twoSided : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω,
    c * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ η ω) ∧ Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))
  /-- `ass:F`: the orders `γ_j ∈ [0,d/2]` of the coordinates other than `τ`, `β`. -/
  γ_nonneg : ∀ j, 0 ≤ γ j
  γ_le : ∀ j, γ j ≤ (d : ℝ) / 2
  /-- `ass:F`(i). -/
  Fβ : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, |P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ C
  Fj : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ j, j ≠ P.iτ → j ≠ P.iβ → ∀ ω,
    |P.Dℓ θ η ω (Pi.single j 1)| ≤ C * GaussianLean.R1.wP (γ j) ω
  /-- `ass:F`(ii): `D²ℓ` is the derivative of the score; `|∂_j∂_k| ≤ Cw_jw_k`, `|∂_j∂_β| ≤ Cw_j` (both orders),
  `|∂²_β| ≤ C` (the coordinates other than `τ`; those involving `τ` vanish, `D2_tau`). -/
  D2 : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ
  F2jk : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω j k, j ≠ P.iτ → j ≠ P.iβ → k ≠ P.iτ → k ≠ P.iβ →
    |D2ℓ θ η ω j (Pi.single k 1)| ≤ C * (GaussianLean.R1.wP (γ j) ω * GaussianLean.R1.wP (γ k) ω)
  F2jβ : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω j, j ≠ P.iτ → j ≠ P.iβ →
    |D2ℓ θ η ω j (Pi.single P.iβ 1)| ≤ C * GaussianLean.R1.wP (γ j) ω ∧
    |D2ℓ θ η ω P.iβ (Pi.single j 1)| ≤ C * GaussianLean.R1.wP (γ j) ω
  F2ββ : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, |D2ℓ θ η ω P.iβ (Pi.single P.iβ 1)| ≤ C
  /-- `ass:F`: `ϑ ↦ log f_ϑ(ω)` is `C²` on `Θ'` (the second derivative is continuous). -/
  D2cont : ∀ η ∈ H', ∀ ω a, ContinuousOn (fun θ => D2ℓ θ η ω a) Θ'
  /-- The nuisance bounds of Section `sec:nuggetlan` (score form, at the truth; 51p). -/
  nuis : ∃ Cη RH : ℝ, P.NuisScoreBound H H' γ' Cη RH
  /-- The mixed second derivatives `∂_η∂_aℓ` at the truth: `|∂_η∂_a log f| ≤ Cw_aw_{γ'} ≤ Cw_{γ'}`
  (`ass:scorebounds`, "second derivatives bounded by `Cw_aw_b`", `w_η = w_{γ'}`, `w_a ≤ 1`). -/
  nuisMixed : ∀ η ∈ H', ∀ ω a, ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivWithinAt (fun e => P.Dℓ P.ϑ0 e ω (Pi.single a 1)) G H' η ∧ ‖G‖ ≤ C * GaussianLean.R1.wP γ' ω
  /-- `|∇_ω log f_{ϑ,η}(ω)| ≤ C(1+|ω|)^{-1}` on `Θ' × H'`. -/
  gradω : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    HasFDerivAt (P.ℓ θ η) G ω ∧ ‖G‖ ≤ C * (1 + ‖ω‖) ⁻¹
  /-- (ii) nondegeneracy: `b_j(K)² ≥ c∫_{1≤|ω|≤K}w_{γ_j}²` for the coordinates other than `τ`, `β`, and the
  normalised Gram matrix of `1`, `s^{(K)}_β`, `s_j` in `L²({1≤|ω|≤K})` has eigenvalues `≥ c` for large `K`. -/
  nondeg_b : ∀ᶠ K in atTop, ∀ j, j ≠ P.iτ → j ≠ P.iβ →
    c * ∫ ω in bandK_52m (d := d) K, GaussianLean.R1.wP (γ j) ω ^ 2 ≤
      ∫ ω in bandK_52m (d := d) K, P.Dℓ P.ϑ0 P.η0 ω (Pi.single j 1) ^ 2
  gram : ∀ᶠ K in atTop, ∀ v : Fin q → ℝ,
    c * ∑ a, v a ^ 2 * ∫ ω in bandK_52m (d := d) K, P.gramSys_52m K a ω ^ 2 ≤
      ∫ ω in bandK_52m (d := d) K, (∑ a, v a * P.gramSys_52m K a ω) ^ 2
  /-- (iii) separation on bands. -/
  sep : ∀ᶠ K in atTop, ∀ θ ∈ Θ, ∀ η ∈ H, 1 / Real.log K ≤ |θ P.iβ - P.β0| → ∀ a : ℝ,
    c * min ((θ P.iβ - P.β0) ^ 2) 1 ≤
      K ^ (-(d : ℝ)) * ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
        min ((P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω - a) ^ 2) 1
  /-- (iv) identifiability near the truth, nuisance at `η₀`. -/
  nearID : ∀ C0 : ℝ, ∃ c' C1 : ℝ, 0 < c' ∧ 0 < C1 ∧ ∀ᶠ K in atTop, ∀ θ ∈ Θ,
    |θ P.iβ - P.β0| ≤ C0 / Real.log K →
      c' * P.QK_52m γ K θ - C1 ≤
        ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≤ K}, (Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2

/-! ### `τ` is a free log-scale -/

/-- The line `s ↦ θ + s•v` has derivative `v`. -/
lemma hasDerivAt_line_52m {q : ℕ} (θ v : Fin q → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => θ + s • v) v s :=
  (((hasDerivAt_id s).smul_const v).const_add θ).congr_deriv (one_smul ℝ v)

/-- `∂_τℓ ≡ 1` gives `ℓ(ϑ + te_τ) = ℓ(ϑ) + t`. -/
theorem ell_add_tau_52m (θ : Fin q → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    P.ℓ (θ + t • (Pi.single P.iτ 1 : Fin q → ℝ)) η ω = P.ℓ θ η ω + t := by
  set e : Fin q → ℝ := Pi.single P.iτ 1 with he
  set g : ℝ → ℝ := fun s => P.ℓ (θ + s • e) η ω - s with hgdef
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h := ((P.d1 (θ + s • e) η ω).comp_hasDerivAt (f := fun s : ℝ => θ + s • e) s
      (hasDerivAt_line_52m θ e s)).sub (hasDerivAt_id s)
    have h' : HasDerivAt g (P.Dℓ (θ + s • e) η ω e - 1) s := h
    rw [he, P.score_τ, sub_self] at h'
    exact h'
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [g, zero_smul, add_zero, sub_zero] at hc
  linarith

/-- `Dℓ(ϑ + te_τ) = Dℓ(ϑ)`: the score does not depend on `τ`. -/
theorem Dℓ_add_tau_52m (θ : Fin q → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    P.Dℓ (θ + t • (Pi.single P.iτ 1 : Fin q → ℝ)) η ω = P.Dℓ θ η ω := by
  set e : Fin q → ℝ := Pi.single P.iτ 1 with he
  have hc : HasFDerivAt (fun θ' : Fin q → ℝ => θ' + t • e) (ContinuousLinearMap.id ℝ (Fin q → ℝ)) θ :=
    (hasFDerivAt_id θ).add_const _
  have h1 : HasFDerivAt (fun θ' => P.ℓ (θ' + t • e) η ω) (P.Dℓ (θ + t • e) η ω) θ :=
    (P.d1 (θ + t • e) η ω).comp (g := fun t => P.ℓ t η ω) θ hc
  have h2 : HasFDerivAt (fun θ' => P.ℓ (θ' + t • e) η ω) (P.Dℓ θ η ω) θ := by
    refine ((P.d1 θ η ω).add_const t).congr_of_eventuallyEq (Eventually.of_forall fun θ' => ?_)
    exact P.ell_add_tau_52m θ' η ω t
  exact h1.unique h2

/-- The second derivatives involving `τ` vanish: `D²ℓ(e_τ, ·) = 0` and `D²ℓ(·, e_τ) = 0`. -/
theorem D2_tau_52m {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {θ : Fin q → ℝ} {η : P2Vec r} {ω : EuclideanSpace ℝ (Fin d)} {a : Fin q}
    (hD : HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (D2ℓ θ η ω a) θ) :
    D2ℓ θ η ω a (Pi.single P.iτ 1) = 0 ∧ (a = P.iτ → D2ℓ θ η ω a = 0) := by
  set e : Fin q → ℝ := Pi.single P.iτ 1 with he
  constructor
  · have h := hD.comp_hasDerivAt_of_eq (f := fun s : ℝ => θ + s • e) (x := 0) (hasDerivAt_line_52m θ e 0)
      (by simp)
    have hc : HasDerivAt (fun s : ℝ => P.Dℓ (θ + s • e) η ω (Pi.single a 1)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (P.Dℓ θ η ω (Pi.single a 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      show P.Dℓ (θ + s • e) η ω (Pi.single a 1) = P.Dℓ θ η ω (Pi.single a 1)
      rw [he, P.Dℓ_add_tau_52m]
    exact h.unique hc
  · intro ha
    subst ha
    have hc : HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single P.iτ 1)) (0 : (Fin q → ℝ) →L[ℝ] ℝ) θ := by
      refine (hasFDerivAt_const (1 : ℝ) θ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [P.score_τ]
    exact hD.unique hc

/-! ### The near-region hypotheses from the package -/

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

lemma log_one_add_sq_le_52m (t : ℝ) (ht : 0 ≤ t) :
    |2 * Real.log (1 + t) - Real.log (1 + t ^ 2)| ≤ Real.log 2 := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have h2 : 0 < 1 + t := by linarith
  have e : 2 * Real.log (1 + t) - Real.log (1 + t ^ 2) = Real.log ((1 + t) ^ 2 / (1 + t ^ 2)) := by
    rw [Real.log_div (by positivity) h1.ne', Real.log_pow]; push_cast; ring
  rw [e]
  have hlo : 1 ≤ (1 + t) ^ 2 / (1 + t ^ 2) := by rw [le_div_iff₀ h1]; nlinarith
  have hhi : (1 + t) ^ 2 / (1 + t ^ 2) ≤ 2 := by rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (t - 1)]
  rw [abs_of_nonneg (Real.log_nonneg hlo)]
  exact Real.log_le_log (by linarith) hhi

/-- The jet set `Θ'` is bounded in the `ℓ¹` distance from `ϑ₀`. -/
lemma NlBetaAss_52m.exists_R_52m {h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C} :
    ∃ R, ∀ θ ∈ Θ', ∑ a, |θ a - P.ϑ0 a| ≤ R := by
  obtain ⟨M, hM⟩ := h.bdd'.exists_norm_le
  refine ⟨∑ _a : Fin q, (M + ‖P.ϑ0‖), fun θ hθ => Finset.sum_le_sum fun a _ => ?_⟩
  calc |θ a - P.ϑ0 a| ≤ |θ a| + |P.ϑ0 a| := abs_sub _ _
    _ ≤ ‖θ‖ + ‖P.ϑ0‖ := add_le_add ((norm_le_pi_norm θ a).trans' (le_of_eq (Real.norm_eq_abs _).symm))
        ((norm_le_pi_norm P.ϑ0 a).trans' (le_of_eq (Real.norm_eq_abs _).symm))
    _ ≤ M + ‖P.ϑ0‖ := by linarith [hM θ hθ]

lemma NlBetaAss_52m.ϑ0_mem_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : P.ϑ0 ∈ Θ' :=
  h.sub (interior_subset h.mem_int)

lemma NlBetaAss_52m.C_nonneg_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : 0 ≤ C := by
  have hH' : P.η0 ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem
  exact (abs_nonneg _).trans (h.Fβ _ h.ϑ0_mem_52m _ hH' 0)

/-- **`QuNearF` from the package** (on `Θ' × H`, `w_j = w_{γ_j}`): `ass:F`(i) in the form `|∂_βℓ + 2log(1+|ω|)| ≤
C + log 2`, the bound `R` of `Θ'`, and the nuisance bracket `B_H = C_ηR_H` (from `NuisScoreBound`). -/
theorem NlBetaAss_52m.quNearF_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    ∃ R BH : ℝ, P.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) BH := by
  obtain ⟨R, hR⟩ := h.exists_R_52m
  obtain ⟨Cη, RH, hn⟩ := h.nuis
  have hdec := hn.nuisDecay
  refine ⟨R, Cη * RH, ⟨h.convex', h.ϑ0_mem_52m, hR, fun j ω => wP_nonneg _ ω,
    fun j ω => wP_le_one (h.γ_nonneg j) ω, ?_, ?_, ?_, h.η0mem⟩⟩
  · intro θ hθ η hη ω
    have h1 := h.Fβ θ hθ η (hn.sub hη) ω
    have h2 := log_one_add_sq_le_52m ‖ω‖ (norm_nonneg ω)
    calc |P.Dℓ θ η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)|
        = |(P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) +
            (2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro θ hθ η hη j hjτ hjβ ω
    refine (h.Fj θ hθ η (hn.sub hη) j hjτ hjβ ω).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]) (wP_nonneg _ ω)
  · intro η hη ω
    refine (hdec.dec η hη ω).trans ?_
    have hCR : 0 ≤ Cη * RH := by
      have := hdec.dec P.η0 h.η0mem 0
      simp only [sub_self, abs_zero] at this
      exact nonneg_of_mul_nonneg_left this (by unfold GaussianLean.R1.wP; positivity)
    exact mul_le_of_le_one_right hCR (wP_le_one (by linarith [hdec.gt, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]) ω)

/-- **`QuNearF2` from the package** (on `Θ' × H`): the second-derivative bound in the `menv2` form
(`menv2_τ = 0`, `menv2_β = 1`, `menv2_j = w_{γ_j}`), with the derivatives involving `τ` vanishing. -/
theorem NlBetaAss_52m.quNearF2_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    P.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) C D2ℓ := by
  obtain ⟨Cη, RH, hn⟩ := h.nuis
  refine ⟨fun θ hθ η hη ω a => h.D2 θ hθ η (hn.sub hη) ω a, fun θ hθ η hη ω a b => ?_⟩
  have hη' := hn.sub hη
  have hC := h.C_nonneg_52m
  obtain ⟨hτb, hτa⟩ := P.D2_tau_52m (h.D2 θ hθ η hη' ω a)
  by_cases haτ : a = P.iτ
  · rw [hτa haτ]
    simp
    exact mul_nonneg hC (mul_nonneg (P.menv2_nonneg _ (fun j ω => wP_nonneg _ ω) a ω)
      (P.menv2_nonneg _ (fun j ω => wP_nonneg _ ω) b ω))
  by_cases hbτ : b = P.iτ
  · subst hbτ; rw [hτb]; simp only [abs_zero]
    exact mul_nonneg hC (mul_nonneg (P.menv2_nonneg _ (fun j ω => wP_nonneg _ ω) a ω)
      (P.menv2_nonneg _ (fun j ω => wP_nonneg _ ω) _ ω))
  simp only [menv2, haτ, hbτ, ite_false]
  by_cases haβ : a = P.iβ
  · subst haβ
    by_cases hbβ : b = P.iβ
    · subst hbβ; simpa using h.F2ββ θ hθ η hη' ω
    · simp only [hbβ, ite_true, ite_false, one_mul]
      exact (h.F2jβ θ hθ η hη' ω b hbτ hbβ).2
  · by_cases hbβ : b = P.iβ
    · subst hbβ; simp only [haβ, ite_true, ite_false, mul_one]
      exact (h.F2jβ θ hθ η hη' ω a haτ haβ).1
    · simp only [haβ, hbβ, ite_false]
      exact h.F2jk θ hθ η hη' ω a b haτ haβ hbτ hbβ

/-- `QuNearF2` is monotone in the constant. -/
lemma QuNearF2.mono_52m {Θc : Set (Fin q → ℝ)} {Hc : Set (P2Vec r)} {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw0 : ∀ j ω, 0 ≤ w j ω) {CF CF' : ℝ} (hle : CF ≤ CF') (h : P.QuNearF2 Θc Hc w CF D2ℓ) :
    P.QuNearF2 Θc Hc w CF' D2ℓ :=
  ⟨h.D2, fun θ hθ η hη ω a b => (h.F2 θ hθ η hη ω a b).trans (mul_le_mul_of_nonneg_right hle
    (mul_nonneg (P.menv2_nonneg w hw0 a ω) (P.menv2_nonneg w hw0 b ω)))⟩

/-- `QuNearF2` with the constant `C + log 2` of `quNearF`. -/
theorem NlBetaAss_52m.quNearF2log_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    P.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ :=
  QuNearF2.mono_52m (fun j ω => wP_nonneg _ ω)
    (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]) h.quNearF2_52m

end NlBetaFamily

end MLEJets.NlBeta
