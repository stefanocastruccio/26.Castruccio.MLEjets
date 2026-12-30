import MLEJets.GridTaper.ClosedformA1Unknown
import MLEJets.Bridge.GridCompanion5bMatern

/-!
# Companion Assumption 4 (`AssD`) for the two-function Matérn family, and `cor:closedform` (a1) with `ν` unknown

The family `b_j(ω; β') = (α_r² + |ω|²)^{-(β'+j)}`, `j = 0, 1` (`bJ1β`), with `e ≡ 1`, `ℓ ≡ 0` (`ellJ1`),
`γ = (0, 2)`, `γR = 4`, on `𝓑 = (d/2, hi)`:

* `withPw`: the Matérn parameters with smoothness moved to `β'` (`pw = β'`), so `assC_bJ1` applies at every `β'`.
* `assC_unif_core`: the constants of `assC_bJ1` uniform in `pw ≤ hi`.
* `deriv_bdd_bJ1β`, `deriv_symbol_bJ1β`, `log_expansion_bJ1β`: from the `J = 0` lemmas (`deriv_bdd_mB`, …) at
  `β' + j`, since `b_j(·; β') = b₀(·; β' + j)` (`∂_β b_j + 2 log|ω| b_j = −log(1 + α_r²/|ω|²) b_j`).
* **`assD_bJ1β`**: `AssD` for the family.
* **`closedform_a1_d4_unknown_bundle'`**: `closedform_a1_d4_unknown_bundle` with `AssD` discharged.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic
open GaussianLean.Poisson GaussianLean.MaternKernel Metric

noncomputable section

namespace MLEJets.Bridge.MaternGrid

/-- `ℓ_j ≡ 0`. -/
def ellJ1 {d : ℕ} : ℝ → Fin 2 → Freq d → ℝ := fun _ _ _ => 0

/-- `K ∪ (K + 1) ⊆ (lo, hi + 1)` for `K ⊆ (lo, hi)` (general). -/
lemma union_shift_subset {K : Set ℝ} {lo hi : ℝ} (hK : K ⊆ Set.Ioo lo hi) :
    K ∪ (fun x => x + 1) '' K ⊆ Set.Ioo lo (hi + 1) := by
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact ⟨(hK hx).1, by linarith [(hK hx).2]⟩
  · exact ⟨by linarith [(hK hy).1], by linarith [(hK hy).2]⟩

lemma union_shift_mem {K : Set ℝ} {β' : ℝ} (hβ' : β' ∈ K) (j : Fin 2) :
    β' + ((j : ℕ) : ℝ) ∈ K ∪ (fun x => x + 1) '' K := by
  have : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
  rcases this with h | h <;> rw [h]
  · left; simpa using hβ'
  · right; exact ⟨β', hβ', by simp⟩

namespace MaternParams

variable {d : ℕ} (P : MaternParams d)

/-- The Matérn parameters with the smoothness index moved to `pw = β'`. -/
def withPw (β' : ℝ) (h : (d : ℝ) / 2 < β') : MaternParams d :=
  { P with ν := β' - d / 2, ν_pos := by linarith }

lemma withPw_pw {β' : ℝ} (h : (d : ℝ) / 2 < β') : (P.withPw β' h).pw = β' := by
  show β' - d / 2 + d / 2 = β'; ring

lemma withPw_a' {β' : ℝ} (h : (d : ℝ) / 2 < β') : (P.withPw β' h).a' = P.a' := rfl

lemma withPw_bJ1 {β' : ℝ} (h : (d : ℝ) / 2 < β') : (P.withPw β' h).bJ1 = P.bJ1β β' := by
  funext j ω; simp only [bJ1, bJ1β, withPw_pw, withPw_a']

/-- Assumption 3 for `b(·; β')`, every `β' > d/2`. -/
theorem assC_bJ1β (hd : 0 < d) {β' : ℝ} (h : (d : ℝ) / 2 < β') : AssC (P.bJ1β β') eJ1 β' γJ1 4 := by
  have H := (P.withPw β' h).assC_bJ1 hd
  rwa [withPw_bJ1, withPw_pw] at H

/-- The constants of `assC_bJ1`, uniform in `pw ≤ hi`. -/
theorem assC_unif_core (Q : MaternParams d) {hi : ℝ} (hpw : Q.pw ≤ hi) :
    (∀ j ω, |Q.bJ1 j ω| ≤ max 1 ((Q.a' ^ 2) ^ (-(hi + 1)))) ∧
    (∀ ω, max (Q.a' ^ 2) 1 ^ (-hi) * (1 + ‖ω‖) ^ (-(2 * Q.pw)) ≤ Q.bJ1 0 ω ∧
      Q.bJ1 0 ω ≤ (min (Q.a' ^ 2) 1 / 2) ^ (-hi) * (1 + ‖ω‖) ^ (-(2 * Q.pw))) ∧
    (∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k (fun ω => Q.bJ1 j ω - ∑ i, Q.TJ1 j i * jetTerm (eJ1 i) (2 * Q.pw + γJ1 i) ω) ω‖ ≤
        (3 * mwK 2 hi (Q.a' ^ 2) + 3 * mwK 1 (hi + 1) (Q.a' ^ 2)) * ‖ω‖ ^ (-(2 * Q.pw + 4) - k)) := by
  have ha := Q.a'_pos
  have ha2 : 0 < Q.a' ^ 2 := by positivity
  have hp0 := Q.pw_nonneg
  have hi0 : 0 ≤ hi := hp0.trans hpw
  refine ⟨fun j ω => ?_, fun ω => ?_, fun j k hk ω hω => ?_⟩
  · rw [abs_of_pos (Q.bJ1_pos j ω)]
    show (Q.a' ^ 2 + ‖ω‖ ^ 2) ^ (-(Q.pw + (j : ℕ))) ≤ _
    have hx := Q.base_pos ω
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hj1 : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (j : ℕ) ≤ 1)
    by_cases h1x : 1 ≤ Q.a' ^ 2 + ‖ω‖ ^ 2
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)).trans (le_max_left _ _)
    · push Not at h1x
      refine (Real.rpow_le_rpow_of_exponent_ge hx h1x.le (by linarith : -(hi + 1) ≤ -(Q.pw + (j : ℕ)))).trans ?_
      refine (Real.rpow_le_rpow_of_nonpos ha2 (by nlinarith [norm_nonneg ω]) (by linarith)).trans
        (le_max_right _ _)
  · rw [Q.bJ1_zero_eq]
    have hlo := maternKernel_lo (d := d) Q.pw_nonneg ha (le_of_eq (abs_of_pos ha).symm)
      (le_of_eq (abs_of_pos ha)) (WithLp.ofLp ω)
    have hhi := maternKernel_hi (d := d) Q.pw_nonneg ha (le_of_eq (abs_of_pos ha).symm) (WithLp.ofLp ω)
    simp only [WithLp.toLp_ofLp] at hlo hhi
    have ht : 0 ≤ (1 + ‖ω‖) ^ (-(2 * Q.pw)) := Real.rpow_nonneg (by positivity) _
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) hlo
      exact Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith)
    · refine hhi.trans (mul_le_mul_of_nonneg_right ?_ ht)
      have hm0 : 0 < min (Q.a' ^ 2) 1 / 2 := by positivity
      exact Real.rpow_le_rpow_of_exponent_ge hm0 (by linarith [min_le_right (Q.a' ^ 2) 1]) (by linarith)
  · have hK2 := mwK_nonneg 2 hi0 (Q.a' ^ 2)
    have hK1 := mwK_nonneg 1 (by linarith : (0 : ℝ) ≤ hi + 1) (Q.a' ^ 2)
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * Q.pw + 4) - (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    fin_cases j
    · have H := mwR_symbol (V := Freq d) 2 (s := Q.pw) (S := hi) (A := Q.a' ^ 2) (B := 0) (R₀ := 1)
        Q.pw_nonneg hpw le_rfl (by positivity) le_rfl (by have := sq_nonneg Q.a'; linarith)
        (Q.bJ1_sub_jet0) k hk ω hω
      have e : -(2 * Q.pw + 2 * ((2 : ℕ) : ℝ)) - (k : ℝ) = -(2 * Q.pw + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith
    · have H := mwR_symbol (V := Freq d) 1 (s := Q.pw + 1) (S := hi + 1) (A := Q.a' ^ 2) (B := 0) (R₀ := 1)
        (by linarith) (by linarith) le_rfl (by positivity) le_rfl (by have := sq_nonneg Q.a'; linarith)
        (Q.bJ1_sub_jet1) k hk ω hω
      have e : -(2 * (Q.pw + 1) + 2 * ((1 : ℕ) : ℝ)) - (k : ℝ) = -(2 * Q.pw + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith

/-- **`AssD.assC_unif` for `bJ1β`** on `(d/2, hi)`. -/
theorem assC_unif_bJ1β {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ M c₁ c₂ C : ℝ, 0 < c₁ ∧ ∀ β' ∈ K,
      (∀ j ω, |P.bJ1β β' j ω| ≤ M) ∧
      (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β')) ≤ P.bJ1β β' 0 ω ∧ P.bJ1β β' 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β'))) ∧
      (∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |(fun _ => eJ1) β' i y| ≤ M) ∧
      (∀ y ∈ sphere (0 : Freq d) 1, c₁ ≤ (fun _ => eJ1) β' 0 y) ∧
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
        ∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
          ‖iteratedFDeriv ℝ k (fun ω => P.bJ1β β' j ω -
            ∑ i, T j i * jetTerm ((fun _ => eJ1) β' i) (2 * β' + γJ1 i) ω) ω‖ ≤
            C * ‖ω‖ ^ (-(2 * β' + 4) - k) := by
  intro K hK _
  refine ⟨max 1 ((P.a' ^ 2) ^ (-(hi + 1))), max (P.a' ^ 2) 1 ^ (-hi), (min (P.a' ^ 2) 1 / 2) ^ (-hi),
    3 * mwK 2 hi (P.a' ^ 2) + 3 * mwK 1 (hi + 1) (P.a' ^ 2),
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _, fun β' hβ' => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have core := assC_unif_core (hi := hi) (P.withPw β' h1) (by rw [withPw_pw]; exact h2.le)
  rw [withPw_bJ1, withPw_pw, withPw_a'] at core
  obtain ⟨c1, c2, c3⟩ := core
  refine ⟨c1, c2, fun i y _ => ?_, fun y _ => ?_, (P.withPw β' h1).TJ1, fun j => ?_, fun i j h => ?_, c3⟩
  · show |(1 : ℝ)| ≤ _
    rw [abs_one]; exact le_max_left _ _
  · show _ ≤ (1 : ℝ)
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)
  · fin_cases j <;> simp [TJ1]
  · fin_cases i <;> fin_cases j <;> simp_all [TJ1]

/-- `b_j(·; β') = b₀(·; β' + j)`: the `β`-derivatives. -/
lemma iteratedDeriv_bJ1β (r : ℕ) (j : Fin 2) (ω : Freq d) (β' : ℝ) :
    iteratedDeriv r (fun β'' => P.bJ1β β'' j ω) β' =
      iteratedDeriv r (fun s => MaternC5b.mB (d := d) (P.a' ^ 2) s 0 ω) (β' + (j : ℕ)) :=
  congrFun (iteratedDeriv_comp_add_const (n := r) (f := fun s => MaternC5b.mB (d := d) (P.a' ^ 2) s 0 ω)
    (s := ((j : ℕ) : ℝ))) β'

/-- **`AssD.deriv_bdd` for `bJ1β`**. -/
theorem deriv_bdd_bJ1β (hd : 0 < d) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ j ω,
      |iteratedDeriv r (fun β'' => P.bJ1β β'' j ω) β'| ≤ C := by
  intro K hK hKc
  obtain ⟨C, hC⟩ := MaternC5b.deriv_bdd_mB (d := d) hd (pow_pos P.a'_pos 2) (hi := hi + 1)
    (K ∪ (fun x => x + 1) '' K) (union_shift_subset hK) (hKc.union (hKc.image (continuous_id.add continuous_const)))
  refine ⟨C, fun β' hβ' r hr j ω => ?_⟩
  rw [iteratedDeriv_bJ1β]
  exact hC _ (union_shift_mem hβ' j) r hr 0 ω

/-- **`AssD.deriv_symbol` for `bJ1β`**. -/
theorem deriv_symbol_bJ1β {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ a ≤ 2, ∀ j,
      ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ a (fun ω => iteratedDeriv r (fun β'' => P.bJ1β β'' j ω) β') ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + γJ1 j) - a) * (1 + Real.log ‖ω‖) ^ r := by
  intro K hK hKc
  obtain ⟨C, hC⟩ := MaternC5b.deriv_symbol_mB (d := d) (pow_pos P.a'_pos 2) (hi := hi + 1)
    (K ∪ (fun x => x + 1) '' K) (union_shift_subset hK) (hKc.union (hKc.image (continuous_id.add continuous_const)))
  refine ⟨C, fun β' hβ' r hr k hk j ω hω => ?_⟩
  have e : (fun ω : Freq d => iteratedDeriv r (fun β'' => P.bJ1β β'' j ω) β') =
      fun ω => iteratedDeriv r (fun s => MaternC5b.mB (d := d) (P.a' ^ 2) s 0 ω) (β' + (j : ℕ)) := by
    funext ω; exact P.iteratedDeriv_bJ1β r j ω β'
  have H := hC _ (union_shift_mem hβ' j) r hr k hk 0 ω hω
  have e2 : -(2 * (β' + ((j : ℕ) : ℝ)) + (fun _ : Fin (0 + 1) => (0 : ℝ)) 0) - (k : ℝ) =
      -(2 * β' + γJ1 j) - k := by simp only [γJ1]; ring
  rw [e2] at H
  rw [e]; exact H

/-- **`AssD.log_expansion` for `bJ1β`** (`ℓ ≡ 0`). -/
theorem log_expansion_bJ1β {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ a ≤ 2, ∀ j,
      ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ a (fun ω => deriv (fun β'' => P.bJ1β β'' j ω) β' -
            (-2 * Real.log ‖ω‖ + C5b.dirExt (ellJ1 β' j) ω) * P.bJ1β β' j ω) ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + γJ1 j) - 2 - a) * (1 + Real.log ‖ω‖) := by
  intro K hK hKc
  obtain ⟨C, hC⟩ := MaternC5b.log_expansion_mB (d := d) (pow_pos P.a'_pos 2) (hi := hi + 1)
    (K ∪ (fun x => x + 1) '' K) (union_shift_subset hK) (hKc.union (hKc.image (continuous_id.add continuous_const)))
  refine ⟨C, fun β' hβ' k hk j ω hω => ?_⟩
  have e : (fun ω : Freq d => deriv (fun β'' => P.bJ1β β'' j ω) β' -
      (-2 * Real.log ‖ω‖ + C5b.dirExt (ellJ1 β' j) ω) * P.bJ1β β' j ω) =
      fun ω => deriv (fun β'' => MaternC5b.mB (d := d) (P.a' ^ 2) β'' 0 ω) (β' + (j : ℕ)) -
        (-2 * Real.log ‖ω‖ + C5b.dirExt (MaternC5b.mEll (β' + (j : ℕ)) 0) ω) *
          MaternC5b.mB (d := d) (P.a' ^ 2) (β' + (j : ℕ)) 0 ω := by
    funext ω
    have := deriv_comp_add_const (fun s => MaternC5b.mB (d := d) (P.a' ^ 2) s 0 ω) ((j : ℕ) : ℝ) β'
    rw [← this]; rfl
  have H := hC _ (union_shift_mem hβ' j) k hk 0 ω hω
  have e2 : -(2 * (β' + ((j : ℕ) : ℝ)) + (fun _ : Fin (0 + 1) => (0 : ℝ)) 0) - 2 - (k : ℝ) =
      -(2 * β' + γJ1 j) - 2 - k := by simp only [γJ1]; ring
  rw [e2] at H
  rw [e]; exact H

lemma ell_unif_J1 (β' : ℝ) (j : Fin 2) (a : ℕ) (y : Freq d) :
    ‖iteratedFDeriv ℝ a (C5b.dirExt (ellJ1 (d := d) β' j)) y‖ ≤ 0 := by
  have : C5b.dirExt (ellJ1 (d := d) β' j) = fun _ => 0 := rfl
  rw [this]
  rcases a with _ | a
  · rw [norm_iteratedFDeriv_zero]; simp
  · rw [iteratedFDeriv_succ_const]; simp

/-- **Companion Assumption 4 (`AssD`) for the two-function Matérn family** `b_j(·; β') = (α_r² + |ω|²)^{-(β'+j)}`
on `𝓑 = (d/2, hi)`, `e ≡ 1`, `ℓ ≡ 0`, `γ = (0, 2)`, `γR = 4`, any `hi > p`, `d ≥ 1`. -/
theorem assD_bJ1β (hd : 0 < d) {hi : ℝ} (hhi : P.pw < hi) :
    C5b.AssD P.bJ1β (fun _ => eJ1) ellJ1 ((d : ℝ) / 2) hi P.pw γJ1 4 where
  mem := ⟨by unfold pw; linarith [P.ν_pos], hhi⟩
  assC β' hβ' := P.assC_bJ1β hd hβ'.1
  assC_unif := P.assC_unif_bJ1β
  ell_C2 β' _ j := by
    have : C5b.dirExt (ellJ1 (d := d) β' j) = fun _ => 0 := rfl
    rw [this]; exact contDiffOn_const
  ell_even _ _ _ := rfl
  ell_unif K _ _ := ⟨0, fun β' _ j a _ y _ => ell_unif_J1 β' j a y⟩
  smooth_beta j ω :=
    (contDiff_const.rpow ((contDiff_id.add contDiff_const).neg) fun _ => (P.base_pos ω).ne').contDiffOn
  deriv_bdd := P.deriv_bdd_bJ1β hd
  deriv_symbol := P.deriv_symbol_bJ1β
  log_expansion := P.log_expansion_bJ1β

section Closedform

variable (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
  {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **(a1) with `ν` unknown, ratio pilot, no remaining input**: `closedform_a1_d4_unknown_ratio` with `AssD`
discharged by `assD_bJ1β` (`𝓑 = (2, p + 1)`, `ℓ ≡ 0`). -/
theorem closedform_a1_d4_unknown_ratio'
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c).PosDef ∧
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c)⁻¹ 1 1 = 1 ∧
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P' :=
  P.closedform_a1_d4_unknown_ratio hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid (ℓ := ellJ1)
    (P.assD_bJ1β (by norm_num) (lt_add_one P.pw)) ξ hξ hY

/-- **`cor:closedform` (a1), Matérn range `d = 4`, smoothness unknown, bundled, no remaining input**:
`closedform_a1_d4_unknown_bundle` with `AssD` discharged by `assD_bJ1β`. CLT `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`
∧ `(J_h⁻¹)_{αα}J_{h,αα} → 1` ∧ bound/var `→ eff_tap` ∧ `0 < eff_tap ≤ 1` ∧ `< 1` unless the taper is flat. -/
theorem closedform_a1_d4_unknown_bundle'
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    Tendsto (fun n => (MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n))⁻¹ 1 1 *
      MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n) 1 1) atTop (𝓝 1) ∧
    Tendsto (fun n => (MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n))⁻¹ 1 1 /
      (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
      atTop (𝓝 (TaperEff.effTap volume χ Dd)) ∧
    0 < TaperEff.effTap volume χ Dd ∧ TaperEff.effTap volume χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), χ x ^ 2 = (∫ y, χ y ^ 2) / volume.real Dd) →
      TaperEff.effTap volume χ Dd < 1) :=
  P.closedform_a1_d4_unknown_bundle hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hD hDf hgrid (ℓ := ellJ1)
    (P.assD_bJ1β (by norm_num) (lt_add_one P.pw)) ξ hξ hY

end Closedform

end MaternParams

end MLEJets.Bridge.MaternGrid
