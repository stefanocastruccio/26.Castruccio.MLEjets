import MLEJets.Bridge.FarBrackets_56c
import MLEJets.Bridge.FarUBlocks
import MLEJets.FarBlockRows

/-!
# The part of `cor:far` common to the three settings

* `lawG Σ`: the Gaussian law `𝒩(0,Σ)` on `ℝ^n` (density `gaussDens`); `Lrat Σ₀ Σ x = log(dP_Σ/dP_{Σ₀})(x)`; `supEv`: the event
  `sup_{p ∈ A} L_n(p) ≥ -t` (supremum in the extended reals).
* `far_main_one`: `prop:far` at one `n` for a `FarSetting`: the bound of `P_{p₀}(sup_{𝒫_far} L_n ≥ -t)` from brackets on a finite
  set of cubes, (FR2) for the whole statistic, and (FR3).
* `far_consequences`: the consequences of a bound `Ne^{t/2-cκ}` along a filter.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean Metric Filter Topology MLEJets.FarBlocks
open scoped Matrix.Norms.L2Operator ENNReal

namespace MLEJets.Far56c

variable {d : ℕ}

/-- The law `𝒩(0,Σ)` on `ℝ^n`. -/
def lawG {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (gaussDens S x)

/-- The log-likelihood ratio `log(dP_Σ/dP_{Σ₀})(x)`. -/
def Lrat {n : ℕ} (S₀ S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (gaussDens S x / gaussDens S₀ x)

/-- The event `sup_{p ∈ A} L_n(p) ≥ -t`. -/
def supEv {n q : ℕ} (Sig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin q → ℝ) (A : Set (Fin q → ℝ)) (t : ℝ) :
    Set (Fin n → ℝ) := {x | ((-t : ℝ) : EReal) ≤ ⨆ p ∈ A, ((Lrat (Sig p₀) (Sig p) x : ℝ) : EReal)}

lemma gaussDens_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : Fin n → ℝ) : 0 < gaussDens S x := by
  have := hS.det_pos
  unfold gaussDens; positivity

/-- The event in density form, as in `prop_far`. -/
lemma supEv_subset {n q : ℕ} {Sig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin q → ℝ} {P A : Set (Fin q → ℝ)}
    (hA : A ⊆ P) (hp₀ : p₀ ∈ P) (hpd : ∀ p ∈ P, (Sig p).PosDef) (t : ℝ) :
    supEv Sig p₀ A t ⊆ {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens (Sig p₀) x) ≤
      ⨆ θ ∈ {θ : P | (θ : Fin q → ℝ) ∈ A}, ENNReal.ofReal (gaussDens (Sig θ) x)} := by
  intro x hx
  have h0 := gaussDens_pos (hpd p₀ hp₀) x
  have hx' : ((-t : ℝ) : EReal) ≤ ⨆ p ∈ A, ((Lrat (Sig p₀) (Sig p) x : ℝ) : EReal) := hx
  rw [Set.mem_setOf_eq]
  -- for every `ε > 0` some `p` has `L_n(p) > -t-ε`
  have key : ∀ ε > 0, ENNReal.ofReal (exp (-t - ε) * gaussDens (Sig p₀) x) ≤
      ⨆ θ ∈ {θ : P | (θ : Fin q → ℝ) ∈ A}, ENNReal.ofReal (gaussDens (Sig θ) x) := by
    intro ε hε
    have hlt : ((-t - ε : ℝ) : EReal) < ⨆ p ∈ A, ((Lrat (Sig p₀) (Sig p) x : ℝ) : EReal) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hx'
    obtain ⟨p, hp⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hpA, hp⟩ := lt_iSup_iff.1 hp
    have h1 := gaussDens_pos (hpd p (hA hpA)) x
    have h2 : -t - ε < Real.log (gaussDens (Sig p) x / gaussDens (Sig p₀) x) := EReal.coe_lt_coe_iff.1 hp
    rw [Real.lt_log_iff_exp_lt (div_pos h1 h0), lt_div_iff₀ h0] at h2
    exact (ENNReal.ofReal_le_ofReal h2.le).trans
      (le_iSup₂_of_le (⟨p, hA hpA⟩ : P) hpA le_rfl)
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (exp (-t - ε) * gaussDens (Sig p₀) x)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (exp (-t) * gaussDens (Sig p₀) x))) := by
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal (exp (-t - ε) * gaussDens (Sig p₀) x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

lemma supEv_empty {n q : ℕ} (Sig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin q → ℝ) (t : ℝ) :
    supEv Sig p₀ ∅ t = ∅ := by
  ext x; simp [supEv]

/-- The norm of a principal submatrix. -/
lemma norm_submatrix_le {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁] (A : Matrix κ κ ℝ)
    {e : κ₁ → κ} (he : Function.Injective e) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  set J : Matrix κ₁ κ ℝ := (1 : Matrix κ κ ℝ).submatrix e id
  have hJJ : J * Jᵀ = 1 := by
    simp only [J, transpose_submatrix, transpose_one]
    change (1 : Matrix κ κ ℝ).submatrix e (Equiv.refl κ) * (1 : Matrix κ κ ℝ).submatrix (Equiv.refl κ) e = 1
    rw [submatrix_mul_equiv (1 : Matrix κ κ ℝ) 1 e (Equiv.refl κ) e, Matrix.mul_one, submatrix_one e he]
  have hJ : ‖Jᵀ‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (Jᵀ)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hJJ] at h
    have h1 : ‖(1 : Matrix κ₁ κ₁ ℝ)‖ ≤ 1 := by
      rw [← diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
    nlinarith [norm_nonneg (Jᵀ)]
  have hJ' : ‖J‖ ≤ 1 := by
    have := Matrix.l2_opNorm_conjTranspose J
    rw [conjTranspose_eq_transpose_of_trivial] at this; linarith
  have e1 : A.submatrix e e = J * A * Jᵀ := by
    ext i j; simp [J, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [e1]
  calc _ ≤ ‖J * A‖ * ‖Jᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖J‖ * ‖A‖) * ‖Jᵀ‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = _ := by ring

/-- (FR2) normalisation: `D^{-1/2}(W M Wᵀ)D^{-1/2}`. -/
def nrmW {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → ℝ) (W : Matrix κ (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix κ κ ℝ := nrmDiag D * (W * M * Wᵀ) * nrmDiag D

lemma nrmW_add_smul {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → ℝ) (W : Matrix κ (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : nrmW D W (M + s • 1) = nrmW D W M + s • nrmW D W 1 := by
  unfold nrmW
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma nrmW_apply {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → ℝ) (W : Matrix κ (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : κ) :
    nrmW D W M i j = (√(D i))⁻¹ * (W * M * Wᵀ) i j * (√(D j))⁻¹ := by
  unfold nrmW nrmDiag; rw [mul_diagonal, diagonal_mul]

lemma nrmW_submatrix {n : ℕ} {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁] (D : κ → ℝ)
    (W : Matrix κ (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (f : κ₁ → κ) :
    nrmW (fun i => D (f i)) (W.submatrix f id) M = (nrmW D W M).submatrix f f := by
  ext i j
  rw [submatrix_apply, nrmW_apply, nrmW_apply]
  congr 2

lemma norm_submatrix_sub_one_le {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁] (A : Matrix κ κ ℝ)
    {e : κ₁ → κ} (he : Function.Injective e) : ‖A.submatrix e e - 1‖ ≤ ‖A - 1‖ := by
  have h : A.submatrix e e - 1 = (A - 1).submatrix e e := by
    ext i j; simp [Matrix.one_apply, he.eq_iff]
  rw [h]; exact norm_submatrix_le (A - 1) he

/-- The inclusion `S ⊕ S → K ⊕ K`. -/
def inclK {κ' : Type*} {S K : Finset κ'} (hS : S ⊆ K) : S ⊕ S → K ⊕ K :=
  Sum.map (fun k => ⟨k, hS k.2⟩) fun k => ⟨k, hS k.2⟩

lemma inclK_injective {κ' : Type*} {S K : Finset κ'} (hS : S ⊆ K) : Function.Injective (inclK hS) :=
  Sum.map_injective.2 ⟨fun a b h => Subtype.ext (congrArg (fun z : K => (z : κ')) h),
    fun a b h => Subtype.ext (congrArg (fun z : K => (z : κ')) h)⟩

lemma nomOn_incl {κ' : Type*} {S K : Finset κ'} (hS : S ⊆ K) (D : κ' → ℝ) :
    (fun i => nomOn D K (inclK hS i)) = nomOn D S := by
  funext i; rcases i with k | k <;> rfl

/-- **`prop:far` at one `n`** for a finite family of brackets `(Σ⁻_Q, Σ[f⁺_Q] + s_Q I)` indexed by `Q ∈ s`, the statistic `W` on
`𝒦` with nominal values `D₀`, `D_Q`, and (FR2) for the whole statistic only. -/
theorem far_main_one {n q : ℕ} {κ' : Type*} [DecidableEq κ'] {Sig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin q → ℝ} {P A : Set (Fin q → ℝ)} (hA : A ⊆ P) (hp₀ : p₀ ∈ P) (hpd : ∀ p ∈ P, (Sig p).PosDef)
    (s : Finset (Fin q → ℝ)) (cub : (Fin q → ℝ) → Set (Fin q → ℝ)) (hcov : A ⊆ ⋃ Q ∈ s, cub Q)
    {Sm Ssig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ} {sQ : (Fin q → ℝ) → ℝ} {S₀sig : Matrix (Fin n) (Fin n) ℝ} {s₀ : ℝ}
    (hS₀ : Sig p₀ = S₀sig + s₀ • 1) (hs₀ : 0 ≤ s₀) (hsQ : ∀ Q ∈ s, 0 ≤ sQ Q) (hsym : ∀ Q ∈ s, (Ssig Q).IsHermitian)
    (hSm : ∀ Q ∈ s, (Sm Q).PosDef) {δ δ' ε ε' c₀ L : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hεε : ε + ε' ≤ 1 / 20)
    (hb1 : ∀ Q ∈ s, ∀ p ∈ cub Q, p ∈ P → (Sig p - Sm Q).PosSemidef)
    (hb2 : ∀ Q ∈ s, ∀ p ∈ cub Q, p ∈ P → (Ssig Q + sQ Q • 1 - Sig p).PosSemidef)
    (hbδ : ∀ Q ∈ s, (exp δ • Sm Q - (Ssig Q + sQ Q • 1)).PosSemidef)
    (hsub : ∀ Q ∈ s, (Ssig Q + sQ Q • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (K : Finset κ') (W : Matrix (K ⊕ K) (Fin n) ℝ) {D₀ : κ' → ℝ} {DQ : (Fin q → ℝ) → κ' → ℝ} (hD₀ : ∀ k, 0 < D₀ k)
    (hDQ : ∀ Q ∈ s, ∀ k, 0 < DQ Q k)
    (hN₀ : ‖nrmW (nomOn D₀ K) W S₀sig - 1‖ ≤ ε) (hNQ : ∀ Q ∈ s, ‖nrmW (nomOn (DQ Q) K) W (Ssig Q) - 1‖ ≤ ε)
    (hNn₀ : s₀ * ‖nrmW (nomOn D₀ K) W 1‖ ≤ ε') (hNn : ∀ Q ∈ s, sQ Q * ‖nrmW (nomOn D₀ K) W 1‖ ≤ ε')
    (xc : (Fin q → ℝ) → κ' → ℝ) (hδ' : ∀ Q ∈ s, ∀ k ∈ K, |Real.log (DQ Q k / D₀ k) - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1) (t : ℝ) :
    lawG (Sig p₀) (supEv Sig p₀ A t) ≤ ENNReal.ofReal (s.card * exp (t / 2 + n * δ / 4 + cA * (2 * K.card) * δ' +
      CA * (2 * K.card) * (ε + ε') ^ 2 - cA * c₀ * (2 * K.card) / L ^ 2)) := by
  classical
  rcases s.eq_empty_or_nonempty with hse | hsne
  · have : A = ∅ := by rw [hse] at hcov; simpa using hcov
    rw [this, supEv_empty]; simp
  refine (measure_mono (supEv_subset hA hp₀ hpd t)).trans ?_
  -- complex form of the rows
  set w : κ' → Fin n → ℂ := fun k j =>
    if h : k ∈ K then ⟨W (Sum.inl ⟨k, h⟩) j, W (Sum.inr ⟨k, h⟩) j⟩ else 0
  have hwS : ∀ S (hS : S ⊆ K), rowsOn w S = W.submatrix (inclK hS) id := by
    intro S hS
    ext i j
    rcases i with k | k
    · show (w k j).re = W (Sum.inl ⟨k, hS k.2⟩) j
      simp only [w, dite_eq_left (hS k.2)]
    · show (w k j).im = W (Sum.inr ⟨k, hS k.2⟩) j
      simp only [w, dite_eq_left (hS k.2)]
  have hred : ∀ S (hS : S ⊆ K) (D : κ' → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      nrmDiag (nomOn D S) * (rowsOn w S * M * (rowsOn w S)ᵀ) * nrmDiag (nomOn D S) =
        (nrmW (nomOn D K) W M).submatrix (inclK hS) (inclK hS) := by
    intro S hS D M
    rw [hwS S hS, ← nrmW_submatrix, nomOn_incl]; rfl
  have hred1 : ∀ S (hS : S ⊆ K) (D : κ' → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      ‖nrmDiag (nomOn D S) * (rowsOn w S * M * (rowsOn w S)ᵀ) * nrmDiag (nomOn D S) - 1‖ ≤ ‖nrmW (nomOn D K) W M - 1‖ := by
    intro S hS D M
    rw [hred S hS]
    exact norm_submatrix_sub_one_le _ (inclK_injective hS)
  -- the truth with noise
  have hN₀' : ‖nrmW (nomOn D₀ K) W (Sig p₀) - 1‖ ≤ ε + ε' := by
    rw [hS₀, nrmW_add_smul, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add hN₀ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀]; exact hNn₀
  have hsp : ∀ Q : s, ((sQ Q : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := fun Q => PosSemidef.one.smul (hsQ Q Q.2)
  have hS := fun Q : s => farBlockRows_split w (hpd p₀ hp₀).isHermitian (hsym Q Q.2) (hsp Q) K hD₀ (hDQ Q Q.2)
    (ε := ε) (ε' := ε') (by linarith) fun S hSK =>
      ⟨(hred1 S hSK D₀ _).trans hN₀', (hred1 S hSK _ _).trans (hNQ Q Q.2), by
        rw [hred S hSK]
        refine (norm_submatrix_le _ (inclK_injective hSK)).trans ?_
        have : nrmW (nomOn D₀ K) W (sQ Q • 1) = sQ Q • nrmW (nomOn D₀ K) W 1 := by
          unfold nrmW; simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsQ Q Q.2)]; exact hNn Q Q.2⟩
  choose bp bm hplus hminus kp km hkp hkm hcard hx using hS
  haveI : Nonempty s := hsne.to_subtype
  have h := prop_far_of_blocks (Θ := P) (ι := s) (κ := κ') Finset.univ Finset.univ_nonempty {θ : P | (θ : Fin q → ℝ) ∈ A}
    (fun Q => {θ : P | (θ : Fin q → ℝ) ∈ cub Q}) (fun θ hθ => by
      obtain ⟨Q, hQ⟩ := Set.mem_iUnion.1 (hcov hθ)
      obtain ⟨hQs, hQ⟩ := Set.mem_iUnion.1 hQ
      exact ⟨⟨Q, hQs⟩, Finset.mem_univ _, hQ⟩)
    (Sig p₀) (fun θ => Sig θ) (fun Q => Sm Q) (fun Q => Ssig Q) (fun Q => sQ Q • 1) (hpd p₀ hp₀) (fun θ => hpd θ θ.2)
    (fun Q => hSm Q Q.2) (fun Q => hsub Q Q.2) δ δ' ε ε' c₀ L t hε hε' hεε
    (fun Q _ θ hθ => hb1 Q Q.2 θ hθ θ.2) (fun Q _ θ hθ => hb2 Q Q.2 θ hθ θ.2) (fun Q _ => hbδ Q Q.2) K
    (fun Q k => Real.log (DQ Q k / D₀ k)) (fun Q k => xc Q k) (fun Q _ k hk => hδ' Q Q.2 k hk) (fun Q _ => hsep Q Q.2)
    bp bm (fun Q _ => hplus Q) (fun Q _ => hminus Q) kp km (fun Q _ => hkp Q) (fun Q _ => hkm Q) (fun Q _ => hcard Q)
    (fun Q _ => hx Q)
  refine h.trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_coe, cA, CA]

/-- **The budget step of `prop:far`.** -/
lemma exp_budget {N t X κn : ℝ} (hN : 0 ≤ N) {a b c : ℝ} (h : a + b + c ≤ κn / 2) (hX : X ≤ κn / 2) :
    N * exp (t / 2 + a + b + c - κn) ≤ N * exp (t / 2 - X) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hN

/-! ### Consequences -/

/-- **The consequences in `cor:far`** along any filter: from `P(sup_{far} L_n ≥ -t) ≤ Ne^{t/2-cκ}` for all `t ≥ 0`, with
`κ → ∞` and `Ne^{-cκ/2} → 0`: with probability tending to one `L_n ≤ -(c/2)κ` on `𝒫_far`; `P(sup_{far}L_n ≥ -M) → 0` for every
`M`; and with probability tending to one every maximiser over `𝒫` lies outside `𝒫_far`. -/
theorem far_consequences {I : Type*} {l : Filter I} {q : ℕ} (n : I → ℕ)
    (Sig : ∀ i, (Fin q → ℝ) → Matrix (Fin (n i)) (Fin (n i)) ℝ) {p₀ : Fin q → ℝ} {P : Set (Fin q → ℝ)}
    (A : I → Set (Fin q → ℝ)) (hp₀ : p₀ ∈ P) (hpd : ∀ᶠ i in l, (Sig i p₀).PosDef) {N κ : I → ℝ} {c : ℝ} (hc : 0 < c)
    (hκ : Tendsto κ l atTop) (hNκ : Tendsto (fun i => N i * exp (-(c * κ i / 2))) l (𝓝 0))
    (H : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t →
      lawG (Sig i p₀) (supEv (Sig i) p₀ (A i) t) ≤ ENNReal.ofReal (N i * exp (t / 2 - c * κ i))) :
    Tendsto (fun i => lawG (Sig i p₀) {x | ∃ p ∈ A i, -(c / 2 * κ i) < Lrat (Sig i p₀) (Sig i p) x}) l (𝓝 0) ∧
    (∀ M : ℝ, Tendsto (fun i => lawG (Sig i p₀) (supEv (Sig i) p₀ (A i) M)) l (𝓝 0)) ∧
    Tendsto (fun i => lawG (Sig i p₀) {x | ∃ p ∈ A i, p ∈ P ∧
      ∀ p' ∈ P, Lrat (Sig i p₀) (Sig i p') x ≤ Lrat (Sig i p₀) (Sig i p) x}) l (𝓝 0) := by
  have hlim : Tendsto (fun i => ENNReal.ofReal (N i * exp (-(c * κ i / 2)))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hNκ
  have hmem : ∀ i (x : Fin (n i) → ℝ) (p : Fin q → ℝ) (t : ℝ), p ∈ A i → -t ≤ Lrat (Sig i p₀) (Sig i p) x →
      x ∈ supEv (Sig i) p₀ (A i) t := fun i x p t hp h =>
    le_trans (EReal.coe_le_coe_iff.2 h) (le_iSup₂ (f := fun p (_ : p ∈ A i) => ((Lrat (Sig i p₀) (Sig i p) x : ℝ) : EReal)) p hp)
  have hmono : ∀ i {t t' : ℝ}, t ≤ t' → supEv (Sig i) p₀ (A i) t ⊆ supEv (Sig i) p₀ (A i) t' := fun i t t' h x hx =>
    le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hx
  -- the bound at `t = cκ`, and at the smaller `t`
  have hmain : ∀ s : I → ℝ, (∀ᶠ i in l, s i ≤ c * κ i) →
      Tendsto (fun i => lawG (Sig i p₀) (supEv (Sig i) p₀ (A i) (s i))) l (𝓝 0) := by
    intro s hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [H, hs, hκ.eventually_ge_atTop 0] with i h1 h2 h3
    refine (measure_mono (hmono i h2)).trans ((h1 _ (by positivity)).trans (le_of_eq ?_))
    congr 3; ring
  have hM : ∀ M : ℝ, Tendsto (fun i => lawG (Sig i p₀) (supEv (Sig i) p₀ (A i) M)) l (𝓝 0) := fun M =>
    hmain (fun _ => M) ((hκ.const_mul_atTop hc).eventually_ge_atTop M)
  refine ⟨?_, hM, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmain (fun i => c / 2 * κ i) ?_)
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun i => measure_mono ?_)
    · filter_upwards [hκ.eventually_ge_atTop 0] with i hi
      nlinarith
    · rintro x ⟨p, hp, h⟩
      exact hmem i x p _ hp h.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hM 0)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hpd] with i hi
    refine measure_mono ?_
    rintro x ⟨p, hp, -, h⟩
    refine hmem i x p 0 hp ?_
    have h0 := h p₀ hp₀
    have : Lrat (Sig i p₀) (Sig i p₀) x = 0 := by
      unfold Lrat; rw [div_self (gaussDens_pos hi x).ne', Real.log_one]
    linarith

end MLEJets.Far56c
