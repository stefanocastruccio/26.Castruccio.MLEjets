import MLEJets.NlBetaAffTailDerK
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffDer4
import MLEJets.W.NlBetaAffTailK

/-!
# `thm:part2`(c) for `affModelK`: the derivative bound `hder` of the chaos matrix

Paper: `supp/part2.tex`, proof of `prop:nlkl` and `TailHSBody`(c). With `S = Q(I + Eₙ(u))Qᵀ`
(`Q = wh·V`, `VVᵀ = G = Σₙ(0)`) and a symmetric `A` (the direction derivative `∂ᵥΣₙ(u)`), the derivative of
`N = I − S⁻¹` along `v` is `S⁻¹·cj Q (V⁻¹AV⁻ᵀ)·S⁻¹`, and
`tr(S⁻¹cj Q(V⁻¹AV⁻ᵀ)S⁻¹)² ≤ c₁⁻⁴‖V⁻¹AV⁻ᵀ‖²_HS = c₁⁻⁴tr(G⁻¹AG⁻¹A)` (`trace_sandwich_sq_le_gen`, `trace_whiten₂`).

* `affCovK_dirSandwich_sq_le`: the matrix step at one point;
* `affCyl_subset_near4`: the cylinders around the lattice centres lie in `P2near(1, L, 4, 2·box)`;
* `affDerA` (`∂ᵥΣₙ(u)`), `affNp'` (`−invDer(S, ∑ₖcj Q(V⁻¹A_{eₖ}V⁻ᵀ)dzₖ)`), `dirMat_affNp'`, `affDerA_symm`;
* **`affNp'_hder`**: the `(c)` input `hder` for `affNp'`, no named input;
* **`affNp'_matC1On_of_Sig`**: `hC1` for `affNp'` from the derivative of `Σₙ` alone (assembly of `lkTailHS_l2`);
* **`affFamilyK_nlbeta_c_box_C1`**: `thm:part2`(c) on the boxes with `hder` discharged; named: `hC1` (for `affNp'`),
  `hfar`;
* **`affDerA_contOn_cyl`**: continuity of `affDerA · eₖ` on the cylinders, no named input;
* **`affFamilyK_nlbeta_c_box_Sig`**: the same with `hC1` reduced to `hSig` (`∂Σₙ = affDerA` on the cylinders) and
  `hSigc` (continuity of `affDerA`); named: `hSig`, `hSigc`, `hfar`;
* **`affFamilyK_nlbeta_c_box_SigD`**: `hSigc` discharged; named: `hSig`, `hfar`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open scoped Matrix
open GaussianLean.Skeleton.LK (cubeHull)

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The `(c)` matrix step for `affCovK`**: with (F1) at `u` and a symmetric `A`,
`tr(S⁻¹·cj Q(BABᵀ)·S⁻¹)² ≤ c₁⁻⁴tr(G⁻¹AG⁻¹A)`, `S = St(u, p)`, `Q = wh·V`, `B = V⁻¹`, `G = Σₙ(0)`. -/
theorem affCovK_dirSandwich_sq_le (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) {n : ℕ} {u : Fin (2 + 1) → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).ν n)
      ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).φ n)
      ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).r n u η0)).eigenvalues i)
    (p : EuclideanSpace ℝ (Fin 0))
    {A : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n))
      (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ} (hA : Aᵀ = A) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let S := (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).St n u p
    let V : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ := (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W n
    let Q := C.wh n C.η₀ * V
    let B := V⁻¹
    ((S⁻¹ * cj Q (B * A * Bᵀ) * S⁻¹) * (S⁻¹ * cj Q (B * A * Bᵀ) * S⁻¹)).trace ≤
      c₁⁻¹ ^ 4 * ((C.Sig n 0 C.η₀)⁻¹ * A * (C.Sig n 0 C.η₀)⁻¹ * A).trace := by
  intro C S V Q B
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hW : R.WhitensCov C.Sig (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W :=
    affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hη : R.η₀ = C.η₀ := rfl
  have e0 : (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀ = η0 := by simp; rfl
  have hS : S = cj Q (1 + (l2Mat (R.ν n) (R.φ n) (R.r n u η0) : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ)) := by
    have h := L2Rep.St_comp_eq hW hη (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) n u p
    rw [e0] at h
    exact h
  have hQ : IsOrth Q := (C.Ef_eq_cj_l2 hW hη n 0 C.η₀).1
  have hBA : (B * A * Bᵀ)ᵀ = B * A * Bᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
  have h1 := trace_sandwich_sq_le_gen hQ (l2Mat_isHermitian _ _) hBA hc₁ hsp hS
  rw [hs2_of_symm hBA] at h1
  have hwh : B * C.Sig n 0 C.η₀ * Bᵀ = 1 := by
    have h := (hW n).2.2 0 R.η₀
    have hz : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rw [hz, add_zero] at h
    exact h
  rw [trace_whiten₂ hwh]
  exact h1


set_option maxHeartbeats 800000 in
/-- **The cylinders lie in `P2near(1, L, 4, 2·box)`** eventually (the containment step of
`affCovK_trace_chaosMat_sq_le_cyl`). -/
theorem affCyl_subset_near4 (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b)
    (Hc : Set (EuclideanSpace ℝ (Fin 0))) :
    ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) Hc,
      WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨hΔ0, hΔL⟩ := affNatΔ_small a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hsmall : ∀ b, ∀ᶠ n in atTop, |Δ n b| ≤ B b := fun b =>
    ((hΔ0 b).abs.eventually (gt_mem_nhds (by simpa using hB b))).mono fun n hn => by simpa using hn.le
  filter_upwards [eventually_all.2 hsmall, hΔL, (tendsto_L_of_K hβ0 hL hK).eventually_gt_atTop 0]
    with n hsn hΔLn hLn j z hz
  have hΔ1 : |Δ n 1| ≤ 2 / L n := by rw [le_div_iff₀ hLn]; exact hΔLn
  have h24 : 2 / L n + 2 / L n = 4 / L n := by ring
  have hb : Metric.closedBall (0 : Fin (2 + 1) → ℝ) 1 ⊆ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    intro u hu
    have hu1 : ∀ a, |u a| ≤ 1 := fun a => by
      have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hu) a
      rwa [Real.norm_eq_abs] at this
    have hle : ∀ a, |Δ n a * u a| ≤ |Δ n a| := fun a => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hu1 a)
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * u a| ≤ 2 * B a
      linarith [hle a, hsn a, hB a]
    · show |Δ n 1 * u 1| < 4 / L n
      have : 0 < 2 / L n := by positivity
      linarith [hle 1]
  have hh : cubeHull {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n} ⊆
      {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4 (P2box Δ fun b => 2 * B b) n} := by
    rintro x ⟨k, hkx, y, hy, hky⟩
    have hxy := abs_sub_le_one_of_cube hkx hky
    have hle : ∀ a, |Δ n a * x a| ≤ |Δ n a * y a| + |Δ n a| := fun a => by
      have e : Δ n a * x a = Δ n a * y a + Δ n a * (x a - y a) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxy a)
    have hyb : ∀ a, |Δ n a * y a| ≤ B a := hy.1
    have hyn : |Δ n 1 * y 1| < 2 / L n := hy.2
    refine ⟨fun a => ?_, ?_⟩
    · show |Δ n a * x a| ≤ 2 * B a
      linarith [hle a, hsn a, hyb a]
    · show |Δ n 1 * x 1| < 4 / L n
      linarith [hle 1]
  have hz' := cyl_ctrOf_subset hb hh Hc j hz
  exact hz'.1


/-- **The direction derivative `∂ᵥΣₙ(u)` of the noisy covariance** (as a matrix of the model's size):
`Σ[e^{s}(Δ₀v₀ + Δ₁v₁ℓ)f₀] + Δₑvₑe^{Δₑuₑ/σ₀²}·I`, `s = Δ₀u₀ + Δ₁u₁ℓ`, `ℓ = 2Lₙ − log(a + |ω|²)`. -/
def affDerA (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (u v : Fin (2 + 1) → ℝ) :
    Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ :=
  (specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
      (fun ω => Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0 +
          (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * v 0 +
          (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * v 1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))) *
        (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ) +
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * v 2 *
      Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq)) • (1 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ)

/-- **The derivative field of the chaos matrix of `affCovK`** (`ℝ⁰`-parametrization): `−invDer(S, S')` with
`S' = ∑ₖ cj Q(V⁻¹A_{eₖ}V⁻ᵀ)·dzₖ` (the pattern of `lkTailHS_l2`, in covariance form). -/
def affNp' (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ)
    (z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) :
    Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) → Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) →L[ℝ] ℝ :=
  let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  let V : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ := (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W n;
  -AsymptoticStats.invDer ((C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).St n z.1 z.2)
    (fun i l => ∑ k : Fin (2 + 1), (cj (C.wh n C.η₀ * V)
      (V⁻¹ * affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) * (V⁻¹)ᵀ)) i l •
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))

/-- `dirMat (affNp' z) eₖ = S⁻¹·cj Q(V⁻¹A_{eₖ}V⁻ᵀ)·S⁻¹`. -/
lemma dirMat_affNp' (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ)
    (z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) (k : Fin (2 + 1)) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let V : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ := (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W n
    let S := (C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0).St n z.1 z.2
    dirMat (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z) (stdBasis (2 + 1) 0 (Sum.inl k)) =
      S⁻¹ * cj (C.wh n C.η₀ * V)
        (V⁻¹ * affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) * (V⁻¹)ᵀ) * S⁻¹ := by
  intro C V S
  have hneg : ∀ (X : Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) → Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) →L[ℝ] ℝ) (v : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)),
      dirMat (-X) v = -dirMat X v := fun X v => by
    ext a b; simp [AsymptoticStats.dirMat_apply]
  simp only [affNp']
  rw [hneg, AsymptoticStats.dirMat_invDer, neg_neg]
  congr 2
  ext a b
  simp [AsymptoticStats.dirMat_apply, Pi.single_apply]
  rfl

/-- `∂ᵥΣₙ(u)` is symmetric. -/
lemma affDerA_symm (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (u v : Fin (2 + 1) → ℝ) :
    (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u v)ᵀ =
      affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n u v := by
  simp only [affDerA]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  refine congrArg₂ (· + ·) ?_ rfl
  exact specCov_symm (μ := volume) _ _


set_option maxHeartbeats 1600000 in
/-- **`hder` for `affNp'`** (the `(c)` input of `affCovK_tailHSBody_of_der`, no named input): on the cylinders around
the lattice centres of `P2near(1, L, 2, box)`, `tr(dirMat(affNp' z)eᵢ)² ≤ C_d` eventually. The cylinders lie in
`P2near(1, L, 4, 2·box)` (`affCyl_subset_near4`), where (F1) holds (`affModelK_hypF1_near`) and
`tr(G⁻¹A_vG⁻¹A_v) ≤ C₃` for unit `v` (`affDerSig_near4`); then `affCovK_dirSandwich_sq_le`. -/
theorem affNp'_hder (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) :
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ,
      ∀ i, (dirMat (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z) (stdBasis (2 + 1) 0 i) *
        dirMat (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z) (stdBasis (2 + 1) 0 i)).trace ≤ Cd := by
  obtain ⟨c1, C1, hc1, hF⟩ := affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn
    (calU := P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b)
    (T0 := 2 * B 0) (T2 := 2 * B 2 / σ0sq) (Eventually.of_forall fun n u hu => ⟨hu 0, by
      rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
  obtain ⟨C₃, hC₃, hDer⟩ := affDerSig_near4 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    w Cn (B := fun b => 2 * B b)
  have hcyl := affCyl_subset_near4 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB univ
  refine ⟨c1⁻¹ ^ 4 * C₃, ?_⟩
  filter_upwards [hF, hDer, hcyl] with n hFn hDn hcn j z hz i
  rcases i with k | k
  swap
  · exact k.elim0
  have hu := hcn j z hz
  have hu4 : WithLp.toLp 2 z.1 ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L (2 * 2)
      (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n :=
    ⟨hu.1, lt_of_lt_of_le hu.2 (by norm_num)⟩
  have hlo := (hFn _ hu4 η0 rfl).1
  rw [dirMat_affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z k]
  have h1 := affCovK_dirSandwich_sq_le a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn (n := n) (u := z.1) hc1
    (fun i => hlo.trans (ciInf_le (Finite.bddBelow_range _) i)) z.2
    (affDerA_symm a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1))
  refine h1.trans ?_
  have h2 := hDn _ hu (Pi.single k 1)
  have hsum : ((Pi.single k (1 : ℝ) : Fin (2 + 1) → ℝ) 0 ^ 2 + (Pi.single k (1 : ℝ) : Fin (2 + 1) → ℝ) 1 ^ 2 +
      (Pi.single k (1 : ℝ) : Fin (2 + 1) → ℝ) 2 ^ 2) = 1 := by
    fin_cases k <;> simp
  rw [hsum, mul_one] at h2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

set_option maxHeartbeats 1600000 in
/-- **`hSigc`: continuity of `affDerA · eₖ` on the cylinders** (no named input): the cylinders lie in
`P2near(1, L, 4, 2·box)` (`affCyl_subset_near4`), where the field part is continuous by `affDerField_contOn`
(`T₀ = 2B₀`, `c = 4/Lₙ`); the noise part is continuous. -/
theorem affDerA_contOn_cyl (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) :
    ∀ᶠ n in atTop, ∀ j, ∀ k i l, ContinuousOn
      (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) =>
        affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) i l) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hdl : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt; simpa [linkNlBeta] using this
  have hgap : 0 < β0 - d / 2 := by linarith
  set Mx := max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2
  have hM : 0 ≤ Mx := le_max_of_le_right zero_le_two
  have hcyl := affCyl_subset_near4 a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB univ
  have hLT := tendsto_L_of_K hβ0 hL hK
  filter_upwards [hcyl, hK.eventually_ge_atTop 1, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 * Mx / (β0 - d / 2))] with n hcn hK1 hL0 hLδ j k i l
  set U : Set (Fin (2 + 1) → ℝ) := {u | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
    (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) fun b => 2 * B b) n}
  have hU : ∀ u ∈ U, |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ 2 * B 0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1| ≤ 4 / L n := fun u hu => ⟨hu.1 0, hu.2.le⟩
  have hcβ : Mx * (4 / L n) ≤ β0 - d / 2 := by
    rw [div_le_iff₀ hgap] at hLδ
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have hcL : Mx * (4 / L n) * L n ≤ 8 * Mx := by
    rw [mul_assoc, div_mul_cancel₀ _ hL0.ne']; linarith
  have hf := affDerField_contOn a ha hdm hmβ Wq τ0 η0 hd L K xd hL hD σ0sq hσ n hK1
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 0)
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * (Pi.single k 1 : Fin (2 + 1) → ℝ) 1) (2 * B 0) (4 / L n) U hU (by positivity)
    hcβ hcL i l
  have hmaps : MapsTo (fun z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) => z.1) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) U :=
    fun z hz => hcn j z hz
  have h1 := hf.comp continuousOn_fst hmaps
  simp only [affDerA, Matrix.add_apply, Matrix.smul_apply]
  refine ContinuousOn.add ?_ ?_
  · exact h1
  · refine Continuous.continuousOn ?_
    exact Continuous.smul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_apply 2).comp continuous_fst)).div_const _))) continuous_const

set_option maxHeartbeats 1600000 in
/-- **`hC1` from the derivative of `Σₙ` alone** (the assembly of `lkTailHS_l2`, covariance form): on any set `Kc`,
if `w ↦ Σₙ(w₁)` has entrywise derivative `∑ₖ (A_{eₖ}(w₁))_{ab}·dzₖ` within `Kc` (`A = affDerA`) and the
`A_{eₖ}(w₁)` entries are continuous on `Kc`, then the chaos matrix is `MatC1On Kc` with derivative field `affNp'`
(`S = cj Q(V⁻¹ΣV⁻ᵀ)`, `MatDerivWithin.matLin`, `MatDerivWithin.inv`, `continuousOn_invDer`). -/
theorem affNp'_matC1On_of_Sig (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (Kc : Set ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)))
    (hSig : ∀ z ∈ Kc, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      Kc z)
    (hSigc : ∀ k i l, ContinuousOn
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) i l) Kc) :
    MatC1On Kc
      (fun z => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n) (fun _ => 0) (fun _ => 0) := by
  classical
  set C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set C' := C.comp (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p + C.η₀) 0 with hC'
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hW : R.WhitensCov C.Sig (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W :=
    affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hη : R.η₀ = C.η₀ := rfl
  set V : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ := (affBNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).W n with hV
  set Q : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ := C.wh n C.η₀ * V with hQ
  set A : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) → Fin (2 + 1) → Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ := fun z k =>
    affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) with hA
  let Lin : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ →ₗ[ℝ] Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ :=
    { toFun := fun X => cj Q (V⁻¹ * X * (V⁻¹)ᵀ)
      map_add' := fun X Y => by simp only [cj, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp only [cj, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hSt : ∀ z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)), C'.St n z.1 z.2 = Lin (C.Sig n z.1 η0) := fun z => by
    have e0 : (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) z.2 + C.η₀ = η0 := by simp; rfl
    have h := L2Rep.St_comp_eq hW hη (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) n z.1 z.2
    rw [e0] at h
    refine h.trans ?_
    exact congrArg (cj Q) ((hW n).2.2 z.1 η0).symm
  set Sd : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) → Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) → Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) → ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) →L[ℝ] ℝ := fun z i l => ∑ k : Fin (2 + 1), A z k i l •
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0)))
    with hSd
  have hdirSd : ∀ z v, AsymptoticStats.dirMat (Sd z) v = ∑ k : Fin (2 + 1), v.1 k • A z k := fun z v => by
    ext i l
    simp [hSd, Matrix.sum_apply, mul_comm]
  have hEq : ∀ z, AsymptoticStats.matLin Lin (Sd z) = fun i l => ∑ k : Fin (2 + 1),
      (cj Q (V⁻¹ * A z k * (V⁻¹)ᵀ)) i l •
        (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))) :=
    fun z => by
      refine AsymptoticStats.ext_of_dirMat fun v => ?_
      rw [AsymptoticStats.dirMat_matLin, hdirSd, map_sum]
      ext i l
      simp [Matrix.sum_apply, mul_comm, Lin]
      rfl
  have hNp : ∀ z, affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z =
      -AsymptoticStats.invDer (C'.St n z.1 z.2) (AsymptoticStats.matLin Lin (Sd z)) := fun z => by
    rw [hEq]; rfl
  have hS : ∀ z ∈ Kc, AsymptoticStats.MatDerivWithin (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => C'.St n z.1 z.2)
      (AsymptoticStats.matLin Lin (Sd z)) Kc z := fun z hz => by
    have h := (hSig z hz).matLin Lin
    rw [show (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => C'.St n z.1 z.2) = fun z => Lin (C.Sig n z.1 η0) from funext hSt]
    exact h
  have hu : ∀ z ∈ Kc, IsUnit (C'.St n z.1 z.2).det := fun z _ => C'.isUnit_det_St n z.1 z.2
  have hSc : ∀ i l, ContinuousOn (fun z => AsymptoticStats.matLin Lin (Sd z) i l) Kc := fun i l =>
    AsymptoticStats.continuousOn_matLinW (L := fun _ => Lin) (fun _ _ _ _ => continuousOn_const)
      (fun c d => continuousOn_finsetSum _ fun k _ => (hSigc k c d).smul continuousOn_const) i l
  have hSinv_symm : ∀ z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)), ((C'.St n z.1 z.2)⁻¹)ᵀ = (C'.St n z.1 z.2)⁻¹ := fun z => by
    rw [Matrix.transpose_nonsing_inv, C'.St_symm]
  have hAsym : ∀ z k, (cj Q (V⁻¹ * A z k * (V⁻¹)ᵀ))ᵀ = cj Q (V⁻¹ * A z k * (V⁻¹)ᵀ) := fun z k => by
    have hk := affDerA_symm a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)
    simp only [cj, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [show (A z k)ᵀ = A z k from hk]
  refine
    { deriv_mat := fun i l z hz => ?_
      deriv_const := fun z _ => hasFDerivWithinAt_const _ _ _
      cont_mat := fun i l => ?_
      cont_const := continuousOn_const
      symm := fun z _ => ?_
      symm' := fun z _ i l => ?_ }
  · have h := ((hS z hz).inv (hu z hz)) i l
    have e : (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => C'.chaosMat n z.1 z.2 i l) =
        fun z => (1 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ) i l - (C'.St n z.1 z.2)⁻¹ i l :=
      funext fun z => by rw [chaosMat_eq_one_sub_inv]; rfl
    rw [e, hNp]
    exact (h.const_sub _).congr_fderiv (by simp)
  · have := AsymptoticStats.continuousOn_invDer hS hu hSc i l
    simpa [hNp] using this.neg
  · rw [chaosMat_eq_one_sub_inv, Matrix.transpose_sub, Matrix.transpose_one, hSinv_symm]
  · have hsym : ∀ c e, AsymptoticStats.matLin Lin (Sd z) c e = AsymptoticStats.matLin Lin (Sd z) e c :=
      fun c e => by
        rw [hEq]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hent : (cj Q (V⁻¹ * A z k * (V⁻¹)ᵀ)) c e = (cj Q (V⁻¹ * A z k * (V⁻¹)ᵀ)) e c := by
          conv_lhs => rw [← hAsym z k]
          rfl
        rw [hent]
    have hI := hSinv_symm z
    simp only [hNp, Pi.neg_apply, AsymptoticStats.invDer]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hsym e c]
    congr 2
    have h1 : (C'.St n z.1 z.2)⁻¹ i e = (C'.St n z.1 z.2)⁻¹ e i := by
      conv_lhs => rw [← hI]
      rfl
    have h2 : (C'.St n z.1 z.2)⁻¹ c l = (C'.St n z.1 z.2)⁻¹ l c := by
      conv_lhs => rw [← hI]
      rfl
    rw [h1, h2, mul_comm]

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, `hder` discharged**: `affFamilyK_nlbeta_c_box_der` with
`Np' := affNp'` and `hder := affNp'_hder`. Still named: `hC1` (`MatC1On` of the chaos matrix on the cylinders with the
derivative field `affNp'`, i.e. that `∂ᵥΣₙ(u) = affDerA u v` and continuity in `u`) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_C1 (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hC1 : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
      (fun z => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n) (fun _ => 0) (fun _ => 0))
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨Cd, hder⟩ := affNp'_hder a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB
  exact affFamilyK_nlbeta_c_box_der a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) hC1 hder hfar hb hdes

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, reduced to `∂Σₙ`**: `affFamilyK_nlbeta_c_box_C1` with `hC1` from
`affNp'_matC1On_of_Sig`. Still named: `hSig` (on the cylinders, `w ↦ Σₙ(w₁)` has entrywise derivative
`∑ₖ(affDerA w₁ eₖ)·dzₖ`), `hSigc` (continuity of `affDerA · eₖ` there) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_Sig (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hSig : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z)
    (hSigc : ∀ᶠ n in atTop, ∀ j, ∀ k i l, ContinuousOn
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) i l) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ))
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  refine affFamilyK_nlbeta_c_box_C1 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh ?_ hfar hb hdes
  filter_upwards [hSig, hSigc] with n hn hcn j
  exact affNp'_matC1On_of_Sig a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n _ (hn j) (hcn j)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, reduced to the derivative of `Σₙ`**: `affFamilyK_nlbeta_c_box_Sig`
with `hSigc := affDerA_contOn_cyl`. Still named: `hSig` (on the cylinders, `w ↦ Σₙ(w₁)` has entrywise derivative
`∑ₖ(affDerA w₁ eₖ)·dzₖ` within the cylinder) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_SigD (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hSig : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_Sig a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh hSig
    (affDerA_contOn_cyl a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB) hfar hb hdes
end MLEJets.NlBetaW
