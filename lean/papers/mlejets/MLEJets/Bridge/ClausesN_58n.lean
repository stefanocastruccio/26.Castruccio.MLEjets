import MLEJets.Bridge.ClausesA_58n
import MLEJets.Bridge.ClausesB_58n
set_option autoImplicit false
noncomputable section
namespace RvN

section Far
open MeasureTheory Filter Topology Set Matrix GaussianLean Real RvKB Finset
open scoped ENNReal
open scoped Matrix.Norms.L2Operator

variable {n m : ℕ}

/-- `D^{-1/2} A D^{-1/2}`, `D = diag δ`. -/
def nrm (δ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => (√(δ i))⁻¹) * A * diagonal (fun i => (√(δ i))⁻¹)

lemma nrm_loewner {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A) {δ : Fin m → ℝ} (hδ : ∀ i, 0 < δ i) {ε c : ℝ}
    (h : ‖nrm δ A - c • 1‖ ≤ ε) :
    ((c + ε) • diagonal δ - A).PosSemidef ∧ (A - (c - ε) • diagonal δ).PosSemidef := by
  unfold nrm at h
  set T := diagonal (fun i => (√(δ i))⁻¹) with hT
  set R := diagonal (fun i => √(δ i)) with hR
  have hTt : Tᵀ = T := diagonal_transpose _
  have hRt : Rᵀ = R := diagonal_transpose _
  have hs := fun i => (Real.sqrt_pos.2 (hδ i)).ne'
  have hRT : R * T = 1 := by rw [hR, hT, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs i)
  have hTR : T * R = 1 := by rw [hR, hT, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hs i)
  have hRR : R * R = diagonal δ := by
    rw [hR, diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hδ i).le
  have hY : (T * A * T - c • 1)ᵀ = T * A * T - c • 1 := by
    rw [transpose_sub, transpose_mul, transpose_mul, hTt, hA, transpose_smul, transpose_one, Matrix.mul_assoc]
  obtain ⟨h1, h2⟩ := AsymptoticStats.Contrast.posSemidef_of_opNorm_le hY h
  have e : R * (T * A * T) * R = A := by
    calc _ = (R * T) * A * (T * R) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hRT, hTR, Matrix.one_mul, Matrix.mul_one]
  have key : ∀ M : Matrix (Fin m) (Fin m) ℝ, M.PosSemidef → (R * M * R).PosSemidef := fun M hM => by
    have := hM.mul_mul_conjTranspose_same R
    rwa [conjTranspose_eq_transpose_of_trivial, hRt] at this
  have e2 : ∀ a : ℝ, R * (a • (1 : Matrix (Fin m) (Fin m) ℝ)) * R = a • diagonal δ := fun a => by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hRR]
  have g1 : (c + ε) • diagonal δ - A = R * ((c + ε) • 1 - T * A * T) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, e, e2]
  have g2 : A - (c - ε) • diagonal δ = R * (T * A * T - (c - ε) • 1) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, e, e2]
  rw [g1, g2]
  constructor
  · apply key
    convert (h1 : (ε • (1 : Matrix (Fin m) (Fin m) ℝ) - (T * A * T - c • 1)).PosSemidef) using 1
    rw [add_smul]; abel
  · apply key
    convert (h2 : (ε • (1 : Matrix (Fin m) (Fin m) ℝ) + (T * A * T - c • 1)).PosSemidef) using 1
    rw [sub_smul]; abel

/-- (FR2) for the whole statistic `𝐗 = WY`, in the norms of the paper: `A[f₀] = W S₀ˢ Wᵀ`, `A[g] = W S_g Wᵀ`, `A^ε = W N Wᵀ`
(`N = I` for the data themselves). -/
structure FR2 (W : Matrix (Fin m) (Fin n) ℝ) (S0s Sg N : Matrix (Fin n) (Fin n) ℝ) (σ0 sp : ℝ) (d₀ dg : Fin m → ℝ) (ε ε' : ℝ) : Prop where
  sym0 : S0sᵀ = S0s
  symg : Sgᵀ = Sg
  psdN : N.PosSemidef
  σ0_nonneg : 0 ≤ σ0
  sp_nonneg : 0 ≤ sp
  d₀_pos : ∀ i, 0 < d₀ i
  dg_pos : ∀ i, 0 < dg i
  sig0 : ‖nrm d₀ (W * S0s * Wᵀ) - 1‖ ≤ ε
  sigg : ‖nrm dg (W * Sg * Wᵀ) - 1‖ ≤ ε
  noise0 : σ0 * ‖nrm d₀ (W * N * Wᵀ)‖ ≤ ε'
  noisep : sp * ‖nrm d₀ (W * N * Wᵀ)‖ ≤ ε'

lemma sym_conj (W : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (h : Sᵀ = S) : (W * S * Wᵀ)ᵀ = W * S * Wᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

lemma sub_conj {k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (e : Fin k → Fin m) :
    W.submatrix e id * S * (W.submatrix e id)ᵀ = (W * S * Wᵀ).submatrix e e := by
  ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]

lemma sub_diag {k : ℕ} (d : Fin m → ℝ) (e : Fin k → Fin m) (he : Function.Injective e) (c : ℝ) :
    (c • diagonal d).submatrix e e = c • diagonal (fun i => d (e i)) := by
  rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_diagonal _ _ he]; rfl

/-- The principal block of the statistic indexed by `e`. -/
def mkBlock {W : Matrix (Fin m) (Fin n) ℝ} {S0s Sg N : Matrix (Fin n) (Fin n) ℝ} {σ0 sp ε ε' : ℝ} {d₀ dg : Fin m → ℝ}
    (H : FR2 W S0s Sg N σ0 sp d₀ dg ε ε') (hε : ε + ε' ≤ 1 / 20) {k : ℕ} (e : Fin k → Fin m) (he : Function.Injective e) :
    FarBlock (S0s + σ0 • N) Sg (sp • N) ε ε' := by
  have hA0 : W * (S0s + σ0 • N) * Wᵀ = W * S0s * Wᵀ + σ0 • (W * N * Wᵀ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hn1 : W * (sp • N) * Wᵀ = sp • (W * N * Wᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have nsm : ∀ (c : ℝ) A, nrm d₀ (c • A) = c • nrm d₀ A := fun c A => by
    unfold nrm; rw [Matrix.mul_smul, Matrix.smul_mul]
  have sN : Nᵀ = N := by rw [← conjTranspose_eq_transpose_of_trivial]; exact H.psdN.isHermitian
  have sWW := sym_conj W sN
  have l0 : ‖nrm d₀ (W * (S0s + σ0 • N) * Wᵀ) - (1 : ℝ) • 1‖ ≤ ε + ε' := by
    have e1 : nrm d₀ (W * (S0s + σ0 • N) * Wᵀ) - (1 : ℝ) • 1 = (nrm d₀ (W * S0s * Wᵀ) - 1) + σ0 • nrm d₀ (W * N * Wᵀ) := by
      rw [hA0, ← nsm, one_smul]; unfold nrm; rw [Matrix.mul_add, Matrix.add_mul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add H.sig0 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg H.σ0_nonneg]; exact H.noise0
  have s0 : (S0s + σ0 • N)ᵀ = S0s + σ0 • N := by
    rw [transpose_add, H.sym0, transpose_smul, sN]
  have L0 := nrm_loewner (sym_conj W s0) H.d₀_pos l0
  have Lg := nrm_loewner (sym_conj W H.symg) H.dg_pos (c := 1) (ε := ε) (by rw [one_smul]; exact H.sigg)
  have Ln := nrm_loewner (A := sp • (W * N * Wᵀ)) (by rw [transpose_smul, sWW]) H.d₀_pos (c := 0) (ε := ε') (by
    rw [zero_smul, sub_zero, nsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg H.sp_nonneg]; exact H.noisep)
  refine
    { m := k
      W := W.submatrix e id
      hW := ?_
      d₀ := fun i => d₀ (e i)
      dg := fun i => dg (e i)
      hd₀ := fun i => H.d₀_pos _
      hdg := fun i => H.dg_pos _
      hA₀u := ?_, hA₀l := ?_, hsu := ?_, hsl := ?_, hn0 := ?_, hn := ?_ }
  · have hpd : (W.submatrix e id * (S0s + σ0 • N) * (W.submatrix e id)ᵀ).PosDef := by
      rw [sub_conj]
      have h1 := (L0.2.submatrix e)
      have h2 : ((1 - (ε + ε')) • diagonal (fun i => d₀ (e i))).PosDef :=
        (PosDef.diagonal fun i => H.d₀_pos _).smul (by linarith)
      rw [← sub_diag _ e he] at h2
      have h3 := h2.posSemidef_add h1
      rwa [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at h3
    intro a b hab
    have hz : (a - b) ᵥ* (W.submatrix e id) = 0 := by
      have : a ᵥ* (W.submatrix e id) = b ᵥ* (W.submatrix e id) := hab
      rw [sub_vecMul, this, sub_self]
    by_contra hne
    have := hpd.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at this
    simp [hz] at this
  · rw [sub_conj, ← sub_diag _ e he]; exact L0.1.submatrix e
  · rw [sub_conj, ← sub_diag _ e he]; exact L0.2.submatrix e
  · rw [sub_conj, ← sub_diag _ e he]; exact Lg.1.submatrix e
  · rw [sub_conj, ← sub_diag _ e he]; exact Lg.2.submatrix e
  · rw [sub_conj, hn1]
    refine PosSemidef.submatrix ?_ e
    have := H.psdN.mul_mul_conjTranspose_same W
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.smul H.sp_nonneg
  · rw [sub_conj, ← sub_diag _ e he, hn1]
    have := Ln.1.submatrix e
    rwa [zero_add] at this

lemma FR2.posDef0 {W : Matrix (Fin m) (Fin n) ℝ} {S0s Sg N : Matrix (Fin n) (Fin n) ℝ} {σ0 sp ε ε' : ℝ} {d₀ dg : Fin m → ℝ}
    (H : FR2 W S0s Sg N σ0 sp d₀ dg ε ε') : 0 ≤ ε ∧ 0 ≤ ε' :=
  ⟨(norm_nonneg _).trans H.sig0, (mul_nonneg H.σ0_nonneg (norm_nonneg _)).trans H.noise0⟩

lemma mkBlock_conj {W : Matrix (Fin m) (Fin n) ℝ} {S0s Sg N : Matrix (Fin n) (Fin n) ℝ} {σ0 sp ε ε' : ℝ} {d₀ dg : Fin m → ℝ}
    (H : FR2 W S0s Sg N σ0 sp d₀ dg ε ε') (hε : ε + ε' ≤ 1 / 20) {k : ℕ} (e : Fin k → Fin m) (he : Function.Injective e)
    (S : Matrix (Fin n) (Fin n) ℝ) : (mkBlock H hε e he).W * S * (mkBlock H hε e he).Wᵀ = (W * S * Wᵀ).submatrix e e := sub_conj W S e

lemma mkBlock_pd {W : Matrix (Fin m) (Fin n) ℝ} {S0s Sg N : Matrix (Fin n) (Fin n) ℝ} {σ0 sp ε ε' : ℝ} {d₀ dg : Fin m → ℝ}
    (H : FR2 W S0s Sg N σ0 sp d₀ dg ε ε') (hε : ε + ε' ≤ 1 / 20) :
    (W * (S0s + σ0 • N) * Wᵀ).PosDef ∧ (W * (Sg + sp • N) * Wᵀ).PosDef := by
  obtain ⟨h0, h0'⟩ := H.posDef0
  let b := mkBlock H hε id Function.injective_id
  constructor
  · have h1 := (PosDef.diagonal b.hd₀).smul (by linarith : (0 : ℝ) < 1 - (ε + ε'))
    have h3 := h1.add_posSemidef b.hA₀l
    rwa [add_sub_cancel] at h3
  · have h1 := (PosDef.diagonal b.hdg).smul (by linarith : (0 : ℝ) < 1 - ε)
    have h3 := (h1.add_posSemidef b.hsl).add_posSemidef b.hn0
    rw [add_sub_cancel, ← Matrix.add_mul, ← Matrix.mul_add] at h3
    exact h3

/-- Enumeration of `{i | p i}`. -/
def enumP (p : Fin m → Prop) [DecidablePred p] : Fin (univ.filter p).card → Fin m := (univ.filter p).orderEmbOfFin rfl

lemma enumP_inj (p : Fin m → Prop) [DecidablePred p] : Function.Injective (enumP p) := ((univ.filter p).orderEmbOfFin rfl).injective
lemma enumP_prop (p : Fin m → Prop) [DecidablePred p] (i) : p (enumP p i) :=
  (Finset.mem_filter.1 ((univ.filter p).orderEmbOfFin_mem rfl i)).2

lemma card_enumP (p : Fin m → Prop) [DecidablePred p] {κ : Type*} [DecidableEq κ] (g : Fin m → κ) (k : κ) :
    (univ.filter fun i => g (enumP p i) = k).card = (univ.filter fun i => p i ∧ g i = k).card := by
  rw [← Finset.card_map ((univ.filter p).orderEmbOfFin rfl).toEmbedding]
  congr 1; ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨enumP_prop p a, ha⟩
  · rintro ⟨h1, h2⟩
    have : i ∈ Set.range ((univ.filter p).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; simpa using h1
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, h2, rfl⟩

/-- Labels `i ↦ k`, each `k ∈ 𝒦` carried by `U_k` and `V_k`. -/
lemma card_lab {κ : Type*} [DecidableEq κ] {K : Finset κ} (lab : Fin m ≃ K × Fin 2) (p : Fin m → Prop) [DecidablePred p] {k : κ} (hk : k ∈ K) :
    (univ.filter fun i => ((lab (enumP p i)).1 : κ) = k).card + (univ.filter fun i => ((lab (enumP (fun i => ¬ p i) i)).1 : κ) = k).card = 2 := by
  rw [card_enumP p (fun i => ((lab i).1 : κ)) k, card_enumP (fun i => ¬ p i) (fun i => ((lab i).1 : κ)) k]
  have h1 : (univ.filter fun i => ((lab i).1 : κ) = k).card = 2 := by
    rw [← Finset.card_map lab.toEmbedding]
    have : (univ.filter fun i => ((lab i).1 : κ) = k).map lab.toEmbedding = ({⟨k, hk⟩} : Finset K) ×ˢ (univ : Finset (Fin 2)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton, and_true]
      constructor
      · rintro ⟨i, hi, e⟩
        have : lab i = (a, b) := e
        rw [this] at hi; exact Subtype.ext hi
      · rintro rfl; exact ⟨lab.symm (⟨k, hk⟩, b), by simp, by simp⟩
    rw [this]; simp
  refine Eq.trans ?_ h1
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter fun i => ((lab i).1 : κ) = k) p, Finset.filter_filter, Finset.filter_filter]
  simp only [and_comm]

/-- `x_k ≥ -1`, for the coordinate `i`. -/
def plus (d₀ dg : Fin m → ℝ) (i : Fin m) : Prop := d₀ i ≤ exp 1 * dg i
instance (d₀ dg : Fin m → ℝ) : DecidablePred (plus d₀ dg) := fun _ => Classical.dec _

lemma not_plus {d₀ dg : Fin m → ℝ} {i : Fin m} (h : ¬ plus d₀ dg i) : dg i ≤ exp (-1) * d₀ i := by
  unfold plus at h; push Not at h
  have : exp (-1) * (exp 1 * dg i) = dg i := by rw [← mul_assoc, ← exp_add]; simp
  rw [← this]; exact mul_le_mul_of_nonneg_left h.le (exp_pos _).le

lemma plus_iff {d₀ dg : Fin m → ℝ} {i : Fin m} (h0 : 0 < d₀ i) (hg : 0 < dg i) : plus d₀ dg i ↔ -1 ≤ Real.log (dg i / d₀ i) := by
  unfold plus
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h0]
  have : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
  constructor
  · intro h
    calc exp (-1) * d₀ i ≤ exp (-1) * (exp 1 * dg i) := mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = dg i := by rw [← mul_assoc, mul_comm (exp (-1)), this, one_mul]
  · intro h
    calc d₀ i = exp 1 * (exp (-1) * d₀ i) := by rw [← mul_assoc, this, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le

set_option maxHeartbeats 4000000 in
/-- **`lem:nlaffinity`** as printed: `𝐗 ∈ ℝ^m`, `m = 2#𝒦`, with covariance `A₀ = A[f₀] + σ₀²A^ε` under the truth and `A_g = A[g] + s²A^ε` under the
candidate; (FR2) in operator norm; `x_k = log{φ_g(k)/φ_{f₀}(k)}`; `Φ_±` from the eigenvalues of `(A₀^±)^{-1}A_g^±`, the principal blocks on
`x_k ≥ -1` and `x_k < -1` (`plus_iff`). `𝒜`, the affinity of the two laws of `𝐗`, satisfies `-log 𝒜 ≥ ½(Φ₊+Φ₋) ≥ c_A∑min{x_k²,1} - C_Amε̄²`. -/
theorem nlaffinity_X {κ : Type*} [DecidableEq κ] {K : Finset κ} (lab : Fin m ≃ K × Fin 2) {A0s Ag Ae : Matrix (Fin m) (Fin m) ℝ} (h0s : A0sᵀ = A0s)
    (hgs : Agᵀ = Ag) (hAe : Ae.PosSemidef) {σ0 s2 κ₀ ε ε' : ℝ} (hσ : 0 ≤ σ0) (hs2 : 0 ≤ s2) (hκ : 0 < κ₀) {φ₀ φg : κ → ℝ} (hφ0 : ∀ k, 0 < φ₀ k)
    (hφg : ∀ k, 0 < φg k) (hε : ε + ε' ≤ 1 / 20)
    (n0 : ‖nrm (fun i => κ₀ * φ₀ (lab i).1) A0s - 1‖ ≤ ε) (ng : ‖nrm (fun i => κ₀ * φg (lab i).1) Ag - 1‖ ≤ ε)
    (ne0 : σ0 * ‖nrm (fun i => κ₀ * φ₀ (lab i).1) Ae‖ ≤ ε') (nes : s2 * ‖nrm (fun i => κ₀ * φ₀ (lab i).1) Ae‖ ≤ ε') :
    let x : κ → ℝ := fun k => Real.log (φg k / φ₀ k)
    let ep := enumP (plus (fun i => κ₀ * φ₀ (lab i).1) (fun i => κ₀ * φg (lab i).1))
    let em := enumP (fun i => ¬ plus (fun i => κ₀ * φ₀ (lab i).1) (fun i => κ₀ * φg (lab i).1) i)
    let A₀ := A0s + σ0 • Ae
    let AG := Ag + s2 • Ae
    A₀.PosDef ∧ AG.PosDef ∧
    ∀ mup mum, RvKA.IsEig (A₀.submatrix ep ep) (AG.submatrix ep ep) mup → RvKA.IsEig (A₀.submatrix em em) (AG.submatrix em em) mum →
      let Φp := (1 / 2) * ∑ i, min (zeta (Real.log (mup i))) 1
      let Φm := (1 / 2) * ∑ i, min (zeta (Real.log (mum i))) 1
      ∫⁻ y, (ENNReal.ofReal (gaussDens A₀ y) * ENNReal.ofReal (gaussDens AG y)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (exp (-((1 / 2) * (Φp + Φm)))) ∧
      (1 / 2) * min (1 / 18) (zeta (1 / 2)) * ∑ k ∈ K, min (x k ^ 2) 1 - (81 / 32) * (2 * K.card) * (ε + ε') ^ 2 ≤ (1 / 2) * (Φp + Φm) := by
  intro x ep em A₀ AG
  have H : FR2 (1 : Matrix (Fin m) (Fin m) ℝ) A0s Ag Ae σ0 s2 (fun i => κ₀ * φ₀ (lab i).1) (fun i => κ₀ * φg (lab i).1) ε ε' :=
    { sym0 := h0s, symg := hgs, psdN := hAe, σ0_nonneg := hσ, sp_nonneg := hs2
      d₀_pos := fun i => mul_pos hκ (hφ0 _), dg_pos := fun i => mul_pos hκ (hφg _)
      sig0 := by rwa [Matrix.one_mul, transpose_one, Matrix.mul_one]
      sigg := by rwa [Matrix.one_mul, transpose_one, Matrix.mul_one]
      noise0 := by rwa [Matrix.one_mul, transpose_one, Matrix.mul_one]
      noisep := by rwa [Matrix.one_mul, transpose_one, Matrix.mul_one] }
  obtain ⟨hε0, hε0'⟩ := H.posDef0
  have full := mkBlock_pd H hε
  have pd0 : A₀.PosDef := by have := full.1; rwa [Matrix.one_mul, transpose_one, Matrix.mul_one] at this
  have pdg : AG.PosDef := by have := full.2; rwa [Matrix.one_mul, transpose_one, Matrix.mul_one] at this
  refine ⟨pd0, pdg, fun mup mum hp hm => ?_⟩
  set bp := mkBlock H hε ep (enumP_inj _) with hbp
  set bm := mkBlock H hε em (enumP_inj _) with hbm
  obtain ⟨Bp, uBp, p0, lp, lpp, pg⟩ := bp.exists_diag pd0 pdg
  obtain ⟨Bm, uBm, m0, lm, lmp, mg⟩ := bm.exists_diag pd0 pdg
  have ep0 : bp.W * A₀ * bp.Wᵀ = A₀.submatrix ep ep := by
    refine (mkBlock_conj H hε ep (enumP_inj _) A₀).trans ?_
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  have em0 : bm.W * A₀ * bm.Wᵀ = A₀.submatrix em em := by
    refine (mkBlock_conj H hε em (enumP_inj _) A₀).trans ?_
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  have epg : bp.W * Ag * bp.Wᵀ + bp.W * (s2 • Ae) * bp.Wᵀ = AG.submatrix ep ep := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    refine (mkBlock_conj H hε ep (enumP_inj _) AG).trans ?_
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  have emg : bm.W * Ag * bm.Wᵀ + bm.W * (s2 • Ae) * bm.Wᵀ = AG.submatrix em em := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    refine (mkBlock_conj H hε em (enumP_inj _) AG).trans ?_
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
  have ip : RvKA.IsEig (A₀.submatrix ep ep) (AG.submatrix ep ep) lp := RvKA.isEig_of_diag uBp (by rw [← ep0]; exact p0) (by rw [← epg]; exact pg)
  have im : RvKA.IsEig (A₀.submatrix em em) (AG.submatrix em em) lm := RvKA.isEig_of_diag uBm (by rw [← em0]; exact m0) (by rw [← emg]; exact mg)
  have F := nlaffinity_full pd0 pdg hε0 hε0' hε bp bm (fun i => enumP_prop _ i) (fun j => not_plus (enumP_prop _ j)) K x
    (fun i => ((lab (ep i)).1 : κ)) (fun i => ((lab (em i)).1 : κ)) (fun i => (lab (ep i)).1.2) (fun i => (lab (em i)).1.2)
    (fun k hk => card_lab lab _ hk) (fun i => by
      show Real.log (κ₀ * φg (lab (ep i)).1 / (κ₀ * φ₀ (lab (ep i)).1)) = _
      rw [mul_div_mul_left _ _ hκ.ne'])
    Bp Bm uBp uBm lp lm lpp lmp p0 m0 pg mg
  have q1 := RvKA.sum_eq_of_map (RvKA.eig_multiset hp ip) fun t => min (zeta (Real.log t)) 1
  have q2 := RvKA.sum_eq_of_map (RvKA.eig_multiset hm im) fun t => min (zeta (Real.log t)) 1
  intro Φp Φm
  simp only [Φp, Φm, q1, q2]
  exact F
/-- **(FR1)-(FR3) as printed**, at one `n`. The cubes are the elements of `ι` (`𝒩_n = #ι`), with centres `pQ Q`; `Σ_{p₀} = Σ[f₀] + σ₀²I`,
`Σ⁺_Q = Σ[f⁺_Q] + s²₊I`; `𝐗 = WY` with `m = 2#𝒦` coordinates; `D_g = diag κφ_g(k)`, `x_k(p) = log{φ_p(k)/φ_{f₀}(k)}`; norms are operator norms. -/
structure FarFR (Θ ι κ : Type) [DecidableEq κ] [Fintype ι] (n : ℕ) where
  P : Set Θ
  p₀ : Θ
  hp₀ : p₀ ∈ P
  Θfar : Set Θ
  hfar : Θfar ⊆ P
  Sig : Θ → Matrix (Fin n) (Fin n) ℝ
  hSig : ∀ θ, (Sig θ).PosDef
  cube : ι → Set Θ
  hcover : ∀ θ ∈ Θfar, ∃ Q, θ ∈ cube Q
  pQ : ι → Θ
  hpQ : ∀ Q, pQ Q ∈ cube Q
  Sm : ι → Matrix (Fin n) (Fin n) ℝ
  S0s : Matrix (Fin n) (Fin n) ℝ
  Ssig : ι → Matrix (Fin n) (Fin n) ℝ
  (σ0 : ℝ) (sp : ι → ℝ)
  hS0 : Sig p₀ = S0s + σ0 • 1
  (δ δ' ε ε' c₀ L : ℝ)
  hε : ε + ε' ≤ 1 / 20
  fr1_pos : ∀ Q, (Sm Q).PosDef
  fr1_lo : ∀ Q, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef
  fr1_hi : ∀ Q, ∀ θ ∈ cube Q, (Ssig Q + sp Q • 1 - Sig θ).PosSemidef
  fr1_δ : ∀ Q, (exp δ • Sm Q - (Ssig Q + sp Q • 1)).PosSemidef
  K : Finset κ
  m : ℕ
  lab : Fin m ≃ K × Fin 2
  W : Matrix (Fin m) (Fin n) ℝ
  κ₀ : ℝ
  (φ₀ : κ → ℝ) (φp φc : ι → κ → ℝ)
  fr1_δ' : ∀ Q, ∀ k ∈ K, |Real.log (φp Q k / φ₀ k) - Real.log (φc Q k / φ₀ k)| ≤ δ'
  fr2 : ∀ Q, FR2 W S0s (Ssig Q) 1 σ0 (sp Q) (fun i => κ₀ * φ₀ (lab i).1) (fun i => κ₀ * φp Q (lab i).1) ε ε'
  fr3 : ∀ Q, c₀ * m / L ^ 2 ≤ ∑ k ∈ K, min (Real.log (φc Q k / φ₀ k) ^ 2) 1

namespace FarFR
variable {Θ ι κ : Type} [DecidableEq κ] [Fintype ι] [Nonempty ι] (F : FarFR Θ ι κ n)

omit [Nonempty ι] in
lemma m_eq : F.m = 2 * F.K.card := by
  have := Fintype.card_congr F.lab
  simp at this; omega

/-- A block with `S₀` rewritten. -/
def recast {S S' : Matrix (Fin n) (Fin n) ℝ} (h : S' = S) {A B : Matrix (Fin n) (Fin n) ℝ} {ε ε' : ℝ} (b : FarBlock S A B ε ε') : FarBlock S' A B ε ε' :=
  { m := b.m, W := b.W, hW := b.hW, d₀ := b.d₀, dg := b.dg, hd₀ := b.hd₀, hdg := b.hdg, hA₀u := by rw [h]; exact b.hA₀u, hA₀l := by rw [h]; exact b.hA₀l
    hsu := b.hsu, hsl := b.hsl, hn0 := b.hn0, hn := b.hn }

/-- `κφ₀(k)`, `κφ_{f⁺_Q}(k)`. -/
def D0 (i : Fin F.m) : ℝ := F.κ₀ * F.φ₀ (F.lab i).1
def Dg (Q : ι) (i : Fin F.m) : ℝ := F.κ₀ * F.φp Q (F.lab i).1

/-- The hypotheses in block form follow from the printed ones. -/
def toFarH : FarH Θ ι κ n where
  P := F.P
  p₀ := F.p₀
  hp₀ := F.hp₀
  Θfar := F.Θfar
  hfar := F.hfar
  s := Finset.univ
  hs := Finset.univ_nonempty
  cube := F.cube
  hcover := fun θ h => (F.hcover θ h).imp fun Q hQ => ⟨Finset.mem_univ _, hQ⟩
  Sig := F.Sig
  Sm := F.Sm
  Ssig := F.Ssig
  Sn := fun Q => F.sp Q • 1
  hSig := F.hSig
  hSm := F.fr1_pos
  hSp := fun Q => by
    have := (F.hSig (F.pQ Q)).add_posSemidef (F.fr1_hi Q _ (F.hpQ Q))
    rwa [add_sub_cancel] at this
  δ := F.δ
  δ' := F.δ'
  ε := F.ε
  ε' := F.ε'
  c₀ := F.c₀
  L := F.L
  h0 := (F.fr2 (Classical.arbitrary ι)).posDef0.1
  h0' := (F.fr2 (Classical.arbitrary ι)).posDef0.2
  hε := F.hε
  hbr1 := fun Q _ => F.fr1_lo Q
  hbr2 := fun Q _ => F.fr1_hi Q
  hbrδ := fun Q _ => F.fr1_δ Q
  K := F.K
  xp := fun Q k => Real.log (F.φp Q k / F.φ₀ k)
  xc := fun Q k => Real.log (F.φc Q k / F.φ₀ k)
  hδ' := fun Q _ => F.fr1_δ' Q
  hsep := fun Q _ => by have := F.fr3 Q; rw [F.m_eq] at this; push_cast at this; exact this
  bp := fun Q => recast F.hS0 (mkBlock (F.fr2 Q) F.hε (enumP (plus F.D0 (F.Dg Q))) (enumP_inj _))
  bm := fun Q => recast F.hS0 (mkBlock (F.fr2 Q) F.hε (enumP fun i => ¬ plus F.D0 (F.Dg Q) i) (enumP_inj _))
  hplus := fun Q _ i => enumP_prop (plus F.D0 (F.Dg Q)) i
  hminus := fun Q _ j => not_plus (enumP_prop (fun i => ¬ plus F.D0 (F.Dg Q) i) j)
  kp := fun Q i => ((F.lab (enumP (plus F.D0 (F.Dg Q)) i)).1 : κ)
  km := fun Q i => ((F.lab (enumP (fun i => ¬ plus F.D0 (F.Dg Q) i) i)).1 : κ)
  hkp := fun Q _ i => (F.lab _).1.2
  hkm := fun Q _ i => (F.lab _).1.2
  hcard := fun Q _ k hk => card_lab F.lab (plus F.D0 (F.Dg Q)) hk
  hx := fun Q _ i => by
    have h1 := (F.fr2 Q).d₀_pos (enumP (plus F.D0 (F.Dg Q)) i)
    have hκ : F.κ₀ ≠ 0 := fun h => by simp [h] at h1
    show Real.log (F.κ₀ * F.φp Q _ / (F.κ₀ * F.φ₀ _)) = _
    rw [mul_div_mul_left _ _ hκ]

/-- `κ_n = c_Ac₀mL⁻²`, `c_A = ½min{1/18, ζ(½)}`. -/
def kap : ℝ := (1 / 2) * min (1 / 18) (zeta (1 / 2)) * F.c₀ * F.m / F.L ^ 2
/-- `¼nδ_n + c_Amδ'_n + C_Amε̄²`, `C_A = 81/32`. -/
def bud : ℝ := n * F.δ / 4 + (1 / 2) * min (1 / 18) (zeta (1 / 2)) * F.m * F.δ' + (81 / 32) * F.m * (F.ε + F.ε') ^ 2
/-- `P_{p₀}`; `L_n(p) = log(dP_p/dP_{p₀})(Y)`. -/
def P0 : Measure (Fin n → ℝ) := volume.withDensity fun x => ENNReal.ofReal (gaussDens (F.Sig F.p₀) x)
def L_n (p : Θ) (y : Fin n → ℝ) : ℝ := Real.log (gaussDens (F.Sig p) y / gaussDens (F.Sig F.p₀) y)

/-- `{sup_far L_n ≥ -t}`, the supremum in `[-∞,∞]`. -/
def ev (t : ℝ) : Set (Fin n → ℝ) := {y | ((-t : ℝ) : EReal) ≤ ⨆ θ ∈ F.Θfar, (F.L_n θ y : EReal)}

lemma kap_eq : F.toFarH.kap = F.kap := by
  show FarH.cA * F.c₀ * (2 * F.K.card) / F.L ^ 2 = _
  unfold kap FarH.cA; rw [F.m_eq]; push_cast; ring
lemma bud_eq : F.toFarH.bud = F.bud := by
  show n * F.δ / 4 + FarH.cA * (2 * F.K.card) * F.δ' + (81 / 32) * (2 * F.K.card) * (F.ε + F.ε') ^ 2 = _
  unfold bud FarH.cA; rw [F.m_eq]; push_cast; ring

lemma ev_sub (t : ℝ) : F.ev t ⊆ F.toFarH.ev t := by
  intro y hy
  have h0 := MLEJets.Far56c.gaussDens_pos (F.hSig F.p₀) y
  show ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens (F.Sig F.p₀) y) ≤ ⨆ θ ∈ F.Θfar, ENNReal.ofReal (gaussDens (F.Sig θ) y)
  refine le_of_forall_lt fun a ha => ?_
  have hat : a ≠ ⊤ := ne_top_of_lt ha
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.lt_ofReal_iff_toReal_lt hat] at ha
  set b := max a.toReal (exp (-t) * gaussDens (F.Sig F.p₀) y / 2) with hb
  have hX : 0 < exp (-t) * gaussDens (F.Sig F.p₀) y := by positivity
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hbX : b < exp (-t) * gaussDens (F.Sig F.p₀) y := max_lt ha (by linarith)
  have hlog : Real.log (b / gaussDens (F.Sig F.p₀) y) < -t := by
    rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ h0]; exact hbX
  have h1 : ((Real.log (b / gaussDens (F.Sig F.p₀) y) : ℝ) : EReal) < ⨆ θ ∈ F.Θfar, (F.L_n θ y : EReal) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlog) hy
  obtain ⟨θ, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hθ, h3⟩ := lt_iSup_iff.1 h2
  have hp := MLEJets.Far56c.gaussDens_pos (F.hSig θ) y
  have h4 : b < gaussDens (F.Sig θ) y := by
    have := (Real.log_lt_log_iff (by positivity) (by positivity)).1 (EReal.coe_lt_coe_iff.1 h3)
    exact (div_lt_div_iff_of_pos_right h0).1 this
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun θ (_ : θ ∈ F.Θfar) => ENNReal.ofReal (gaussDens (F.Sig θ) y)) θ hθ)
  rw [ENNReal.lt_ofReal_iff_toReal_lt hat]
  exact (le_max_left _ _).trans_lt h4
end FarFR

/-- **`prop:far` from (FR1)-(FR3) as printed**, both paragraphs. -/
theorem prop_far_paper {Θ ι κ : ℕ → Type} [∀ ν, DecidableEq (κ ν)] [∀ ν, Fintype (ι ν)] [∀ ν, Nonempty (ι ν)] {dim : ℕ → ℕ}
    (F : ∀ ν, FarFR (Θ ν) (ι ν) (κ ν) (dim ν)) :
    (∀ ν t, (F ν).P0 ((F ν).ev t) ≤ ENNReal.ofReal (Fintype.card (ι ν) * exp (t / 2 + (F ν).bud - (F ν).kap))) ∧
    ((∀ᶠ ν in atTop, (F ν).bud ≤ (F ν).kap / 2) →
      (∀ᶠ ν in atTop, ∀ t, (F ν).P0 ((F ν).ev t) ≤ ENNReal.ofReal (Fintype.card (ι ν) * exp (t / 2 - (F ν).kap / 2))) ∧
      (Tendsto (fun ν => (F ν).kap) atTop atTop →
        Tendsto (fun ν => Real.log (Fintype.card (ι ν)) / (F ν).kap) atTop (𝓝 0) →
        (∀ᶠ ν in atTop, (F ν).P0 ((F ν).ev ((F ν).kap / 2)) ≤ ENNReal.ofReal (Fintype.card (ι ν) * exp (-(F ν).kap / 4))) ∧
        Tendsto (fun ν => (Fintype.card (ι ν) : ℝ) * exp (-(F ν).kap / 4)) atTop (𝓝 0) ∧
        Tendsto (fun ν => (F ν).P0 {y | ∃ p ∈ (F ν).Θfar, ∀ p' ∈ (F ν).P, (F ν).L_n p' y ≤ (F ν).L_n p y}) atTop (𝓝 0) ∧
        ∀ M : ℝ, Tendsto (fun ν => (F ν).P0 ((F ν).ev M)) atTop (𝓝 0))) := by
  have hle : ∀ ν t, (F ν).P0 ((F ν).ev t) ≤ (F ν).P0 ((F ν).toFarH.ev t) := fun ν t => measure_mono ((F ν).ev_sub t)
  have M0 : ∀ ν t, (F ν).P0 ((F ν).toFarH.ev t) ≤ ENNReal.ofReal (Fintype.card (ι ν) * exp (t / 2 + (F ν).bud - (F ν).kap)) := fun ν t => by
    have := (F ν).toFarH.main t; rwa [FarFR.kap_eq, FarFR.bud_eq] at this
  have M1 : ∀ ν, (F ν).bud ≤ (F ν).kap / 2 → ∀ t, (F ν).P0 ((F ν).toFarH.ev t) ≤ ENNReal.ofReal (Fintype.card (ι ν) * exp (t / 2 - (F ν).kap / 2)) := fun ν h t => by
    have := (F ν).toFarH.main_kap (by rwa [FarFR.kap_eq, FarFR.bud_eq]) t; rwa [FarFR.kap_eq] at this
  have M2 : ∀ ν, (F ν).bud ≤ (F ν).kap / 2 → (F ν).P0 ((F ν).toFarH.ev ((F ν).kap / 2)) ≤ ENNReal.ofReal (Fintype.card (ι ν) * exp (-(F ν).kap / 4)) := fun ν h => by
    have := (F ν).toFarH.main_quarter (by rwa [FarFR.kap_eq, FarFR.bud_eq]); rwa [FarFR.kap_eq] at this
  refine ⟨fun ν t => (hle ν t).trans (M0 ν t), fun hb => ⟨hb.mono fun ν h t => (hle ν t).trans (M1 ν h t), fun hk hN => ?_⟩⟩
  have hlim : Tendsto (fun ν => ((Fintype.card (ι ν) : ℕ) : ℝ) * exp (-(F ν).kap / 4)) atTop (𝓝 0) :=
    far_tendsto_zero (fun ν => ((Fintype.card (ι ν) : ℕ) : ℝ)) (fun ν => (F ν).kap)
      (fun ν => by exact_mod_cast Fintype.card_pos) hk hN
  have hlim' : Tendsto (fun ν => ENNReal.ofReal (((Fintype.card (ι ν) : ℕ) : ℝ) * exp (-(F ν).kap / 4))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  have hM : ∀ M : ℝ, Tendsto (fun ν => (F ν).P0 ((F ν).toFarH.ev M)) atTop (𝓝 0) := fun M =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' (Eventually.of_forall fun _ => zero_le) (by
      filter_upwards [hb, hk.eventually_ge_atTop (2 * M)] with ν h1 h2
      exact (measure_mono ((F ν).toFarH.ev_mono (by linarith))).trans (M2 ν h1))
  refine ⟨hb.mono fun ν h => (hle ν _).trans (M2 ν h), hlim, ?_, fun M => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hM 0) (fun _ => zero_le) fun ν => measure_mono (F ν).toFarH.badMax_sub
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hM M) (fun _ => zero_le) fun ν => hle ν M
end Far


section NlBr
open MeasureTheory Filter Topology Set Matrix GaussianLean Real MLEJets.Far56c
variable {d q : ℕ}
/-- `lem:nlbrackets` with the clause `s²_± ≥ 0` of (FR1): `RvKB.nlbrackets_paper` and `ρ₀ ≤ σ_lo`. -/
theorem nlbrackets_s2 [NeZero d] (iβ : Fin q) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo) {σlo : ℝ} (hσ : 0 < σlo) :
    ∃ ρ₀ > (0 : ℝ), ∀ Cρ : ℝ, ∃ C' > (0 : ℝ), ∃ n₀ : ℕ, ∀ (a : Fin q) (P' : Set (Fin q → ℝ))
      (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ), FarSetting iβ (some a) P' f βlo βhi c C →
      ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → MLEJets.Far56c.cube pQ ρ ⊆ P' → σlo ≤ pQ a →
      ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (-Cρ) ≤ ρ → ∀ t : Fin n → EuclideanSpace ℝ (Fin d),
        0 ≤ sBr (some a) pQ (-ρ) ∧ 0 ≤ sBr (some a) pQ ρ ∧
        (∀ p ∈ MLEJets.Far56c.cube pQ ρ, (SigP (some a) f t p - SigBr (some a) f t pQ (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
          (SigBr (some a) f t pQ (C4 q C * ρ) ρ - SigP (some a) f t p).PosSemidef) ∧
        (exp (C' * ρ * Real.log n) • SigBr (some a) f t pQ (-(C4 q C * ρ)) (-ρ) - SigBr (some a) f t pQ (C4 q C * ρ) ρ).PosSemidef ∧
        (SigBr (some a) f t pQ (-(C4 q C * ρ)) (-ρ)).PosDef ∧
        ∀ k : EuclideanSpace ℝ (Fin d), ‖k‖ ≤ n → |Real.log (br f pQ (C4 q C * ρ) k) - Real.log (f pQ k)| ≤ C' * ρ * Real.log n := by
  obtain ⟨ρ₀, h0, H⟩ := RvKB.nlbrackets_paper (d := d) (βhi := βhi) iβ hc hC hβ hσ
  refine ⟨min ρ₀ σlo, lt_min h0 hσ, fun Cρ => ?_⟩
  obtain ⟨C', hC', n₀, H⟩ := H Cρ
  refine ⟨C', hC', n₀, fun a P' f S pQ ρ hρ hρ0 hQ hs n hn hnρ t => ?_⟩
  have h2 := hρ0.trans (min_le_right _ _)
  refine ⟨?_, ?_, H a P' f S pQ ρ hρ (hρ0.trans (min_le_left _ _)) hQ hs n hn hnρ t⟩
  · show 0 ≤ pQ a + -ρ; linarith
  · show 0 ≤ pQ a + ρ; linarith
end NlBr

section Qumle
open MLEJets.NlBeta Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
variable {d q r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:nlbeta`(iv), literally**: `Q^{(K)}(ϑ) = ∑_a(ϑ_a - ϑ_{0a})²∫_{|ω|≤K}m_a²` in the coordinates centred at `K`
(`τ^{(K)} = τ - 2β log K`), `m_τ = 1`, `m_β = 1+|log{(1+|ω|)/K}|`, `m_a = (1+|ω|)^{-γ_a}` otherwise. -/
def AssNlbetaIVprint (L : NlBetaLocal q r d) (γ : Fin q → ℝ) (Θ : Set (Fin q → ℝ)) : Prop :=
  ∀ C₀ : ℝ, ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∀ θ ∈ Θ, |θ L.iβ - L.ϑ0 L.iβ| ≤ C₀ / Real.log K →
    c * (((θ L.iτ - L.ϑ0 L.iτ) - 2 * (θ L.iβ - L.ϑ0 L.iβ) * Real.log K) ^ 2 * (∫ _ω in closedBall (0 : E) K, (1 : ℝ) ^ 2) +
        (θ L.iβ - L.ϑ0 L.iβ) ^ 2 * (∫ ω in closedBall (0 : E) K, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2) +
      ∑ b, if b = L.iτ ∨ b = L.iβ then 0 else (θ b - L.ϑ0 b) ^ 2 * ∫ ω in closedBall (0 : E) K, ((1 + ‖ω‖) ^ (-(γ b))) ^ 2) - C₁ ≤
    ∫ ω in closedBall (0 : E) K, (Real.exp (L.ℓ θ L.η0 ω) / Real.exp (L.ℓ L.ϑ0 L.η0 ω) - 1) ^ 2

/-- The printed assumption implies the form used in `RvKB.prop_qumle_IV`. -/
theorem nlbetaIVL_of_print (L : NlBetaLocal q r d) (γ : Fin q → ℝ) {Θ : Set (Fin q → ℝ)} (h : AssNlbetaIVprint L γ Θ) :
    RvKB.AssNlbetaIVL L γ Θ := by
  intro C₀
  obtain ⟨c, hc, C₁, hC₁, K₀, H⟩ := h C₀
  set v : ℝ := (volume (closedBall (0 : E) 1)).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  set κ := min 1 v with hκ
  have hκ0 : 0 < κ := lt_min one_pos hv0
  refine ⟨c * κ, by positivity, C₁, hC₁, max K₀ 1, fun K hK θ hθ hb => ?_⟩
  have hK1 : 1 ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := by linarith
  refine le_trans (sub_le_sub_right ?_ _) (H K ((le_max_left _ _).trans hK) θ hθ hb)
  have cpt : IsCompact (closedBall (0 : E) K) := isCompact_closedBall _ _
  have hvK : volume.real (closedBall (0 : E) K) = v * K ^ d := by
    rw [Measure.real, Measure.addHaar_closedBall' _ _ hK0.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have i1 : (∫ _ω in closedBall (0 : E) K, (1 : ℝ) ^ 2) = v * K ^ d := by
    rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, hvK]
  have hlc : Continuous fun ω : E => (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 := by
    refine (continuous_const.add (Continuous.abs ?_)).pow 2
    exact Continuous.log (by fun_prop) fun ω => by positivity
  have i2 : v * K ^ d ≤ ∫ ω in closedBall (0 : E) K, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 := by
    rw [← i1]
    refine setIntegral_mono (continuous_const.continuousOn.integrableOn_compact cpt) (hlc.continuousOn.integrableOn_compact cpt) fun ω => ?_
    exact pow_le_pow_left₀ zero_le_one (by linarith [abs_nonneg (Real.log ((1 + ‖ω‖) / K))]) 2
  have i3 : ∀ b, GaussianLean.R1.bSqP d (γ b) K ≤ ∫ ω in closedBall (0 : E) K, ((1 + ‖ω‖) ^ (-(γ b))) ^ 2 := fun b => by
    have hc' : Continuous fun ω : E => ((1 + ‖ω‖) ^ (-(γ b))) ^ 2 :=
      ((by fun_prop : Continuous fun ω : E => 1 + ‖ω‖).rpow_const fun ω => Or.inl (by positivity)).pow 2
    refine setIntegral_mono_set (hc'.continuousOn.integrableOn_compact cpt) (Eventually.of_forall fun ω => sq_nonneg _) ?_
    have hsub : GaussianLean.closedAnnulus 1 K ⊆ closedBall (0 : E) K := fun ω hω => by
      rw [mem_closedBall_zero_iff]; exact hω.2
    exact Eventually.of_forall fun ω h => hsub h
  have bnn : ∀ b, 0 ≤ GaussianLean.R1.bSqP d (γ b) K := fun b => integral_nonneg fun ω => sq_nonneg _
  have hKd : 0 ≤ K ^ d := by positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [i1]
    have k1 : κ * K ^ d ≤ v * K ^ d := mul_le_mul_of_nonneg_right (min_le_right _ _) hKd
    have := mul_le_mul_of_nonneg_left k1 (sq_nonneg ((θ L.iτ - L.ϑ0 L.iτ) - 2 * (θ L.iβ - L.ϑ0 L.iβ) * Real.log K))
    have := mul_le_mul_of_nonneg_left (k1.trans i2) (sq_nonneg (θ L.iβ - L.ϑ0 L.iβ))
    nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hbb
    · simp
    · calc κ * ((θ b - L.ϑ0 b) ^ 2 * GaussianLean.R1.bSqP d (γ b) K) ≤ 1 * ((θ b - L.ϑ0 b) ^ 2 * GaussianLean.R1.bSqP d (γ b) K) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg (sq_nonneg _) (bnn b))
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (i3 b) (sq_nonneg _)
end Qumle

section Random
open MeasureTheory Filter Topology ProbabilityTheory GaussianLean AsymptoticStats MLEJets.RandomDesigns MLEJets.RandomDesignInfo MLEJets.RandomDesignF RvKB
open Matrix Module
open scoped ENNReal
universe u
variable {d q : ℕ}

/-- Truncation of a score. -/
def trc (s : Freq d → ℝ) (N : ℕ) (ω : Freq d) : ℝ := max (-(N : ℝ)) (min (s ω) N)

lemma trc_abs (s : Freq d → ℝ) (N : ℕ) (ω : Freq d) : |trc s N ω| ≤ N ∧ |trc s N ω| ≤ |s ω| := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold trc
  constructor
  · rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · rw [abs_le]
    constructor
    · refine le_trans ?_ (le_max_right _ _)
      exact le_min (neg_abs_le _) (by linarith [abs_nonneg (s ω)])
    · exact max_le (by linarith [abs_nonneg (s ω)]) ((min_le_left _ _).trans (le_abs_self _))

lemma trc_eq (s : Freq d → ℝ) (ω : Freq d) : ∀ᶠ N : ℕ in atTop, trc s N ω = s ω := by
  obtain ⟨N0, h0⟩ := exists_nat_ge |s ω|
  filter_upwards [eventually_ge_atTop N0] with N hN
  have : |s ω| ≤ N := h0.trans (by exact_mod_cast hN)
  obtain ⟨a, b⟩ := abs_le.1 this
  unfold trc; rw [min_eq_left b, max_eq_right a]

/-- The information of the truncated scores converges, for every design. -/
lemma infoSet_trc {f s : Freq d → ℝ} (hs : Measurable s) (hf : Measurable f) (hsf : Integrable fun ω => s ω * f ω) (S : Finset (Freq d)) :
    Tendsto (fun N : ℕ => infoSet volume f (trc s N) S) atTop (𝓝 (infoSet volume f s S)) := by
  have hm : ∀ N : ℕ, Measurable (trc s N) := fun N => measurable_const.max (hs.min measurable_const)
  have hc : Tendsto (fun N : ℕ => specCov volume (enumF S) (fun ω => trc s N ω * f ω)) atTop
      (𝓝 (specCov volume (enumF S) (fun ω => s ω * f ω))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
    simp only [specCov, Matrix.of_apply]
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖s ω * f ω‖) (fun N => ?_) hsf.norm (fun N => ?_) ?_
    · exact ((by fun_prop : Continuous fun ω : Freq d => Real.cos (inner ℝ ω (enumF S i - enumF S k))).measurable.mul
        ((hm N).mul hf)).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖Real.cos (inner ℝ ω (enumF S i - enumF S k))‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have h2 : ‖trc s N ω‖ ≤ ‖s ω‖ := (trc_abs s N ω).2
      calc _ ≤ 1 * (‖s ω‖ * ‖f ω‖) := by gcongr
        _ = _ := one_mul _
    · refine Eventually.of_forall fun ω => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [trc_eq s ω] with N hN; rw [hN]
  unfold infoSet infoFin
  have hcont : Continuous fun A : Matrix (Fin S.card) (Fin S.card) ℝ =>
      (1 / 2 : ℝ) * ((specCov volume (enumF S) f)⁻¹ * A * (specCov volume (enumF S) f)⁻¹ * A).trace :=
    continuous_const.mul (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul continuous_id).matrix_trace
  exact (hcont.tendsto _).comp hc

lemma infoSet_nonneg' {f s : Freq d → ℝ} (hf0 : ∀ ω, 0 < f ω) (hfi : Integrable f) (hs : Measurable s) (hf : Measurable f)
    (hsf : Integrable fun ω => s ω * f ω) (S : Finset (Freq d)) : 0 ≤ infoSet volume f s S :=
  ge_of_tendsto' (infoSet_trc hs hf hsf S) fun N => infoSet_nonneg (designHyp_freq hf0 hfi (measurable_const.max (hs.min measurable_const)) fun ω => (trc_abs s N ω).1) S

lemma measurable_infoSet' {f s : Freq d → ℝ} (hf0 : ∀ ω, 0 < f ω) (hfi : Integrable f) (hs : Measurable s) (hf : Measurable f)
    (hsf : Integrable fun ω => s ω * f ω) (n : ℕ) : Measurable fun x : Fin n → Freq d => infoSet volume f s (Finset.univ.image x) :=
  measurable_of_tendsto_metrizable (fun N : ℕ => measurable_infoSet_image
    (designHyp_freq hf0 hfi (measurable_const.max (hs.min measurable_const)) fun ω => (trc_abs s N ω).1) n)
    (tendsto_pi_nhds.2 fun _ => infoSet_trc hs hf hsf _)

lemma continuous_info' {f : Freq d → ℝ} {sc : Fin q → Freq d → ℝ}
    (hint : ∀ a, Integrable (fun ω => sc a ω * f ω)) (S : Finset (Freq d)) : Continuous fun w : Fin q → ℝ => infoSet volume f (scW sc w) S := by
  have e : ∀ w : Fin q → ℝ, specCov volume (enumF S) (fun ω => scW sc w ω * f ω) =
      ∑ a, w a • specCov volume (enumF S) (fun ω => sc a ω * f ω) := by
    intro w; ext i k
    simp only [specCov, scW, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · intro a _
      refine Integrable.const_mul ?_ _
      refine (hint a).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  unfold infoSet infoFin
  simp only [e]
  have hc : Continuous fun w : Fin q → ℝ => ∑ a, w a • specCov volume (enumF S) (fun ω => sc a ω * f ω) :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).smul continuous_const
  exact continuous_const.mul (((continuous_const.matrix_mul hc).matrix_mul continuous_const).matrix_mul hc).matrix_trace

lemma effN_eq_rat' {f : Freq d → ℝ} {sc : Fin q → Freq d → ℝ} (hint : ∀ a, Integrable (fun ω => sc a ω * f ω))
    (j : Fin q) (S : Finset (Freq d)) (hnn : ∀ w : Fin q → ℝ, 0 ≤ infoSet volume f (scW sc w) S) :
    effN f sc j S = ⨅ r : Fin q → ℚ, infoSet volume f (scW sc (ratW j r).1) S := by
  have : Nonempty {w : Fin q → ℝ // w j = 1} := ⟨ratW j 0⟩
  have b1 : BddBelow (Set.range fun w : {w : Fin q → ℝ // w j = 1} => infoSet volume f (scW sc w.1) S) := ⟨0, by rintro _ ⟨w, rfl⟩; exact hnn _⟩
  have b2 : BddBelow (Set.range fun r : Fin q → ℚ => infoSet volume f (scW sc (ratW j r).1) S) := ⟨0, by rintro _ ⟨w, rfl⟩; exact hnn _⟩
  refine le_antisymm (le_ciInf fun r => ciInf_le b1 (ratW j r)) (le_ciInf fun w => ?_)
  have hcont : Continuous fun c : Fin q → ℝ => infoSet volume f (scW sc (Function.update c j 1)) S :=
    (continuous_info' hint S).comp (continuous_id.update j continuous_const)
  have hdense : DenseRange fun (r : Fin q → ℚ) (a : Fin q) => ((r a : ℚ) : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hcl : IsClosed {c : Fin q → ℝ | (⨅ r : Fin q → ℚ, infoSet volume f (scW sc (ratW j r).1) S) ≤ infoSet volume f (scW sc (Function.update c j 1)) S} :=
    isClosed_le continuous_const hcont
  have hall := hdense.induction_on (p := fun c : Fin q → ℝ => (⨅ r : Fin q → ℚ, infoSet volume f (scW sc (ratW j r).1) S) ≤
    infoSet volume f (scW sc (Function.update c j 1)) S) w.1 hcl (fun r => ciInf_le b2 r)
  have e : Function.update w.1 j 1 = w.1 := by
    funext a; by_cases h : a = j
    · subst h; simp [w.2]
    · simp [h]
  rwa [e] at hall

/-- **`prop:random`(d)** for any other coordinates: only `s_j` has the bound `B(1+|ω|)^{-γ}`; the other scores are measurable with
`∫s_a²f < ∞` (`ass:tr-density`(iii)), possibly unbounded (e.g. `s_β`). -/
theorem random_d_L2 [Nontrivial (Freq d)] {D : Set (Freq d)} (hD : Bornology.IsBounded D) (CF Mr : ℝ) (hCF : 0 ≤ CF) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hγd : 2 * γ < finrank ℝ (Freq d)) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Freq d → ℝ) (q : ℕ) (sc : Fin q → Freq d → ℝ) (j : Fin q), (∀ x, 0 < f x) → (∀ ω, f (-ω) = f ω) → Measurable f →
      Integrable f → (∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ Mr * f (ω - ζ)) → (∀ a, Measurable (sc a)) →
      (∀ ω, |sc j ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) → (∀ a, Integrable fun ω => sc a ω ^ 2 * f ω) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → Freq d),
      (∀ i, Measurable (U i)) → iIndepFun U P → (∀ i, IdentDistrib (U i) (U 0) P P) →
      (∀ i ω, U i ω ∈ D) → (∀ x, P (U 0 ⁻¹' {x}) = 0) →
      let α := 1 - 2 * γ / finrank ℝ (Freq d)
      let G := ofFinset (effN f sc j)
      (∀ n ω, 0 ≤ G (Tn U n ω) / (n : ℝ) ^ α ∧ G (Tn U n ω) / (n : ℝ) ^ α ≤ M) ∧
      (∃ L, 0 ≤ L ∧ L ≤ M ∧ ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
      (∃ L, 0 ≤ L ∧ L ≤ M ∧ ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) := by
  obtain ⟨M, hM, H⟩ := prop_random_F.{u, u, u} hD CF Mr hCF hγ hγd hB
  refine ⟨M, hM, fun f q sc j hf0 hfe hfm hfi hr hsm hsj hL2 Ω _ P _ U hUm hind hid hUD hat => ?_⟩
  intro α G
  have hint : ∀ a, Integrable (fun ω => sc a ω * f ω) := fun a => by
    refine (hfi.add (hL2 a)).mono' ((hsm a).mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h1 : |sc a ω| ≤ 1 + sc a ω ^ 2 := by nlinarith [sq_abs (sc a ω), sq_nonneg (|sc a ω| - 1), abs_nonneg (sc a ω)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf0 ω)]
    calc |sc a ω| * f ω ≤ (1 + sc a ω ^ 2) * f ω := mul_le_mul_of_nonneg_right h1 (hf0 ω).le
      _ = _ := by simp only [Pi.add_apply]; ring
  have hWm : ∀ w : Fin q → ℝ, Measurable (scW sc w) := fun w => Finset.measurable_sum _ fun a _ => (hsm a).const_mul _
  have hWi : ∀ w : Fin q → ℝ, Integrable (fun ω => scW sc w ω * f ω) := fun w => by
    have : (fun ω => scW sc w ω * f ω) = fun ω => ∑ a, w a * (sc a ω * f ω) := by
      funext ω; simp only [scW, Finset.sum_mul, mul_assoc]
    rw [this]; exact integrable_finsetSum _ fun a _ => (hint a).const_mul _
  have hnn : ∀ S (w : Fin q → ℝ), 0 ≤ infoSet volume f (scW sc w) S := fun S w => infoSet_nonneg' hf0 hfi (hWm w) hfm (hWi w) S
  have hbd : ∀ S, BddBelow (Set.range fun w : {w : Fin q → ℝ // w j = 1} => infoSet volume f (scW sc w.1) S) := fun S =>
    ⟨0, by rintro _ ⟨w, rfl⟩; exact hnn S _⟩
  have hne : Nonempty {w : Fin q → ℝ // w j = 1} := ⟨ratW j 0⟩
  have h1 : scW sc (Pi.single j 1) = sc j := by
    funext ω; simp [scW, Pi.single_apply]
  have hG : ∀ S, 0 ≤ G S ∧ G S ≤ ofFinset (infoSet volume f (sc j)) S := fun S => by
    simp only [G, ofFinset]; split_ifs with h
    · refine ⟨le_ciInf fun w => hnn _ _, (ciInf_le (hbd _) ⟨Pi.single j 1, by simp⟩).trans (le_of_eq ?_)⟩
      simp only [h1]
    · simp
  have hGm : ∀ n, Measurable fun u : ℕ → Freq d => G (ptSet u n) := by
    refine measurable_ofFinset_ptSet _ fun n => ?_
    simp only [effN_eq_rat' hint j _ (hnn _)]
    exact Measurable.iInf fun r => measurable_infoSet' hf0 hfi (hWm _) hfm (hWi _) n
  have h := H f (sc j) hf0 hfe hfm hfi hr (hsm j) hsj P U hUm hind hid hUD hat
  refine ⟨fun n ω => ?_, h.2.2.2.2.2.2.2 G hGm hG⟩
  have hp : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨div_nonneg (hG _).1 hp, (div_le_div_of_nonneg_right (hG _).2 hp).trans (h.1 n ω).2.2⟩
end Random
end RvN
