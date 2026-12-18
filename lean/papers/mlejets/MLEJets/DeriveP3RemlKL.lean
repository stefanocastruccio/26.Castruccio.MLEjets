import MLEJets.DeriveP3Reml
import GaussianLean.Eigenvalues.Pencil
import GaussianLean.Matrices.QuadFormBounds

/-!
# (K) for the REML contrast data, derived from (K) for the full data (`P3RemlKL`)

The Kullback–Leibler part of the contrast data `Aᵀy` is `𝒦ᴬ(u,η₀) = klPart(QSQᵀ)` with `S = Φᵀdiag(r_{u,η₀})Φ` the
whitened perturbation of the full data and `Q = (AᵀΣ₀A)^{-1/2}AᵀV` the co-isometry of the compression
(`finContr_whitens`, `QQᵀ = I`, `Q` of size `k × m`, `k + r₀ = m`). Data processing gives `𝒦ᴬ ≤ 𝒦`, the wrong direction;
the lower bound comes from the eigenvalue form `klPart E = ½∑ψ(1+λᵢ)`, `ψ(x) = φ(1/x) = 1/x - 1 + log x`
(`klPart_eq_sum_phi`): the eigenvalues of `I + PSP` (`P = QᵀQ`, the projection on the range of `Qᵀ`) interlace those
of `I + S` with shift `r₀` (Courant–Fischer for pencils agreeing as quadratic forms on the `k`-dimensional range of
`Qᵀ`, `pencil_sum_phi_quad`), `ψ` is decreasing on `(0,1]`, increasing on `[1,∞)` and bounded on the spectral window of
(F1), and `klPart(PSP) = klPart(QSQᵀ)` (Sylvester's determinant identity and a push-through for the trace). Hence
`𝒦ᴬ(u,η₀) ≥ 𝒦(u,η₀) - r₀((min c₁ 1)⁻¹ + max C₁ 1)`, and (K) for the contrasts follows from (K) for the full data
(through `P3LkKLMat`, derived from the paper's hypotheses) with a shifted constant.

## Main results

* `pencil_card_le_add_quad`, `pencil_sum_phi_quad`: the pencil lemma when the pencils agree only as quadratic forms on
  a subspace of codimension `k`.
* `psiK`, `psiK_antitoneOn`, `psiK_monotoneOn`, `psiK_le`: `ψ(x) = 1/x - 1 + log x`.
* `klPart_transpose_conj`: `klPart(QᵀYQ) = klPart Y` for `QQᵀ = I`.
* `klPart_compress_ge`: `klPart(QSQᵀ) ≥ klPart S - r₀((min a 1)⁻¹ + max b 1)` when the eigenvalues of `I + S` lie in
  `[a,b]`, `a > 0`, `QQᵀ = I`, `k + r₀ = m`.
* `p3RemlKL_of_paperHyps`: `P3RemlKL` from `P3IsCovModel`, `P3PaperHyp0`, `P3RepMatches`, `P3AllMatches` and
  `kₙ + r₀ = mₙ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Matrix Filter Topology Set GaussianLean Module Finset

set_option linter.unusedSectionVars false

/-! ### The pencil lemma for quadratic-form agreement -/

section PencilQuad

variable {n : ℕ}

open Classical in
/-- **Pencil interlacing, counting form, quadratic-form version**: as `pencil_card_le_add` with the same `A₀`, when
`Ãg` and `Ag` agree only as quadratic forms on `K` (`codim K ≤ k`). -/
theorem pencil_card_le_add_quad (A₀ Ag Atg B Bt : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (hBt : IsUnit Bt)
    (mu mt : Fin n → ℝ) (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (ht₀ : Bt * A₀ * Btᵀ = 1) (htg : Bt * Atg * Btᵀ = diagonal mt)
    (K : Submodule ℝ (Fin n → ℝ)) (k : ℕ) (hK : n ≤ finrank ℝ K + k)
    (hKg : ∀ x ∈ K, x ⬝ᵥ Atg *ᵥ x = x ⬝ᵥ Ag *ᵥ x) (t : ℝ) :
    (univ.filter fun i => t ≤ mu i).card ≤ (univ.filter fun i => t ≤ mt i).card + k := by
  obtain ⟨W, hWdim, hW⟩ := exists_nonneg_subspace (coordEquiv B hB) (fun i => mu i - t)
  have hWK : ∀ x ∈ W ⊓ K, 0 ≤ ∑ i, (mt i - t) * (coordEquiv Bt hBt x i) ^ 2 := by
    intro x hx
    obtain ⟨hxW, hxK⟩ := Submodule.mem_inf.mp hx
    rw [← pencil_form A₀ Atg Bt hBt mt ht₀ htg t x, Matrix.sub_mulVec, dotProduct_sub, hKg x hxK,
      ← dotProduct_sub, ← Matrix.sub_mulVec, pencil_form A₀ Ag B hB mu h₀ hg t x]
    exact hW x hxW
  have h1 := finrank_le_card_nonneg (coordEquiv Bt hBt) (fun i => mt i - t) (W ⊓ K) hWK
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W K
  have h3 := Submodule.finrank_le (W ⊔ K)
  simp only [Module.finrank_fin_fun] at h3
  simp only [sub_nonneg] at hWdim h1
  omega

/-- **Pencil lemma, sum form, quadratic-form version** (`pencil_sum_phi` when the pencils `(A₀, Ag)`, `(A₀, Ãg)`
agree as quadratic forms on a subspace of codimension `k`): `∑ φ(μ̃ᵢ) ≥ ∑ φ(μᵢ) - 2k`. -/
theorem pencil_sum_phi_quad (A₀ Ag Atg B Bt : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (hBt : IsUnit Bt)
    (mu mt : Fin n → ℝ) (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (ht₀ : Bt * A₀ * Btᵀ = 1) (htg : Bt * Atg * Btᵀ = diagonal mt)
    (K : Submodule ℝ (Fin n → ℝ)) (k : ℕ) (hK : n ≤ finrank ℝ K + k)
    (hKg : ∀ x ∈ K, x ⬝ᵥ Atg *ᵥ x = x ⬝ᵥ Ag *ᵥ x)
    (hpos : ∀ i, 0 < mt i) (phi : ℝ → ℝ) (h0 : ∀ x, 0 ≤ phi x) (hle : ∀ x, phi x ≤ 1)
    (hdec : AntitoneOn phi (Set.Ioc 0 1)) (hinc : MonotoneOn phi (Set.Ici 1)) :
    ∑ i, phi (mu i) - 2 * k ≤ ∑ i, phi (mt i) := by
  set s := sortedN mu
  set s' := sortedN mt
  have c1 : ∀ t, ((range n).filter fun j => t ≤ s j).card ≤ ((range n).filter fun j => t ≤ s' j).card + k := by
    intro t; rw [card_sortedN, card_sortedN]
    exact pencil_card_le_add_quad A₀ Ag Atg B Bt hB hBt mu mt h₀ hg ht₀ htg K k hK hKg t
  have c2 : ∀ t, ((range n).filter fun j => t ≤ s' j).card ≤ ((range n).filter fun j => t ≤ s j).card + k := by
    intro t; rw [card_sortedN, card_sortedN]
    exact pencil_card_le_add_quad A₀ Atg Ag Bt B hBt hB mt mu ht₀ htg h₀ hg K k hK
      (fun x hx => (hKg x hx).symm) t
  have i1 := sorted_interlace s s' (sortedN_mono _) (sortedN_mono _) c1
  have i2 := sorted_interlace s' s (sortedN_mono _) (sortedN_mono _) c2
  have hp : ∀ i < n, 0 < s' i := by
    intro i hi; simp only [s', sortedN, extN, hi, dite_true, Function.comp_apply]; exact hpos _
  have := sum_phi_interlace n k s s' phi hp i2 i1 h0 hle hdec hinc
  rwa [sum_sortedN, sum_sortedN] at this

/-- The spectral diagonalization of `I + X` (`X` symmetric) as a pencil with `A₀ = I`: `B = Vᵀ`, `BBᵀ = I`,
`B(I+X)Bᵀ = diag(1 + λᵢ)`. -/
lemma pencil_diag_one_add {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ B * 1 * Bᵀ = 1 ∧
      B * (1 + X) * Bᵀ = diagonal fun i => 1 + hX.eigenvalues i := by
  obtain ⟨hspec, hVV⟩ := real_spectral X hX
  set V : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hVV
  refine ⟨Vᵀ, ?_, by rw [Matrix.mul_one, transpose_transpose, hVV], ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hVV)
  · rw [transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV]
    conv_lhs => rw [hspec]
    rw [show Vᵀ * (V * diagonal (fun i => hX.eigenvalues i) * Vᵀ) * V =
      (Vᵀ * V) * diagonal (fun i => hX.eigenvalues i) * (Vᵀ * V) by simp only [Matrix.mul_assoc], hVV,
      Matrix.one_mul, Matrix.mul_one, ← diagonal_one, diagonal_add]

end PencilQuad

/-! ### `ψ(x) = φ(1/x)` -/

section Psi

/-- `ψ(x) = φ(1/x) = 1/x - 1 + log x`: the Kullback–Leibler summand in terms of the eigenvalue `x` of `I + E`. -/
noncomputable def psiK (x : ℝ) : ℝ := x⁻¹ - 1 + Real.log x

lemma phi_inv_eq_psiK (x : ℝ) : phi x⁻¹ = psiK x := by
  simp only [phi, psiK, Real.log_inv]; ring

lemma psiK_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psiK x := by
  rw [← phi_inv_eq_psiK]; exact phi_nonneg (inv_pos.2 hx)

/-- `ψ` is nonincreasing on `(0,1]` (`log t ≤ t - 1`). -/
lemma psiK_antitoneOn : AntitoneOn psiK (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, -⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hl := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hl
  simp only [psiK]
  have e : x⁻¹ - y⁻¹ - (y / x - 1) = (y - x) * (1 - y) / (x * y) := by field_simp
  have : 0 ≤ (y - x) * (1 - y) / (x * y) := by
    apply div_nonneg _ (mul_pos hx0 hy0).le; nlinarith
  linarith

/-- `ψ` is nondecreasing on `[1,∞)` (`log t ≥ 1 - 1/t`). -/
lemma psiK_monotoneOn : MonotoneOn psiK (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hl
  simp only [psiK]
  have e : (1 - (y / x)⁻¹) - (x⁻¹ - y⁻¹) = (y - x) * (x - 1) / (x * y) := by field_simp
  have : 0 ≤ (y - x) * (x - 1) / (x * y) := by
    apply div_nonneg _ (mul_pos hx0 hy0).le; nlinarith
  linarith

/-- `ψ(x) ≤ a⁻¹ + b` on `[a, b]`, `a > 0`. -/
lemma psiK_le {a b x : ℝ} (ha : 0 < a) (hxa : a ≤ x) (hxb : x ≤ b) : psiK x ≤ a⁻¹ + b := by
  have hx0 : 0 < x := lt_of_lt_of_le ha hxa
  have h1 : x⁻¹ ≤ a⁻¹ := inv_anti₀ ha hxa
  have h2 := Real.log_le_sub_one_of_pos hx0
  simp only [psiK]; linarith

/-- The truncation `min(max(ψ,0),B)/B` (values in `[0,1]`, same monotonicity as `ψ` on `(0,∞)`). -/
noncomputable def psiT (B x : ℝ) : ℝ := min (max (psiK x) 0) B / B

lemma psiT_nonneg {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 ≤ psiT B x :=
  div_nonneg (le_min (le_max_right _ _) hB.le) hB.le

lemma psiT_le_one {B : ℝ} (hB : 0 < B) (x : ℝ) : psiT B x ≤ 1 := by
  rw [psiT, div_le_one hB]; exact min_le_right _ _

lemma psiT_eq {B x : ℝ} (hx : 0 < x) (hxB : psiK x ≤ B) : psiT B x = psiK x / B := by
  rw [psiT, max_eq_left (psiK_nonneg hx), min_eq_left hxB]

lemma psiT_antitoneOn {B : ℝ} (hB : 0 < B) : AntitoneOn (psiT B) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  unfold psiT
  gcongr
  exact psiK_antitoneOn hx hy hxy

lemma psiT_monotoneOn {B : ℝ} (hB : 0 < B) : MonotoneOn (psiT B) (Set.Ici 1) := by
  intro x hx y hy hxy
  unfold psiT
  gcongr
  exact psiK_monotoneOn hx hy hxy

/-- **Eigenvalue form of `klPart` in terms of `ψ`**: `klPart E = ½∑ψ(1+λᵢ)` when `1 + λᵢ > 0`. -/
lemma klPart_eq_sum_psiK {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian)
    (hpos : ∀ i, 0 < 1 + hE.eigenvalues i) : klPart E = (1 / 2) * ∑ i, psiK (1 + hE.eigenvalues i) := by
  rw [klPart_eq_sum_phi hE hpos]
  simp only [phi_inv_eq_psiK]

end Psi

/-! ### Compressions of the Kullback–Leibler part -/

section CompressKL

variable {m k : ℕ}

/-- `RSRᵀ` is symmetric for symmetric `S`. -/
lemma isHermitian_conj_transpose {p : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsHermitian)
    (R : Matrix (Fin p) (Fin m) ℝ) : (R * S * Rᵀ).IsHermitian := by
  have hS' : Sᵀ = S := by
    have := hS; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose, hS',
    Matrix.mul_assoc]

/-- `xᵀ(PSP)x = (Px)ᵀS(Px)` for symmetric `P`. -/
lemma quad_conj_sym {P S : Matrix (Fin m) (Fin m) ℝ} (hP : Pᵀ = P) (x : Fin m → ℝ) :
    x ⬝ᵥ (P * S * P) *ᵥ x = (P *ᵥ x) ⬝ᵥ S *ᵥ (P *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP]

/-- **`klPart(QᵀYQ) = klPart Y`** for `QQᵀ = I` and `I + Y` invertible (Sylvester's determinant identity
`det(I + QᵀYQ) = det(I + YQQᵀ)` and the push-through `(I + QᵀYQ)⁻¹Qᵀ = Qᵀ(I + Y)⁻¹`). -/
theorem klPart_transpose_conj {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) {Y : Matrix (Fin k) (Fin k) ℝ}
    (hY : IsUnit (1 + Y).det) : klPart (Qᵀ * Y * Q) = klPart Y := by
  have hdet : (1 + Qᵀ * Y * Q).det = (1 + Y).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]
  set G := 1 + Qᵀ * Y * Q with hG
  set H := 1 + Y with hH
  have hG' : IsUnit G.det := hdet ▸ hY
  have hGQ : G * Qᵀ = Qᵀ * H := by
    rw [hG, hH, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hpush : G⁻¹ * Qᵀ = Qᵀ * H⁻¹ := by
    calc G⁻¹ * Qᵀ = G⁻¹ * Qᵀ * (H * H⁻¹) := by rw [mul_nonsing_inv _ hY, Matrix.mul_one]
      _ = G⁻¹ * (G * Qᵀ) * H⁻¹ := by rw [hGQ]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * H⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hG', Matrix.one_mul]
  have htr : (Qᵀ * Y * Q * G⁻¹).trace = (Y * H⁻¹).trace := by
    rw [show Qᵀ * Y * Q * G⁻¹ = Qᵀ * (Y * Q * G⁻¹) by simp only [Matrix.mul_assoc], trace_mul_comm,
      show Y * Q * G⁻¹ * Qᵀ = Y * Q * (G⁻¹ * Qᵀ) by simp only [Matrix.mul_assoc], hpush,
      show Y * Q * (Qᵀ * H⁻¹) = Y * (Q * Qᵀ) * H⁻¹ by simp only [Matrix.mul_assoc], hQ, Matrix.mul_one]
  rw [klPart, klPart, hdet, htr]

/-- **The Kullback–Leibler part under compression** (interlacing with shift `r₀`): if the eigenvalues of `I + S` lie
in `[a, b]`, `a > 0`, `Q` is `k × m` with `QQᵀ = I` and `k + r₀ = m`, then
`klPart(QSQᵀ) ≥ klPart S - r₀((min a 1)⁻¹ + max b 1)`. -/
theorem klPart_compress_ge {r₀ : ℕ} (hk : k + r₀ = m) {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsHermitian)
    {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i, a ≤ 1 + hS.eigenvalues i ∧ 1 + hS.eigenvalues i ≤ b) :
    klPart S - r₀ * ((min a 1)⁻¹ + max b 1) ≤ klPart (Q * S * Qᵀ) := by
  set a' := min a 1 with ha'
  set b' := max b 1 with hb'
  have ha'0 : 0 < a' := lt_min ha one_pos
  set Bψ := a'⁻¹ + b' with hBψ
  have hb'1 : 1 ≤ b' := le_max_right _ _
  have hBψ0 : 0 < Bψ := by positivity
  set P := Qᵀ * Q with hPdef
  have hPt : Pᵀ = P := by rw [hPdef, transpose_mul, transpose_transpose]
  set Y := Q * S * Qᵀ with hYdef
  set X := P * S * P with hXdef
  have hXY : X = Qᵀ * Y * Q := by simp only [hXdef, hPdef, hYdef, Matrix.mul_assoc]
  have hYh : Y.IsHermitian := isHermitian_conj_transpose hS Q
  have hXh : X.IsHermitian := by
    have := isHermitian_conj_transpose hYh Qᵀ
    rwa [transpose_transpose, ← hXY] at this
  -- `klPart X = klPart Y`
  have hYeig := eigen_compress hQ hS hYh h
  have hYdet : IsUnit (1 + Y).det :=
    (AsymptoticStats.posDef_one_add_of_eigenvalues hYh ha fun i => (hYeig i).1).det_pos.ne'.isUnit
  have hXYkl : klPart X = klPart Y := by rw [hXY]; exact klPart_transpose_conj hQ hYdet
  -- the spectrum of `I + X` lies in `[a', b']`
  have hPx : ∀ x : Fin m → ℝ, x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := fun x => by
    rw [hPdef, ← mulVec_mulVec, dot_transpose_mulVec hQ, dotProduct_mulVec, vecMul_transpose]
  have hXeig : ∀ i, a' ≤ 1 + hXh.eigenvalues i ∧ 1 + hXh.eigenvalues i ≤ b' := by
    refine AsymptoticStats.eigenvalues_one_add_mem_of_quad hXh fun x => ?_
    set y := P *ᵥ x
    have hq := quad_of_eigen hS h y
    have e1 : x ⬝ᵥ ((1 + X) *ᵥ x) = x ⬝ᵥ x - y ⬝ᵥ y + y ⬝ᵥ ((1 + S) *ᵥ y) := by
      rw [add_mulVec, add_mulVec, one_mulVec, one_mulVec, dotProduct_add, dotProduct_add, hXdef,
        quad_conj_sym hPt]
      ring
    have hyx : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
      have h0 := GaussianLean.dotProduct_self_nonneg' (x - y)
      have e : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]; ring
      have := hPx x
      linarith
    have hy0 := GaussianLean.dotProduct_self_nonneg' y
    have hx0 := GaussianLean.dotProduct_self_nonneg' x
    rw [e1]
    have ha1 : a' ≤ a := min_le_left _ _
    have ha2 : a' ≤ 1 := min_le_right _ _
    have hb1 : b ≤ b' := le_max_left _ _
    constructor <;> nlinarith [hq.1, hq.2]
  -- the pencil lemma
  obtain ⟨B, hB, hB₀, hBg⟩ := pencil_diag_one_add hS
  obtain ⟨Bt, hBt, hBt₀, hBtg⟩ := pencil_diag_one_add hXh
  set K := LinearMap.range (Qᵀ.mulVecLin)
  have hinj : Function.Injective (Qᵀ.mulVecLin) := by
    intro v w hvw
    simp only [Matrix.mulVecLin_apply] at hvw
    have := congrArg (Q *ᵥ ·) hvw
    simpa only [mulVec_mulVec, hQ, one_mulVec] using this
  have hK : m ≤ finrank ℝ K + r₀ := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]; omega
  have hKg : ∀ x ∈ K, x ⬝ᵥ (1 + X) *ᵥ x = x ⬝ᵥ (1 + S) *ᵥ x := by
    rintro x ⟨z, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    have hPz : P *ᵥ (Qᵀ *ᵥ z) = Qᵀ *ᵥ z := by
      rw [hPdef, mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hXdef, quad_conj_sym hPt, hPz]
  have hmain := pencil_sum_phi_quad 1 (1 + S) (1 + X) B Bt hB hBt _ _ hB₀ hBg hBt₀ hBtg K r₀ hK hKg
    (fun i => lt_of_lt_of_le ha'0 (hXeig i).1) (psiT Bψ) (psiT_nonneg hBψ0) (psiT_le_one hBψ0)
    (psiT_antitoneOn hBψ0) (psiT_monotoneOn hBψ0)
  have hSeig' : ∀ i, a' ≤ 1 + hS.eigenvalues i ∧ 1 + hS.eigenvalues i ≤ b' := fun i =>
    ⟨(min_le_left _ _).trans (h i).1, (h i).2.trans (le_max_left _ _)⟩
  have conv : ∀ {p : ℕ} (lam : Fin p → ℝ), (∀ i, a' ≤ 1 + lam i ∧ 1 + lam i ≤ b') →
      ∑ i, psiT Bψ (1 + lam i) = (∑ i, psiK (1 + lam i)) / Bψ := by
    intro p lam hl
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ =>
      psiT_eq (lt_of_lt_of_le ha'0 (hl i).1) (psiK_le ha'0 (hl i).1 (hl i).2)
  rw [conv _ hSeig', conv _ hXeig] at hmain
  rw [← hXYkl, klPart_eq_sum_psiK hS fun i => lt_of_lt_of_le ha (h i).1,
    klPart_eq_sum_psiK hXh fun i => lt_of_lt_of_le ha'0 (hXeig i).1]
  have h2 := (div_le_div_iff_of_pos_right hBψ0).1 (show _ ≤ _ from by
    have : (∑ i, psiK (1 + hS.eigenvalues i)) / Bψ - 2 * r₀ ≤ (∑ i, psiK (1 + hXh.eigenvalues i)) / Bψ := hmain
    calc (∑ i, psiK (1 + hS.eigenvalues i) - 2 * r₀ * Bψ) / Bψ
        = (∑ i, psiK (1 + hS.eigenvalues i)) / Bψ - 2 * r₀ := by field_simp
      _ ≤ _ := this)
  linarith

end CompressKL

/-! ### `P3RemlKL` from the paper's hypotheses -/

section P3

open GaussianLean.Skeleton

variable {q r : ℕ} {k : ℕ → ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **(K) for the REML contrast data derived** (`P3RemlKL`): under `AllHyp`, (K) at `η₀` for the full data in matrix
form (`P3LkKLMat`, `p3LkKLMat_of_paperHyps`) and (F1) on `𝒰ₙ × H` (through `P3AllMatches`) give
`𝒦ᴬₙ(u,η₀) = klPart(QSQᵀ) ≥ klPart S - r₀((min c₁ 1)⁻¹ + max C₁ 1) = 𝒦ₙ(u,η₀) - const` on `Uₙ`
(`klPart_compress_ge`, with the compressed representation `FinRep.contr` of `finContr_whitens`), hence
`𝒦ᴬₙ(u,η₀) ≥ c‖u‖² - C'`. -/
theorem p3RemlKL_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) : P3RemlKL M nobs hc.cov A hAinj := by
  intro calU U H H1 hAll
  have h0' := paperHyp0_of_p3 hc h0 hM
  have h0A := paperHyp0_contr hc.cov A hAinj h0'
  obtain ⟨c, C₀, hc0, hK⟩ := p3LkKLMat_of_paperHyps hc h0 hM hAM calU U H H1 hAll
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -⟩ := id hAll
  have hspec : F.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hAM.specLo_le n u η i), (hAM.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hU : ∀ᶠ n in atTop, U n ⊆ calU n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  have h0H : F.η₀ ∈ H := h0'.η₀_eq ▸ hP.η0_mem
  refine ⟨c, C₀ + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hc0, ?_⟩
  filter_upwards [hK, hspec, hU] with n hKn hspn hUn u hu
  have hfull := hKn u hu hc.cov.η₀ (h0'.η₀_eq ▸ h0H)
  have hu' : u.ofLp ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n} := by
    simpa using hUn hu
  have hS := symMat_isHermitian (F.Φ n) (F.r n u.ofLp F.η₀)
  have hcmp := klPart_compress_ge (hk n) hS
    (contrQ_mul_transpose hc.cov A hAinj h0'.whitens h0'.η₀_eq n) hc₁ fun i =>
      ⟨(hspn _ hu' _ h0H i).1, (hspn _ hu' _ h0H i).2⟩
  have e1 : hc.cov.klM n u.ofLp hc.cov.η₀ = klPart (symMat (F.Φ n) (F.r n u.ofLp F.η₀)) := by
    rw [hc.cov.klM_eq_klPart_symMat h0'.whitens h0'.η₀_eq, h0'.η₀_eq]
  have e2 : (contrCov hc.cov A hAinj).klM n u.ofLp hc.cov.η₀ =
      klPart (contrQ hc.cov A hAinj V n * symMat (F.Φ n) (F.r n u.ofLp F.η₀) *
        (contrQ hc.cov A hAinj V n)ᵀ) := by
    rw [show hc.cov.η₀ = (contrCov hc.cov A hAinj).η₀ from rfl,
      (contrCov hc.cov A hAinj).klM_eq_klPart_symMat h0A.whitens h0A.η₀_eq, ← h0A.η₀_eq]
    exact congrArg klPart (symMat_contr _ _ _)
  rw [e2]
  rw [e1] at hfull
  linarith

end P3

end MLEJets.Bridge
