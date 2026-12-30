import MLEJets.Bridge.P1CorVerifyAPaper
import MLEJets.Bridge.PdGramInf_58n
import GaussianLean.Eigenvalues.SubPencilSum
import GaussianLean.Eigenvalues.Ostrowski
import AsymptoticStats.ContrastTraces
import MLEJets.Bridge.ChristTwoSided_58d
import MLEJets.Bridge.LemPcSymbPaper_56a
import MLEJets.Bridge.GridUnif_58b
import GaussianLean.Tapers.NoiseComponents
import GaussianLean.Lattice.Bathtub
import GaussianLean.Lattice.LogEnvelopeIntegrals
import GaussianLean.Tapers.CloseRates
import GaussianLean.Traces.WaveCoords
import MLEJets.Bridge.NuisClauses_58a
import MLEJets.GridTaper.ClosedformBundleAllSharpCLT
import MLEJets.GridTaper.ClosedformBJLead
import MLEJets.GridTaper.ClosedformA1Ev_53z
set_option autoImplicit false
noncomputable section
namespace RvKA

section part1
open Finset Matrix Polynomial GaussianLean

/-! ## lem:lk-pencil -/

/-- `μ_1,…,μ_n` are the eigenvalues of `A₀⁻¹A_g`, with multiplicity. -/
def IsEig {n : ℕ} (A₀ Ag : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ) : Prop :=
  (A₀⁻¹ * Ag).charpoly = ∏ i, (X - C (mu i))

lemma isEig_of_diag {n : ℕ} {A₀ Ag B : Matrix (Fin n) (Fin n) ℝ} {mu : Fin n → ℝ} (hB : IsUnit B)
    (h0 : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu) : IsEig A₀ Ag mu := by
  have h1 : A₀ * (Bᵀ * B) = 1 := by
    have h2 : B * (A₀ * (Bᵀ * B)) = B * 1 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.one_mul, Matrix.mul_one]
    exact hB.mul_left_cancel h2
  rw [IsEig, Matrix.inv_eq_right_inv h1, Matrix.mul_assoc, charpoly_mul_comm, hg, charpoly_diagonal]

lemma eig_multiset {n : ℕ} {A₀ Ag : Matrix (Fin n) (Fin n) ℝ} {mu lam : Fin n → ℝ} (h : IsEig A₀ Ag mu) (h' : IsEig A₀ Ag lam) :
    Finset.univ.val.map mu = Finset.univ.val.map lam := by
  have h1 : ∀ f : Fin n → ℝ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := fun f => by
    have := roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
    rwa [Multiset.map_map] at this
  rw [← h1 mu, ← h1 lam, ← h, ← h']

lemma sum_eq_of_map {n : ℕ} {mu lam : Fin n → ℝ} (h : Finset.univ.val.map mu = Finset.univ.val.map lam) (φ : ℝ → ℝ) :
    ∑ i, φ (mu i) = ∑ i, φ (lam i) := by
  have := congrArg (fun s => (Multiset.map φ s).sum) h
  rwa [Multiset.map_map, Multiset.map_map] at this

lemma card_eq_of_map {n : ℕ} {mu lam : Fin n → ℝ} (h : Finset.univ.val.map mu = Finset.univ.val.map lam) (t : ℝ) :
    (univ.filter fun i => t ≤ mu i).card = (univ.filter fun i => t ≤ lam i).card := by
  have := sum_eq_of_map h fun x => if t ≤ x then (1 : ℝ) else 0
  simp only [Finset.sum_boole] at this
  exact_mod_cast this

lemma le_of_counts {n n' k : ℕ} {s : Fin n → ℝ} {s' : Fin n' → ℝ} (hs : Monotone s) (hs' : Monotone s')
    (hc : ∀ t, (univ.filter fun i => t ≤ s i).card ≤ (univ.filter fun i => t ≤ s' i).card + k)
    (i : Fin n) (j : Fin n') (hij : n' + k + i ≤ n + j) : s i ≤ s' j := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.Ici i).card ≤ (univ.filter fun l => s i ≤ s l).card :=
    card_le_card fun l hl => by simp only [mem_filter, mem_univ, true_and]; exact hs (Finset.mem_Ici.1 hl)
  have h2 : (univ.filter fun l => s i ≤ s' l).card ≤ (Finset.Ioi j).card := card_le_card fun l hl => by
    simp only [mem_filter, mem_univ, true_and] at hl
    refine Finset.mem_Ioi.2 (lt_of_not_ge fun h => ?_)
    linarith [hs' h]
  have h3 := hc (s i)
  rw [Fin.card_Ici] at h1
  rw [Fin.card_Ioi] at h2
  have := i.2; have := j.2
  omega

/-- **`lem:lk-pencil`** with ordered eigenvalues. (i), (iii) for `Ã₀ = A₀ + F₀`, `Ã_g = A_g + F_g`, `F₀`, `F_g` vanishing on a
common subspace of codimension at most `k`. -/
theorem lk_pencil_i {n k : ℕ} {A₀ Ag F₀ Fg : Matrix (Fin n) (Fin n) ℝ} (h₀ : A₀.PosDef) (hg : Ag.PosDef)
    (h₀' : (A₀ + F₀).PosDef) (hg' : (Ag + Fg).PosDef) (K : Submodule ℝ (Fin n → ℝ)) (hK : n ≤ Module.finrank ℝ K + k)
    (hK₀ : ∀ x ∈ K, F₀ *ᵥ x = 0) (hKg : ∀ x ∈ K, Fg *ᵥ x = 0) {mu mt : Fin n → ℝ} (hmu : IsEig A₀ Ag mu)
    (hmt : IsEig (A₀ + F₀) (Ag + Fg) mt) (mmu : Monotone mu) (mmt : Monotone mt) :
    (∀ i j : Fin n, (i : ℕ) + k = j → mt i ≤ mu j ∧ mu i ≤ mt j) ∧
    ∀ phi : ℝ → ℝ, (∀ x, 0 ≤ phi x) → (∀ x, phi x ≤ 1) → AntitoneOn phi (Set.Ioc 0 1) → MonotoneOn phi (Set.Ici 1) →
      ∑ i, phi (mu i) - 2 * k ≤ ∑ i, phi (mt i) := by
  obtain ⟨B, hB, b0, l, hl, b1⟩ := exists_simultaneous_diag _ _ h₀ hg
  obtain ⟨B', hB', b0', l', hl', b1'⟩ := exists_simultaneous_diag _ _ h₀' hg'
  have e := eig_multiset hmu (isEig_of_diag hB b0 b1)
  have e' := eig_multiset hmt (isEig_of_diag hB' b0' b1')
  have k0 : ∀ x ∈ K, (A₀ + F₀) *ᵥ x = A₀ *ᵥ x := fun x hx => by rw [add_mulVec, hK₀ x hx, add_zero]
  have kg : ∀ x ∈ K, (Ag + Fg) *ᵥ x = Ag *ᵥ x := fun x hx => by rw [add_mulVec, hKg x hx, add_zero]
  refine ⟨fun i j hij => ⟨le_of_counts (k := k) mmt mmu (fun t => ?_) i j (by omega), le_of_counts (k := k) mmu mmt (fun t => ?_) i j (by omega)⟩,
    fun phi p0 p1 pd pi => ?_⟩
  · rw [card_eq_of_map e, card_eq_of_map e']
    exact pencil_card_le_add _ _ _ _ B' B hB' hB l' l b0' b1' b0 b1 K k hK (fun x hx => (k0 x hx).symm) (fun x hx => (kg x hx).symm) t
  · rw [card_eq_of_map e, card_eq_of_map e']
    exact pencil_card_le_add _ _ _ _ B B' hB hB' l l' b0 b1 b0' b1' K k hK k0 kg t
  · rw [sum_eq_of_map e, sum_eq_of_map e']
    exact pencil_sum_phi _ _ _ _ B B' hB hB' l l' b0 b1 b0' b1' K k hK k0 kg hl' phi p0 p1 pd pi

/-- (ii), (iii) for principal submatrices. -/
theorem lk_pencil_ii {m m' : ℕ} (hm : m' ≤ m) {A₀ Ag : Matrix (Fin m) (Fin m) ℝ} (h₀ : A₀.PosDef) (hg : Ag.PosDef)
    {e : Fin m' → Fin m} (he : Function.Injective e) {mu : Fin m → ℝ} {mu' : Fin m' → ℝ} (hmu : IsEig A₀ Ag mu)
    (hmu' : IsEig (A₀.submatrix e e) (Ag.submatrix e e) mu') (mmu : Monotone mu) (mmu' : Monotone mu') :
    (∀ (i : Fin m') (j l : Fin m), (j : ℕ) = i → (l : ℕ) = i + (m - m') → mu j ≤ mu' i ∧ mu' i ≤ mu l) ∧
    ∀ phi : ℝ → ℝ, (∀ x, 0 ≤ phi x) → (∀ x, phi x ≤ 1) → AntitoneOn phi (Set.Ioc 0 1) → MonotoneOn phi (Set.Ici 1) →
      ∑ i, phi (mu i) - 2 * (m - m' : ℕ) ≤ ∑ i, phi (mu' i) := by
  have hsel : ∀ A : Matrix (Fin m) (Fin m) ℝ, selMatrix e * A * (selMatrix e)ᵀ = A.submatrix e e := fun A => by
    ext i j; simp [selMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  obtain ⟨B, hB, b0, l, hl, b1⟩ := exists_simultaneous_diag _ _ h₀ hg
  obtain ⟨B', hB', b0', l', hl', b1'⟩ := exists_simultaneous_diag _ _ (h₀.submatrix he) (hg.submatrix he)
  have ee := eig_multiset hmu (isEig_of_diag hB b0 b1)
  have ee' := eig_multiset hmu' (isEig_of_diag hB' b0' b1')
  have b0s : B' * (selMatrix e * A₀ * (selMatrix e)ᵀ) * B'ᵀ = 1 := by rw [hsel]; exact b0'
  have b1s : B' * (selMatrix e * Ag * (selMatrix e)ᵀ) * B'ᵀ = diagonal l' := by rw [hsel]; exact b1'
  have hc := fun t => subpencil_counts A₀ Ag B hB l b0 b1 e he B' hB' l' b0s b1s t
  refine ⟨fun i j j' hj hj' => ⟨le_of_counts (k := m - m') mmu mmu' (fun t => ?_) j i (by omega),
    le_of_counts (k := 0) mmu' mmu (fun t => ?_) i j' (by omega)⟩, fun phi p0 p1 pd pi => ?_⟩
  · rw [card_eq_of_map ee, card_eq_of_map ee']; exact (hc t).2
  · rw [card_eq_of_map ee, card_eq_of_map ee', add_zero]; exact (hc t).1
  · rw [sum_eq_of_map ee, sum_eq_of_map ee']
    exact subpencil_sum_phi hm A₀ Ag B hB l b0 b1 e he B' hB' l' b0s b1s hl' phi p0 p1 pd pi

/-! ## lem:far-affinity -/

open scoped Matrix.Norms.L2Operator in
lemma loewner_of_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i) {ε : ℝ}
    (h : ‖diagonal (fun i => (√(δ i))⁻¹) * A * diagonal (fun i => (√(δ i))⁻¹) - 1‖ ≤ ε) :
    ((1 + ε) • diagonal δ - A).PosSemidef ∧ (A - (1 - ε) • diagonal δ).PosSemidef := by
  set T := diagonal (fun i => (√(δ i))⁻¹) with hT
  set R := diagonal (fun i => √(δ i)) with hR
  have hAt : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian
  have hTt : Tᵀ = T := diagonal_transpose _
  have hRt : Rᵀ = R := diagonal_transpose _
  have hs := fun i => (Real.sqrt_pos.2 (hδ i)).ne'
  have hRT : R * T = 1 := by rw [hR, hT, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs i)
  have hTR : T * R = 1 := by rw [hR, hT, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hs i)
  have hRR : R * R = diagonal δ := by
    rw [hR, diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hδ i).le
  have hY : (T * A * T - 1)ᵀ = T * A * T - 1 := by
    rw [transpose_sub, transpose_mul, transpose_mul, hTt, hAt, transpose_one, Matrix.mul_assoc]
  obtain ⟨h1, h2⟩ := AsymptoticStats.Contrast.posSemidef_of_opNorm_le hY h
  have e : R * (T * A * T) * R = A := by
    calc _ = (R * T) * A * (T * R) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hRT, hTR, Matrix.one_mul, Matrix.mul_one]
  have key : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.PosSemidef → (R * M * R).PosSemidef := fun M hM => by
    have := hM.mul_mul_conjTranspose_same R
    rwa [conjTranspose_eq_transpose_of_trivial, hRt] at this
  have e2 : ∀ a : ℝ, R * (a • (1 : Matrix (Fin n) (Fin n) ℝ)) * R = a • diagonal δ := fun a => by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hRR]
  constructor
  · convert key _ h1 using 1
    first
      | (rw [show ε • (1 : Matrix (Fin n) (Fin n) ℝ) - (T * A * T - 1) = (1 + ε) • 1 - T * A * T by rw [add_smul, one_smul]; abel,
          Matrix.mul_sub, Matrix.sub_mul, e, e2])
      | (rw [show ε • (1 : Matrix (Fin n) (Fin n) ℝ) + (T * A * T - 1) = T * A * T - (1 - ε) • 1 by rw [sub_smul, one_smul]; abel,
          Matrix.mul_sub, Matrix.sub_mul, e, e2])
  · convert key _ h2 using 1
    first
      | (rw [show ε • (1 : Matrix (Fin n) (Fin n) ℝ) + (T * A * T - 1) = T * A * T - (1 - ε) • 1 by rw [sub_smul, one_smul]; abel,
          Matrix.mul_sub, Matrix.sub_mul, e, e2])
      | (rw [show ε • (1 : Matrix (Fin n) (Fin n) ℝ) - (T * A * T - 1) = (1 + ε) • 1 - T * A * T by rw [add_smul, one_smul]; abel,
          Matrix.mul_sub, Matrix.sub_mul, e, e2])

open scoped Matrix.Norms.L2Operator in
/-- **`lem:far-affinity`**, `Φ(A₁,A₂) = ½∑ᵢmin{ζ(log μᵢ),1}`; the paper's norm hypothesis. -/
theorem far_affinity {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) {d₁ d₂ : Fin n → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) {ε : ℝ} (hε : ε ≤ 1 / 3)
    (n₁ : ‖diagonal (fun i => (√(d₁ i))⁻¹) * A₁ * diagonal (fun i => (√(d₁ i))⁻¹) - 1‖ ≤ ε)
    (n₂ : ‖diagonal (fun i => (√(d₂ i))⁻¹) * A₂ * diagonal (fun i => (√(d₂ i))⁻¹) - 1‖ ≤ ε) {mu : Fin n → ℝ} (hmu : IsEig A₁ A₂ mu) :
    (1 / 4) * ∑ i, min (zeta (Real.log (d₂ i / d₁ i))) 1 - n * ε ^ 2 ≤ (1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1 := by
  have hε0 := (norm_nonneg _).trans n₁
  obtain ⟨B, hB, b0, l, hl, b1⟩ := exists_simultaneous_diag _ _ h₁ h₂
  have e := eig_multiset hmu (isEig_of_diag hB b0 b1)
  rw [sum_eq_of_map e fun x => min (zeta (Real.log x)) 1]
  obtain ⟨a1, a2⟩ := loewner_of_norm h₁ hd₁ n₁
  obtain ⟨a3, a4⟩ := loewner_of_norm h₂ hd₂ n₂
  refine le_trans ?_ (affinity_bound A₁ A₂ B hB l d₁ d₂ ε hε0 hε hd₁ hd₂ hl b0 b1 a1 a2 a3 a4)
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg ε)]

open scoped Matrix.Norms.L2Operator in
/-- The second display: `m = 2#𝒦`, the entries `κφ_g(k)` of `D_g` repeated for `U_k`, `V_k`; `x_k = log{φ_g(k)/φ_{f₀}(k)}`. -/
theorem far_affinity_X {K : Type*} [Fintype K] {n : ℕ} (idx : Fin n ≃ K × Fin 2) {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) {κ : ℝ} (hκ : 0 < κ) {φ₀ φg : K → ℝ} (h0 : ∀ k, 0 < φ₀ k) (hg : ∀ k, 0 < φg k) {ε : ℝ}
    (hε : ε ≤ 1 / 3)
    (n₁ : ‖diagonal (fun i => (√(κ * φ₀ (idx i).1))⁻¹) * A₁ * diagonal (fun i => (√(κ * φ₀ (idx i).1))⁻¹) - 1‖ ≤ ε)
    (n₂ : ‖diagonal (fun i => (√(κ * φg (idx i).1))⁻¹) * A₂ * diagonal (fun i => (√(κ * φg (idx i).1))⁻¹) - 1‖ ≤ ε)
    {mu : Fin n → ℝ} (hmu : IsEig A₁ A₂ mu) :
    (1 / 2) * ∑ k, min (zeta (Real.log (φg k / φ₀ k))) 1 - n * ε ^ 2 ≤ (1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1 := by
  have h := far_affinity h₁ h₂ (d₁ := fun i => κ * φ₀ (idx i).1) (d₂ := fun i => κ * φg (idx i).1)
    (fun i => mul_pos hκ (h0 _)) (fun i => mul_pos hκ (hg _)) hε n₁ n₂ hmu
  have e : ∑ i, min (zeta (Real.log (κ * φg (idx i).1 / (κ * φ₀ (idx i).1)))) 1 =
      2 * ∑ k, min (zeta (Real.log (φg k / φ₀ k))) 1 := by
    simp only [mul_div_mul_left _ _ hκ.ne']
    rw [Equiv.sum_comp idx fun p => min (zeta (Real.log (φg p.1 / φ₀ p.1))) 1, Fintype.sum_prod_type]
    simp [Finset.mul_sum, two_mul, Finset.sum_add_distrib]
  rw [e] at h
  linarith

/-! ## lem:lk-quad: the constants `c_ψ`, `C_ψ` -/

/-- `ψ(λ) = log(1+λ) - λ/(1+λ)`. -/
def psi (x : ℝ) : ℝ := Real.log (1 + x) - x / (1 + x)

theorem psi_sum_bounds {n : ℕ} {c C cψ Cψ : ℝ} (h : ∀ x ∈ Set.Icc (c - 1) (C - 1), cψ * x ^ 2 ≤ psi x ∧ psi x ≤ Cψ * x ^ 2)
    {l : Fin n → ℝ} (hl : ∀ i, 1 + l i ∈ Set.Icc c C) :
    cψ / 2 * ∑ i, l i ^ 2 ≤ (1 / 2) * ∑ i, psi (l i) ∧ (1 / 2) * ∑ i, psi (l i) ≤ Cψ / 2 * ∑ i, l i ^ 2 := by
  have h1 := fun i => h (l i) ⟨by linarith [(hl i).1], by linarith [(hl i).2]⟩
  have a := Finset.sum_le_sum fun i (_ : i ∈ univ) => (h1 i).1
  have b := Finset.sum_le_sum fun i (_ : i ∈ univ) => (h1 i).2
  rw [← Finset.mul_sum] at a b
  constructor <;> linarith
end part1

section part2
open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Taper MLEJets MLEJets.Bridge
open MLEJets.SecondR58d MLEJets.TraceR56g MLEJets.TrR57g
open scoped ENNReal InnerProductSpace

/-! ## lem:lk-quad: `c_ψ > 0` exists -/

theorem psi_const {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) : ∃ cψ Cψ : ℝ, 0 < cψ ∧ 0 < Cψ ∧ ∀ x ∈ Icc (c - 1) (C - 1),
    cψ * x ^ 2 ≤ Real.log (1 + x) - x / (1 + x) ∧ Real.log (1 + x) - x / (1 + x) ≤ Cψ * x ^ 2 := by
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨(C ^ 2 * (√c⁻¹ + 1) ^ 2)⁻¹, (c ^ 2 * C⁻¹)⁻¹, by positivity, by positivity, fun x hx => ?_⟩
  have h0 : 0 < 1 + x := by linarith [hx.1]
  have h := phi_inv_comparable (a := c) (b := C) (x := 1 + x) hc (by linarith [hx.1]) (by linarith [hx.2])
  have e : phi (1 + x)⁻¹ = Real.log (1 + x) - x / (1 + x) := by
    unfold phi; rw [Real.log_inv]; field_simp; ring
  rw [e, add_sub_cancel_left] at h
  refine ⟨le_trans (le_of_eq ?_) h.1, h.2.trans (le_of_eq ?_)⟩ <;> rw [div_eq_inv_mul]

variable {d q p : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## lem:fold -/

/-- `∇log f_h` from `∇f_h`. -/
lemma log_grad {F : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} {B : ℝ} (h0 : 0 < F ω) {D : (Fin d → ℝ) →L[ℝ] ℝ} (hD : HasFDerivAt F D ω)
    (hb : ‖D‖ ≤ B * F ω) : ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => Real.log (F y)) L ω ∧ ‖L‖ ≤ B := by
  refine ⟨_, hD.log h0.ne', ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_comm]
  exact hb

set_option maxHeartbeats 1000000 in
/-- **`lem:fold`(1)-(2) and the gradient of `log f_h`, for any single density**, constants depending on `c`, `C`, `s = 2β`. -/
theorem lem_fold_single {c C s : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : (d : ℝ) < s) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ f : (Fin d → ℝ) → ℝ, (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) → (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) →
      ∀ h, 0 < h → h ≤ 1 → ∀ ω : Fin d → ℝ,
      (C'⁻¹ * mEnv h s ω ≤ foldSum h f ω ∧ foldSum h f ω ≤ C' * mEnv h s ω) ∧
      (∀ ξ, C'⁻¹ * (1 + ‖ξ‖) ^ (-s) * foldSum h f ω ≤ foldSum h f (ω + ξ) ∧
        foldSum h f (ω + ξ) ≤ C' * (1 + ‖ξ‖) ^ s * foldSum h f ω) ∧
      (∀ (g : (Fin d → ℝ) → ℝ) (γ A : ℝ), 0 ≤ γ → 0 ≤ A → (∀ η, |g η| ≤ A * GaussianLean.wEnv γ η * f η) →
        FoldLe_56a h g ω (C' * A * mEnv h γ ω * foldSum h f ω) ∧
        ∀ g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ, (∀ η, HasFDerivAt g (g' η) η) →
          (∀ η, ‖g' η‖ ≤ A * (GaussianLean.wEnv γ η * GaussianLean.wEnv 1 η) * f η) →
          ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h g) D ω ∧ ‖D‖ ≤ C' * A * (mEnv h γ ω * mEnv h 1 ω) * foldSum h f ω) ∧
      ∀ (f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (A : ℝ), 1 ≤ A → (∀ η, HasFDerivAt f (f' η) η) →
        (∀ η, ‖f' η‖ ≤ A * GaussianLean.wEnv 1 η * f η) →
        ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => Real.log (foldSum h f y)) L ω ∧ ‖L‖ ≤ C' * A * mEnv h 1 ω := by
  obtain ⟨K, e₀, hK, he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := 0) (K := 0) hc hC hs le_rfl
  set K₁ := |foldOneConst C s d| with hK₁
  have hKa := le_abs_self (foldOneConst C s d)
  refine ⟨K + c⁻¹ + K₁ + (K₁ + 1) / c + 1, by positivity, fun f hlo hhi h hh hh1 ω => ?_⟩
  set C' := K + c⁻¹ + K₁ + (K₁ + 1) / c + 1
  have p1 : 0 < c⁻¹ := inv_pos.2 hc
  have p2 : 0 ≤ K₁ := abs_nonneg _
  have p3 : 0 < (K₁ + 1) / c := by positivity
  have hC' : 0 < C' := by positivity
  have hKC : K ≤ C' := by simp only [C']; linarith
  have hcC : c⁻¹ ≤ C' := by simp only [C']; linarith
  have hKC1 : K₁ ≤ C' := by simp only [C']; linarith
  have hKC2 : (K₁ + 1) / c ≤ C' := by simp only [C']; linarith
  clear_value C'
  have hpos : ∀ η, 0 < f η := fun η => (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hlo η)
  have hN : NearBase_56a f f c C s 0 0 h 0 := ⟨hh, hh1, le_rfl, by simp, hlo, hhi, hpos, fun η => by
    rw [div_self (hpos η).ne']; simp⟩
  obtain ⟨⟨r0, -, -⟩, hv, hg⟩ := hcore f f h 0 hN he₀.le ω
  have hm := fun t => mEnv_nonneg (d := d) h t ω
  have h1 := fold_one hc hlo hhi hs hh hh1
  refine ⟨⟨?_, ?_⟩, fun ξ => ?_, fun g γ A hγ hA hb => ⟨?_, fun g' hgd hgb => ?_⟩, fun f' A hA hfd hfb => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (hm s)) (h1 ω).1
    exact (inv_le_comm₀ hC' hc).2 hcC
  · refine (h1 ω).2.trans (mul_le_mul_of_nonneg_right ?_ (hm s)); linarith
  · have h2 := fold_one_shift hc hlo hhi hs hh hh1 ω ξ
    have hfo : 0 < foldOneConst C s d := by
      have h3 := (h1 0)
      have h4 : 0 < mEnv (d := d) h s 0 := Real.rpow_pos_of_pos (by linarith [Metric.infDist_nonneg (x := (0 : Fin d → ℝ)) (s := dualLattice h)]) _
      have h5 := (mul_pos hc h4).trans_le (h3.1.trans h3.2)
      exact pos_of_mul_pos_left h5 h4.le
    have q1 : C'⁻¹ ≤ c / foldOneConst C s d := by
      rw [inv_le_comm₀ hC' (by positivity), inv_div]
      have : foldOneConst C s d / c ≤ (K₁ + 1) / c := div_le_div_of_nonneg_right (by linarith) hc.le
      linarith
    have q2 : foldOneConst C s d / c ≤ C' := by
      have : foldOneConst C s d / c ≤ (K₁ + 1) / c := div_le_div_of_nonneg_right (by linarith) hc.le
      linarith
    have r1 : 0 ≤ (1 + ‖ξ‖) ^ (-s) := Real.rpow_nonneg (by positivity) _
    have r2 : 0 ≤ (1 + ‖ξ‖) ^ s := Real.rpow_nonneg (by positivity) _
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q1 r1) r0.le).trans h2.1,
      h2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q2 r2) r0.le)⟩
  · refine FoldLe_56a.mono (hv ℝ g 0 γ A (by norm_num) hγ hA fun η => by rw [pow_zero, mul_one]; exact hb η) ?_
    rw [pow_zero, mul_one]
    have := hm γ
    gcongr
  · obtain ⟨D, hD, hDb⟩ := hg g g' 0 γ A (by norm_num) hγ hA hgd (fun η => by rw [pow_zero, mul_one]; exact hb η)
      (fun η => by rw [pow_zero, mul_one]; exact hgb η)
    refine ⟨D, hD, hDb.trans ?_⟩
    rw [pow_zero, mul_one]
    have := mul_nonneg (hm γ) (hm 1)
    gcongr
  · obtain ⟨D, hD, hDb⟩ := hg f f' 0 0 A (by norm_num) le_rfl (by linarith) hfd (fun η => by
      rw [pow_zero, mul_one, wEnv_zero_56a, mul_one, abs_of_pos (hpos η)]; nlinarith [hpos η]) (fun η => by
      rw [pow_zero, mul_one, wEnv_zero_56a, one_mul]; exact hfb η)
    refine log_grad r0 hD (hDb.trans (mul_le_mul_of_nonneg_right ?_ r0.le))
    have h0 : mEnv (d := d) h 0 ω = 1 := by simp [mEnv]
    rw [pow_zero, mul_one, h0, one_mul]
    have := hm 1
    gcongr

set_option maxHeartbeats 1000000 in
/-- **`lem:fold`, under Assumptions A–B**, uniformly in `θ ∈ Θ'`, `h ≤ 1`, on all of `ℝ^d`; (3): the score symbols. -/
theorem lem_fold_AB {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ θ ∈ Θ', ∀ h, 0 < h → h ≤ 1 → ∀ ω : Fin d → ℝ,
      (C'⁻¹ * mEnv h (2 * β) ω ≤ foldSum h (f θ) ω ∧ foldSum h (f θ) ω ≤ C' * mEnv h (2 * β) ω) ∧
      (∀ ξ, C'⁻¹ * (1 + ‖ξ‖) ^ (-(2 * β)) * foldSum h (f θ) ω ≤ foldSum h (f θ) (ω + ξ) ∧
        foldSum h (f θ) (ω + ξ) ≤ C' * (1 + ‖ξ‖) ^ (2 * β) * foldSum h (f θ) ω) ∧
      (∀ (g : (Fin d → ℝ) → ℝ) (γ A : ℝ), 0 ≤ γ → 0 ≤ A → (∀ η, |g η| ≤ A * GaussianLean.wEnv γ η * f θ η) →
        FoldLe_56a h g ω (C' * A * mEnv h γ ω * foldSum h (f θ) ω) ∧
        ∀ g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ, (∀ η, HasFDerivAt g (g' η) η) →
          (∀ η, ‖g' η‖ ≤ A * (GaussianLean.wEnv γ η * GaussianLean.wEnv 1 η) * f θ η) →
          ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h g) D ω ∧ ‖D‖ ≤ C' * A * (mEnv h γ ω * mEnv h 1 ω) * foldSum h (f θ) ω) ∧
      (∀ j, |foldSum h (dJ_58d f θ j) ω / foldSum h (f θ) ω| ≤ C' * mEnv h (γ j) ω ∧
        ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => foldSum h (dJ_58d f θ j) y / foldSum h (f θ) y) L ω ∧
          ‖L‖ ≤ C' * (mEnv h (γ j) ω * mEnv h 1 ω)) ∧
      ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => Real.log (foldSum h (f θ) y)) L ω ∧ ‖L‖ ≤ C' * mEnv h 1 ω := by
  rcases Θ'.eq_empty_or_nonempty with rfl | ⟨θ₁, hθ₁⟩
  · exact ⟨1, one_pos, fun θ hθ => absurd hθ (Set.notMem_empty θ)⟩
  have hCC := H.C_pos hθ₁
  have hc := H.c_pos
  have hs0 : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans H.decay.le
  have hc1 : 0 < c * (√(d : ℝ) + 1) ^ (-(2 * β)) := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨K, hK, h1⟩ := lem_fold_single (d := d) hc1 hCC.le H.decay
  obtain ⟨K₂, hK₂, h2⟩ := pc_symb_a_56a H
  set C' := K + K₂ + K₂ * K₂
  have hC' : 0 < C' := by positivity
  have a1 : K ≤ C' := by simp only [C']; nlinarith [mul_pos hK₂ hK₂]
  have a2 : K₂ ≤ C' := by simp only [C']; nlinarith [mul_pos hK₂ hK₂]
  have a3 : K₂ + K₂ * K₂ ≤ C' := by simp only [C']; linarith
  refine ⟨C', hC', fun θ hθ h hh hh1 ω => ?_⟩
  have hsup := sup_bounds_56a hc hCC.le hs0 (H.bounds θ hθ)
  obtain ⟨⟨b1, b2⟩, b3, b4, -⟩ := h1 (f θ) (fun η => (hsup η).1) (fun η => (hsup η).2) h hh hh1 ω
  obtain ⟨⟨r0, -, -⟩, s1, -, s2, D₀, hD₀, hD₀b⟩ := h2 θ hθ θ hθ h hh hh1 ω
  have hm := fun t => mEnv_nonneg (d := d) h t ω
  have hinv : C'⁻¹ ≤ K⁻¹ := inv_anti₀ hK a1
  clear_value C'
  refine ⟨⟨?_, ?_⟩, fun ξ => ⟨?_, ?_⟩, fun g γ A hγ hA hb => ⟨?_, fun g' hgd hgb => ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hinv (hm _)).trans b1
  · exact b2.trans (mul_le_mul_of_nonneg_right a1 (hm _))
  · refine le_trans ?_ (b3 ξ).1; gcongr
  · refine (b3 ξ).2.trans ?_; gcongr
  · refine FoldLe_56a.mono (b4 g γ A hγ hA hb).1 ?_
    have := hm γ; gcongr
  · obtain ⟨D, hD, hDb⟩ := (b4 g γ A hγ hA hb).2 g' hgd hgb
    refine ⟨D, hD, hDb.trans ?_⟩
    have := mul_nonneg (hm γ) (hm 1); gcongr
  · have h3 : |foldSum h (dJ_58d f θ j) ω| ≤ K₂ * mEnv h (γ j) ω * foldSum h (f θ) ω := (s1 j).2
    rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]
    refine h3.trans ?_
    have := hm (γ j); gcongr
  · have h3 : |foldSum h (dJ_58d f θ j) ω| ≤ K₂ * mEnv h (γ j) ω * foldSum h (f θ) ω := (s1 j).2
    obtain ⟨D, hD, hDb⟩ := s2 j
    have hD' : HasFDerivAt (foldSum h (dJ_58d f θ j)) D ω := hD
    obtain ⟨-, q1, q2⟩ := quotient_deriv_bound (a := K₂ * mEnv h (γ j) ω) (b := mEnv h 1 ω) (b' := K₂ * mEnv h 1 ω) hD' hD₀ r0
      (mul_nonneg hK₂.le (hm (γ j))) h3 (hDb.trans (le_of_eq (by ring))) hD₀b
    refine ⟨_, q1, q2.trans ?_⟩
    have hw := mul_nonneg (hm (γ j)) (hm 1)
    calc _ = (K₂ + K₂ * K₂) * (mEnv h (γ j) ω * mEnv h 1 ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a3 hw
  · refine log_grad r0 hD₀ (hD₀b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a2 (hm 1)) r0.le))

/-! ## lem:foldS -/

/-- **`lem:foldS`**: `N_h` as in the lemma (`NhS_56a`); `M = w_γΛ_h^k`, `k ≤ 2`, `γ ≥ 0` (the list of the paper, as `w_aw_b = w_{a+b}`),
`M^h = m_γL̄_h^k`; and the gradient version. -/
theorem lem_foldS {L : Partials19b.Jet p → (Fin d → ℝ) → ℝ} {x₀ : Partials19b.Jet p} {U : Set (Partials19b.Jet p)}
    (hE : Partials19b.AssE L x₀ U) {Nh : ℝ → Set (Partials19b.Jet p)} {εh : ℝ → ℝ} {C : ℝ} (hN : NhS_56a L x₀ U Nh εh C) :
    ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x ∈ Nh h, ∀ (g : (Fin d → ℝ) → ℝ) (k : ℕ) (γ A : ℝ),
      k ≤ 2 → 0 ≤ γ → 0 ≤ A → (∀ η, |g η| ≤ A * (GaussianLean.wEnv γ η * lamH h η ^ k) * Real.exp (L x η)) → ∀ ω : Fin d → ℝ,
      FoldLe_56a h g ω (C' * A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) * foldSum h (fun η => Real.exp (L x₀ η)) ω) ∧
      ∀ g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ, (∀ η, HasFDerivAt g (g' η) η) →
        (∀ η, ‖g' η‖ ≤ A * (GaussianLean.wEnv γ η * lamH h η ^ k * GaussianLean.wEnv 1 η) * Real.exp (L x η)) →
        ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (foldSum h g) D ω ∧
          ‖D‖ ≤ C' * A * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * mEnv h 1 ω) * foldSum h (fun η => Real.exp (L x₀ η)) ω := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb⟩ := Partials19b.assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  obtain ⟨K, e₀, hK, he₀, hcore⟩ := fold_core_56a (d := d) (C₀ := C) (K := C * C) hc₁ hC₁.le hs
    (mul_nonneg hN.C_nonneg hN.C_nonneg)
  obtain ⟨h₀, hh₀, hh₀1, hsmall⟩ := hN.small he₀
  refine ⟨K, h₀, hK, hh₀, hh₀1, fun h hh hle x hx g k γ A hk hγ hA hg ω => ?_⟩
  obtain ⟨-, hv, hgr⟩ := hcore _ _ h _ (hN.near hb hh (hle.trans hh₀1) hx) (hsmall h hh hle) ω
  have hg1 : ∀ η, |g η| ≤ A * GaussianLean.wEnv γ η * lamH h η ^ k * Real.exp (L x η) := fun η =>
    (hg η).trans (le_of_eq (by ring))
  exact ⟨hv ℝ g k γ A hk hγ hA hg1, fun g' hgd hgb => hgr g g' k γ A hk hγ hA hgd hg1 fun η =>
    (hgb η).trans (le_of_eq (by ring))⟩

/-! ## lem:intS on `C_h`, Euclidean norm (`L̄_h = Λ_h` on `C_h`) -/

lemma norm_le_of_mem_Ch {h : ℝ} (hh : 0 < h) {ω : E} (hω : ω ∈ Ch h) : ‖ω‖ ≤ √d * π / h := by
  have h0 : 0 ≤ π / h := by positivity
  rw [EuclideanSpace.norm_eq, mul_div_assoc]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hω i) 2)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0]

theorem lem_intS (hd : 1 ≤ d) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h, 0 < h → h ≤ 1 → c * (h ^ d)⁻¹ ≤ ∫ ω in (Ch h : Set E), lamE h ω ^ 2 ∧
      ∫ ω in (Ch h : Set E), lamE h ω ^ 2 ≤ C * (h ^ d)⁻¹) ∧
    Tendsto (fun h : ℝ => h ^ d * ∫ ω in (Ch h : Set E), lamE h ω ^ 2 * ((1 + ‖ω‖)⁻¹) ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    (∀ ρ : ℝ, Tendsto (fun h : ℝ => h ^ d * ∫ ω in Metric.closedBall (0 : E) ρ, lamE h ω ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∃ C₀ : ℝ, ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h \ Chd h δ : Set E), lamE h ω ≤ C₀ := by
  have hfr : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hπ := Real.pi_pos
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hout : ∀ h, 0 < h → (Ch h : Set E) ⊆ Metric.closedBall 0 (√d * π / h) := fun h hh ω hω => by
    rw [mem_closedBall_zero_iff]; exact norm_le_of_mem_Ch hh hω
  refine ⟨?_, ?_, fun ρ => ?_, ?_⟩
  · have hv : 0 < (volume : Measure E).real (Metric.closedBall 0 1) :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' (measure_closedBall_lt_top).ne
    refine ⟨(volume : Measure E).real (Metric.closedBall 0 1) * π ^ d, |intSConst (volume : Measure E) (√d * π)| + 1, by positivity,
      by positivity, fun h hh hh1 => ?_⟩
    have h1 := intS_one (volume : Measure E) (by rw [hfr]; exact hd) hπ hh hh1 (measurableSet_Ch h) (fun ω hω i => by
      rw [mem_closedBall_zero_iff] at hω
      exact (PiLp.norm_apply_le ω i).trans hω) (hout h hh)
    rw [hfr] at h1
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (intSConst (volume : Measure E) (√d * π))]) (by positivity))⟩
  · have h2 := intS_two (volume : Measure E) (by rw [hfr]; exact hd) (R₀ := √d * π) (by positivity) (fun h => Ch h)
      measurableSet_Ch hout
    simpa only [hfr, inv_pow] using h2
  · exact intS_ball (volume : Measure E) measure_closedBall_lt_top hd
  · refine ⟨1 + Real.log (2 + √d * π), fun δ hδ hδ1 h hh hh1 ω hω => ?_⟩
    have h1 := norm_le_of_mem_Ch hh hω.1
    obtain ⟨i, hi⟩ : ∃ i, (1 - δ) * π / h < |ω i| := by
      by_contra hcon; push Not at hcon; exact hω.2 hcon
    have h2 : π / 2 / h ≤ ‖ω‖ := by
      refine le_trans ?_ (hi.le.trans (PiLp.norm_apply_le ω i))
      gcongr; nlinarith
    rw [div_le_iff₀ hh] at h2
    rw [le_div_iff₀ hh] at h1
    have h3 : 1 ≤ h * (1 + ‖ω‖) := by nlinarith [Real.pi_gt_three]
    have h4 : h * (1 + ‖ω‖) ≤ 2 + √d * π := by nlinarith
    unfold lamE
    rw [abs_of_nonneg (Real.log_nonneg h3)]
    have := Real.log_le_log (by linarith) h4
    linarith

/-! ## lem:christoffel for `Π(ω,ω)` -/

theorem christoffel_AB {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D) (hbd : volume (frontier D) = 0) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ ∈ Θ', ∀ h, 0 < h → h ≤ 1 → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
      (∀ k, h • (Poisson.zE (m k) : E) ∈ D) → ∀ ω, diagPi_56g h m (f θ) ω ≤ C₀) ∧
    ∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ θ ∈ Θ', ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
      (∀ k, h • (Poisson.zE (m k) : E) ∈ D) → ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ →
      diagPi_56g h m (f θ) ω ≤ (1 + ε) * (volume.real D / (2 * π) ^ d) := by
  rcases Θ'.eq_empty_or_nonempty with rfl | ⟨θ₁, hθ₁⟩
  · exact ⟨⟨0, le_rfl, fun θ hθ => absurd hθ (Set.notMem_empty θ)⟩, fun ε _ => ⟨0, 1, one_pos, le_rfl, fun θ hθ => absurd hθ (Set.notMem_empty θ)⟩⟩
  have hC := H.C_pos hθ₁
  have e : ∀ x : Fin d → ℝ, ‖(WithLp.toLp 2 x : E)‖ = Partials19b.eNorm x := fun x => by
    simp [Partials19b.eNorm, Partials19b.nsq, EuclideanSpace.norm_eq]
  obtain ⟨CF, Cg, hW⟩ := lem_pc_facts_fold_57g (d := d) (C := C) (A := √d * C) H.c_pos H.decay (by positivity)
  have hG : ∀ θ ∈ Θ', GridWeight_57g CF (2 * β) Cg fun h => foldE (d := d) h (f θ) := fun θ hθ => by
    refine hW (f θ) (fderiv ℝ (f θ)) (H.c1 θ hθ).1.continuous.measurable (H.even θ hθ) (fun η => ?_) (fun η => ?_)
      (fun η => ((H.c1 θ hθ).1.differentiable one_ne_zero η).hasFDerivAt) fun η => ?_
    · rw [e]; exact (H.bounds θ hθ η).1
    · rw [e]; exact (H.bounds θ hθ η).2
    · rw [e]
      refine (Partials19b.norm_fderiv_le_sqrt_mul_gradNorm ((H.c1 θ hθ).1.differentiable one_ne_zero η)).trans ?_
      have := H.b2 θ hθ η
      rw [Partials19b.wEnv, Real.rpow_neg_one] at this
      rw [mul_assoc, mul_assoc, ← mul_assoc C]
      exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
  obtain ⟨-, ⟨C₀, hC₀, h1⟩, h2⟩ := lem_pc_facts_paper_57g hD hD0 hbd CF (2 * β) Cg
  have hdg : ∀ θ ∈ Θ', ∀ h, 0 < h → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), diagPi_56g h m (f θ) = diagG_57g h m (foldE h (f θ)) :=
    fun θ hθ h hh n m => diag_eq_58d hh (gridSymb_58d H hθ hh) fun ω => pos_58d H hθ ω
  refine ⟨⟨C₀, hC₀, fun θ hθ h hh hh1 n m hm hmD ω => ?_⟩, fun ε hε => ?_⟩
  · rw [hdg θ hθ h hh]; exact ((h1 _ (hG θ hθ) h hh hh1 n m hm hmD).1 ω).2.2
  · obtain ⟨ρ₀, h₀, hh₀, hh₀1, h3⟩ := h2 ε hε
    refine ⟨ρ₀, h₀, hh₀, hh₀1, fun θ hθ h hh hle n m hm hmD ω hω hρ => ?_⟩
    rw [hdg θ hθ h hh]; exact h3 _ (hG θ hθ) h hh hle n m hm hmD ω hω hρ

/-- `g_h = F_h + c_h`, `c_h ≥ 0` (e.g. `σ_ε²(h/2π)^d`), is in the class of the lemma, with the same constants. -/
theorem gridWeight_add {CF M Cg : ℝ} (hCF : 1 ≤ CF) (hM : 0 ≤ M) {F : ℝ → E → ℝ} (hF : GridWeight_57g CF M Cg F) (c : ℝ → ℝ)
    (hc : ∀ h, 0 ≤ c h) : GridWeight_57g CF M Cg fun h ω => F h ω + c h := by
  have h1 := Christoffel.christoffel_grid_add_const (F := F) hCF hM hF.pos hF.measurable (fun h hh hh1 ω ζ => by
    have := hF.ratio h hh hh1 (ω - ζ) ζ; rwa [sub_add_cancel] at this) hF.grad c hc
  refine ⟨h1.2.1, h1.1, fun h hh ω => by simp only [hF.even h hh ω], fun h hh q ω => by simp only [hF.periodic h hh q ω], fun h hh hh1 ω ξ => ?_, h1.2.2.2⟩
  have := h1.2.2.1 h hh hh1 (ω + ξ) ξ
  rwa [add_sub_cancel_right] at this

/-! ## lem:tv-noise, second sentence -/

theorem tv_noise_power (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {K1 : Set E} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : (E → ℂ) →ₗ[ℂ] H) {χ : E → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hQ : Function.support χ ⊆ cube a L) (hK : Function.support χ ⊆ K1) {f : E → ℝ} {cf β : ℝ} (hcf : 0 < cf) (hβ : 0 < β)
    (hf : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) (S : Finset (Fin d → ℤ)) (pn : (Fin d → ℤ) → ℝ) {cc : ℝ} (hcc : 0 < cc)
    (hlow : ∀ k ∈ S, cc * f (lat L k) ≤ pn k ^ 2) (σ : ℝ) {C1 M : ℝ} (hC1 : 0 ≤ C1) (hM : 0 < M) :
    (∀ h : ℝ, 0 < h → 1 ≤ M⁻¹ * (h ^ (-(d : ℝ))) ^ (1 / (2 * β)) →
      (∀ g : E → ℂ, MemLp g 2 → Function.support g ⊆ K1 → ‖A g‖ ^ 2 ≤ C1 * h ^ (d : ℝ) * ∫ x, ‖g x‖ ^ 2) →
      (∀ k ∈ S, ‖lat L k‖ ≤ M⁻¹ * (h ^ (-(d : ℝ))) ^ (1 / (2 * β))) → ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, c k • (((σ / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x))‖ ^ 2 ≤
        (L ^ d * B ^ 2 / cc * (C1 / cf * 2 ^ (2 * β))) * σ ^ 2 * M ^ (-(2 * β)) * ∑ k ∈ S, ‖c k‖ ^ 2) ∧
    (∀ n : ℝ, 0 < n → 1 ≤ M⁻¹ * n ^ (1 / (2 * β)) →
      (∀ g : E → ℂ, MemLp g 2 → Function.support g ⊆ K1 → ‖A g‖ ^ 2 ≤ C1 / n * ∫ x, ‖g x‖ ^ 2) →
      (∀ k ∈ S, ‖lat L k‖ ≤ M⁻¹ * n ^ (1 / (2 * β))) → ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, c k • (((σ / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x))‖ ^ 2 ≤
        (L ^ d * B ^ 2 / cc * (C1 / cf * 2 ^ (2 * β))) * σ ^ 2 * M ^ (-(2 * β)) * ∑ k ∈ S, ‖c k‖ ^ 2) := by
  have key : ∀ κ K' : ℝ, 0 ≤ κ → 1 ≤ K' → (∀ g : E → ℂ, MemLp g 2 → Function.support g ⊆ K1 → ‖A g‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2) →
      (∀ k ∈ S, ‖lat L k‖ ≤ K') → κ * (1 + K') ^ (2 * β) ≤ C1 * 2 ^ (2 * β) * M ^ (-(2 * β)) → ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, c k • (((σ / pn k : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x))‖ ^ 2 ≤
        (L ^ d * B ^ 2 / cc * (C1 / cf * 2 ^ (2 * β))) * σ ^ 2 * M ^ (-(2 * β)) * ∑ k ∈ S, ‖c k‖ ^ 2 := fun κ K' hκ hK' hW hk hb c => by
    have hp : 0 < (1 + K') ^ (2 * β) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := tv_noise a hL A hκ hW hc hB hQ hK S pn f (fmin := cf * (1 + K') ^ (-(2 * β))) hcc
      (mul_pos hcf (Real.rpow_pos_of_pos (by linarith) _)) hlow (fun k hkS => le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hk k hkS]) (by linarith)) hcf.le) (hf _)) σ c
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [Real.rpow_neg (by linarith)]
    have e1 : L ^ d * B ^ 2 / cc * σ ^ 2 * κ / (cf * ((1 + K') ^ (2 * β))⁻¹) =
        L ^ d * B ^ 2 / cc * σ ^ 2 / cf * (κ * (1 + K') ^ (2 * β)) := by field_simp
    have e2 : L ^ d * B ^ 2 / cc * (C1 / cf * 2 ^ (2 * β)) * σ ^ 2 * M ^ (-(2 * β)) =
        L ^ d * B ^ 2 / cc * σ ^ 2 / cf * (C1 * 2 ^ (2 * β) * M ^ (-(2 * β))) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  exact ⟨fun h hh hK' hW hk => key _ _ (by positivity) hK' hW hk (tv_noise_power_h hβ hM hh hC1 hK'),
    fun n hn hK' hW hk => key _ _ (by positivity) hK' hW hk (tv_noise_power_n hβ hM hn hC1 hK')⟩

/-! ## gd-lem:bathtub: the centred ball of volume `m/c₀` exists -/

theorem bathtub_ball (hd : 1 ≤ d) (v : ℝ≥0∞) (hv : v ≠ ∞) : ∃ r : ℝ, 0 ≤ r ∧ volume (Metric.ball (0 : E) r) = v := by
  have hfr : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have h1 : volume (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have h2 : volume (Metric.ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  set b := (v / volume (Metric.ball (0 : E) 1)).toReal
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hr : 0 ≤ b ^ (1 / (d : ℝ)) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨b ^ (1 / (d : ℝ)), hr, ?_⟩
  rw [Measure.addHaar_ball _ _ hr, hfr, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hd0,
    Real.rpow_one, ENNReal.ofReal_toReal (ENNReal.div_ne_top hv h1), ENNReal.div_mul_cancel h1 h2]
end part2

section part3
open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.WeightedL2 MLEJets MLEJets.TV57b
open scoped ENNReal InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## gd-lem:taperc(3) for every `𝒦`, finite or infinite -/

open Classical in
theorem taperc_three_inf {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f) (hii : SlowVar f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (hsupp : Function.support χ ⊆ cube a L) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ K : Set (Fin d → ℤ), (∀ n ∈ K, ρ ≤ ‖lat L n‖) →
      ∃! G : lp (fun _ : K => ℂ) 2 →L[ℂ] lp (fun _ : K => ℂ) 2,
        (∀ p p' : K, ⟪lp.single 2 p (1 : ℂ), G (lp.single 2 p' (1 : ℂ))⟫_ℂ = gramT f χ (lat L p) (lat L p')) ∧
        ‖G‖ ≤ L ^ d * (⨆ x, χ x ^ 2) / (∫ x, χ x ^ 2) + η := by
  intro η hη
  have hbdd : BddAbove (range fun x => χ x ^ 2) := by
    obtain ⟨C, hC⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
    refine ⟨C ^ 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := hC x
    rw [Real.norm_eq_abs] at h1
    show χ x ^ 2 ≤ C ^ 2
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  set S2 := ⨆ x, χ x ^ 2
  have hS2 : 0 ≤ S2 := Real.iSup_nonneg fun _ => sq_nonneg _
  have hB1 : ∀ x, |χ x| ≤ √S2 := fun x => Real.abs_le_sqrt (le_ciSup hbdd x)
  obtain ⟨ρ, h⟩ := gram_op_asymp hf hii hχ hne a hL hsupp η hη
  have hI : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  set B := L ^ d * S2 / (∫ x, χ x ^ 2) + η with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨ρ, fun K hK => ?_⟩
  have hinn := fun p p' : K => WaveCoords.inner_nrmz_qVec hf hfi hχ (lat L (p : Fin d → ℤ)) (lat L p')
  set v : K → Lp ℂ 2 (wμ volume f) := fun p => ModelClose.nrmz ℂ (qVec f χ (lat L (p : Fin d → ℤ)))
  have hmain := RvJ.gram_op v hB0 fun F x => ?_
  · simpa only [v, hinn] using hmain
  · -- Bessel from the quadratic form
    set c : (Fin d → ℤ) → ℂ := fun n => if hn : n ∈ K then ⟪v ⟨n, hn⟩, x⟫_ℂ else 0
    have hc : ∀ p : K, c p = ⟪v p, x⟫_ℂ := fun p => by simp only [c, p.2, dite_true, Subtype.coe_eta]
    set S : Finset (Fin d → ℤ) := F.map (Function.Embedding.subtype _)
    have hS : ∀ n ∈ S, ρ ≤ ‖lat L n‖ := fun n hn => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hn; exact hK _ p.2
    have h1 := h S hS (√S2) hB1 c
    rw [Real.sq_sqrt hS2, ← hB] at h1
    simp only [S, Finset.sum_map, Function.Embedding.coe_subtype, hc] at h1
    set T := ∑ p ∈ F, ‖⟪v p, x⟫_ℂ‖ ^ 2 with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set y := ∑ p ∈ F, ⟪v p, x⟫_ℂ • v p with hy
    have e1 : ⟪y, y⟫_ℂ = ∑ p ∈ F, ∑ p' ∈ F, (starRingEnd ℂ) ⟪v p, x⟫_ℂ * ⟪v p', x⟫_ℂ * gramT f χ (lat L p) (lat L p') := by
      rw [hy, sum_inner]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [inner_smul_right, hinn]; ring
    rw [← e1, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖y‖ ^ 2 ≤ B * T := by simpa using h1
    have e2 : ⟪y, x⟫_ℂ = (T : ℂ) := by
      rw [hy, sum_inner, hT]; push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h3 : T ≤ ‖y‖ * ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) y x
      rwa [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0] at this
    rcases hT0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      calc T * T ≤ (‖y‖ * ‖x‖) * (‖y‖ * ‖x‖) := mul_self_le_mul_self hT0 h3
        _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ (B * T) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = _ := by ring

/-! ## lem:taper(1), (2) second claim, uniformly over (i)-(iv) (hence over `f_{θ,h}`, `θ ∈ Θ'`) -/

theorem taper_one_two_unif {β Cf c0 CI Cg δ : ℝ} (hβ : 0 ≤ β) (hc0 : 0 < c0) {χ : E → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (R' : ℝ) (hR' : 0 ≤ R') :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ F : ℝ → E → ℝ,
      (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) → ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ρ ≤ ‖k‖ →
      |Nk (F h) h χ k - (2 * π) ^ d * (∫ x, χ x ^ 2) * F h k| ≤ η * ((2 * π) ^ d * (∫ x, χ x ^ 2) * F h k) ∧
      ∀ l ∈ Chd h δ, ‖k - l‖ ≤ R' →
        ‖Pkl (F h) h χ k l / ((Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) : ℝ) : ℂ) - chat χ (k - l) / chat χ 0‖ ≤ η := by
  intro η hη
  refine unif_of_family_58b (GridCls_58b β Cf c0 CI Cg) (fun h G ρ => ∀ k ∈ Chd h δ, ρ ≤ ‖k‖ →
      |Nk G h χ k - (2 * π) ^ d * (∫ x, χ x ^ 2) * G k| ≤ η * ((2 * π) ^ d * (∫ x, χ x ^ 2) * G k) ∧
      ∀ l ∈ Chd h δ, ‖k - l‖ ≤ R' →
        ‖Pkl G h χ k l / ((Real.sqrt (Nk G h χ k * Nk G h χ l) : ℝ) : ℂ) - chat χ (k - l) / chat χ 0‖ ≤ η)
    (fun h G ρ ρ' h1 h2 k hk hkρ => h2 k hk (h1.trans hkρ)) fun F hF => ?_
  have hCg : 0 ≤ Cg := by
    have h3 := (norm_nonneg _).trans ((hF 1 one_pos le_rfl).grad 0)
    have h4 : 0 < (1 + distH 1 (0 : E))⁻¹ := inv_pos.2 (by linarith [distH_nonneg 1 (0 : E)])
    by_contra h5
    linarith [mul_neg_of_neg_of_pos (not_le.1 h5) h4]
  set F' : ℝ → E → ℝ := fun h => if h ≤ 1 then F h else fun _ => 1
  have hF'1 : ∀ h, h ≤ 1 → F' h = F h := fun h h3 => ite_eq_left h3
  have hF' : GridHyp F' β Cf c0 CI :=
    ⟨hβ, fun h h3 h4 => by rw [hF'1 h h4]; exact (hF h h3 h4).ratio, hc0,
      fun h h3 h4 => by rw [hF'1 h h4]; exact (hF h h3 h4).lower, fun h h3 h4 => by rw [hF'1 h h4]; exact (hF h h3 h4).intC⟩
  have hG' : GridGrad F' Cg := by
    refine ⟨fun h h3 => ?_, fun h h3 ω => ?_⟩
    · by_cases h4 : h ≤ 1
      · rw [hF'1 h h4]; exact (hF h h3 h4).diff
      · simp only [F', h4, ite_false]; exact differentiable_const _
    · by_cases h4 : h ≤ 1
      · rw [hF'1 h h4]; exact (hF h h3 h4).grad ω
      · have h5 : 0 ≤ Cg * (1 + distH h ω)⁻¹ := mul_nonneg hCg (inv_nonneg.2 (by linarith [distH_nonneg h ω]))
        simp only [F', h4, ite_false, Real.log_one]
        simpa using h5
  obtain ⟨ρ, h0, hh0, h⟩ := taper_one_grad hF' hG' hχ hne hδ hδ1 η hη
  obtain ⟨ρ', h0', hh0', h'⟩ := taper_two_second hF' hG' hχ hne hδ hδ1 R' hR' η hη
  refine ⟨max ρ ρ', min 1 (min h0 h0'), by positivity, fun t ht hle k hk hkρ => ?_⟩
  have t1 : t ≤ 1 := hle.trans (min_le_left _ _)
  have a1 := h t ht (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) k hk ((le_max_left _ _).trans hkρ)
  have a2 := fun l hl => h' t ht (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) k hk l hl ((le_max_right _ _).trans hkρ)
  rw [hF'1 t t1] at a1 a2
  exact ⟨a1, a2⟩

/-! ## lem:remlfin for symbols, `σ(S) = ‖SΠ‖` -/

section reml
open GaussianLean.L2Compression MLEJets.Bridge Matrix
open scoped Matrix.Norms.L2Operator
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}

/-- `‖ΠSΠ‖ ≤ σ(S)`. -/
lemma norm_comp_le_sigma (hφ : L2Ortho ν φ) {g : X → ℝ} (hg : ∀ i, MemLp (fun x => g x * φ i x) 2 ν) {B : ℝ} (hB : 0 ≤ B)
    (h : SigLe_58a ν φ g B) : ‖l2Mat ν φ g‖ ≤ B := by
  have hlin : ∀ c : Fin k → ℝ, MemLp (fun x => g x * lin φ c x) 2 ν := fun c => by
    have : (fun x => g x * lin φ c x) = fun x => ∑ i, c i * (g x * φ i x) := by
      funext x; simp only [lin, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; exact memLp_finsetSum _ fun i _ => (hg i).const_mul (c i)
  refine (Matrix.l2_opNorm_def _).trans_le (ContinuousLinearMap.opNorm_le_bound _ hB fun c => ?_)
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : ∀ l, ((toEuclideanCLM (𝕜 := ℝ) (l2Mat ν φ g)) c) l = ∫ x, (g x * lin φ c.ofLp x) * φ l x ∂ν := fun l => by
    show (l2Mat ν φ g *ᵥ c.ofLp) l = _
    have hi : ∀ i, Integrable (fun x => c.ofLp i * (g x * (φ l x * φ i x))) ν := fun i => by
      have := ((hφ.memLp l).integrable_mul (hg i)).const_mul (c.ofLp i)
      refine this.congr (Eventually.of_forall fun x => ?_)
      show c.ofLp i * (φ l x * (g x * φ i x)) = _; ring
    simp only [mulVec, dotProduct, l2Mat, of_apply]
    rw [show (fun x => g x * lin φ c.ofLp x * φ l x) = fun x => ∑ i, c.ofLp i * (g x * (φ l x * φ i x)) by
      funext x; simp only [lin, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring,
      integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_comm]
  have h1 := bessel hφ (hlin c.ofLp)
  calc ‖(toEuclideanCLM (𝕜 := ℝ) (l2Mat ν φ g)) c‖ ^ 2 = ∑ l, (∫ x, (g x * lin φ c.ofLp x) * φ l x ∂ν) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun l _ => by rw [e l, Real.norm_eq_abs, sq_abs]
    _ ≤ ∫ x, (g x * lin φ c.ofLp x) ^ 2 ∂ν := h1
    _ ≤ B ^ 2 * ∑ i, c.ofLp i ^ 2 := h c.ofLp
    _ = (B * ‖c‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **`lem:remlfin`**: `V = span(φ)`, `R` the matrix in the basis `φ` of the projection onto `V_A ⊆ V`, codimension `tr(1-R) ≤ r₀`. -/
theorem lem_remlfin (hφ : L2Ortho ν φ) {R : Matrix (Fin k) (Fin k) ℝ} (hR : R * R = R) (hRt : Rᵀ = R) {r₀ : ℝ}
    (hr : (1 - R).trace ≤ r₀) {S S' : X → ℝ} (hS : ∀ i, MemLp (fun x => S x * φ i x) 2 ν) (hS' : ∀ i, MemLp (fun x => S' x * φ i x) 2 ν)
    {σ σ' : ℝ} (h0 : 0 ≤ σ) (h0' : 0 ≤ σ') (h : SigLe_58a ν φ S σ) (h' : SigLe_58a ν φ S' σ') :
    |(l2Mat ν φ S * l2Mat ν φ S').trace - (R * l2Mat ν φ S * R * l2Mat ν φ S').trace| ≤ 2 * r₀ * σ * σ' ∧
    (l2Mat ν φ S * l2Mat ν φ S).trace - 2 * r₀ * σ ^ 2 ≤ (R * l2Mat ν φ S * R * l2Mat ν φ S).trace := by
  have n1 := norm_comp_le_sigma hφ hS h0 h
  have n2 := norm_comp_le_sigma hφ hS' h0' h'
  have ht : 0 ≤ (1 - R).trace := by
    have e : (1 - R) = (1 - R)ᵀ * (1 - R) := by
      rw [transpose_sub, transpose_one, hRt, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hR, Matrix.one_mul, sub_self, sub_zero]
    rw [e, trace]
    exact Finset.sum_nonneg fun i _ => by
      simp only [diag_apply, Matrix.mul_apply, transpose_apply]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have key : ∀ {D D' : Matrix (Fin k) (Fin k) ℝ} {s s' : ℝ}, ‖D‖ ≤ s → ‖D'‖ ≤ s' → 0 ≤ s → 0 ≤ s' →
      |(D * D').trace - (R * D * R * D').trace| ≤ 2 * r₀ * s * s' := fun {D D' s s'} a b c c' => by
    refine (AsymptoticStats.Contrast.abs_trace_sub_proj_le hR hRt).trans ?_
    have h1 : ‖D‖ * ‖D'‖ ≤ s * s' := mul_le_mul a b (norm_nonneg _) c
    calc 2 * (‖D‖ * ‖D'‖) * (1 - R).trace ≤ 2 * (s * s') * r₀ :=
          mul_le_mul (by linarith) hr ht (by positivity)
      _ = _ := by ring
  refine ⟨key n1 n2 h0 h0', ?_⟩
  have := (abs_le.1 (key n1 n1 h0 h0)).2
  linarith [this, show 2 * r₀ * σ * σ = 2 * r₀ * σ ^ 2 by ring]
end reml
end part3

section part4
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The expansion of every `b_j`. -/
lemma b_expansion (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) :
    ∃ δ > 0, ∃ C, ∀ ω : Freq d, 1 ≤ ‖ω‖ → |D.b j ω - 1 * jetTerm (e j) (2 * β + γ j) ω| ≤ C * ‖ω‖ ^ (-(2 * β + γ j + δ)) := by
  classical
  obtain ⟨T, C, hTd, hTl, hexp⟩ := M.basis.expansion
  obtain ⟨E, hE0, hE⟩ := e_bound M
  have hgR : ∀ k, γ k < γR := fun k => (M.gamma_le k).trans_lt M.gammaR
  obtain ⟨δ, hδ, hδR, hδk⟩ : ∃ δ > 0, δ ≤ γR - γ j ∧ ∀ k, j < k → δ ≤ γ k - γ j := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun k => if j < k then min (γR - γ j) (γ k - γ j) else γR - γ j), ?_, ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro k _
      split_ifs with hk
      · exact lt_min (sub_pos.2 (hgR j)) (sub_pos.2 (M.gamma_mono hk))
      · exact sub_pos.2 (hgR j)
    · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (by simp)
    · intro k hk
      exact (Finset.inf'_le _ (Finset.mem_univ k)).trans (by simp [hk])
  refine ⟨δ, hδ, |C| + ∑ k, |T j k| * E, fun ω hω => ?_⟩
  have h0 : 0 < ‖ω‖ := by linarith
  have hp : 0 ≤ ‖ω‖ ^ (-(2 * β + γ j + δ)) := Real.rpow_nonneg h0.le _
  have h1 : |D.b j ω - ∑ k, T j k * jetTerm (e k) (2 * β + γ k) ω| ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j + δ)) := by
    have := hexp j 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simp only [CharP.cast_eq_zero, sub_zero] at this
    exact this.trans (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hω (by linarith)) (Real.rpow_nonneg h0.le _) (abs_nonneg _))
  have h2 : |∑ k, T j k * jetTerm (e k) (2 * β + γ k) ω - 1 * jetTerm (e j) (2 * β + γ j) ω| ≤ (∑ k, |T j k| * E) * ‖ω‖ ^ (-(2 * β + γ j + δ)) := by
    have e1 : 1 * jetTerm (e j) (2 * β + γ j) ω = ∑ k, if k = j then jetTerm (e j) (2 * β + γ j) ω else 0 := by simp
    rw [e1, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rcases lt_trichotomy k j with hk | hk | hk
    · rw [hTl k j hk, ite_eq_right hk.ne]; simp
    · subst hk; rw [hTd, ite_eq_left rfl, one_mul, sub_self, abs_zero]; positivity
    · rw [ite_eq_right hk.ne', sub_zero, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_jetTerm_le (hE k) hω).trans (mul_le_mul_of_nonneg_left ?_ hE0)) (abs_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hω (by linarith [hδk k hk])
  calc _ ≤ |D.b j ω - ∑ k, T j k * jetTerm (e k) (2 * β + γ k) ω| + |∑ k, T j k * jetTerm (e k) (2 * β + γ k) ω - 1 * jetTerm (e j) (2 * β + γ j) ω| := abs_sub_le _ _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

/-- `h^{-s}g(v/h) → c·jet(v)`. -/
lemma jet_scale {g : Freq d → ℝ} {e' : Freq d → ℝ} {c s δ C : ℝ} (hδ : 0 < δ)
    (hg : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω - c * jetTerm e' s ω| ≤ C * ‖ω‖ ^ (-(s + δ))) {h : ℕ → ℝ} (hh : ∀ N, 0 < h N)
    (h0 : Tendsto h atTop (𝓝 0)) {v : Freq d} (hv : v ≠ 0) :
    Tendsto (fun N => h N ^ (-s) * g ((h N)⁻¹ • v)) atTop (𝓝 (c * jetTerm e' s v)) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn : ∀ N, ‖(h N)⁻¹ • v‖ = (h N)⁻¹ * ‖v‖ := fun N => by rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hh N)).le]
  have hp : ∀ (N : ℕ) (r : ℝ), ((h N)⁻¹ * ‖v‖) ^ (-r) = h N ^ r * ‖v‖ ^ (-r) := fun N r => by
    rw [Real.mul_rpow (inv_pos.2 (hh N)).le hv0.le, Real.inv_rpow (hh N).le, Real.rpow_neg (hh N).le, inv_inv]
  have hj : ∀ N, h N ^ (-s) * jetTerm e' s ((h N)⁻¹ • v) = jetTerm e' s v := fun N => by
    have h1 : ‖(h N)⁻¹ • v‖⁻¹ • ((h N)⁻¹ • v) = ‖v‖⁻¹ • v := by
      rw [hn, smul_smul, mul_inv, inv_inv]; congr 1; field_simp [(hh N).ne']
    unfold jetTerm
    rw [h1, hn, hp]
    have h2 : h N ^ (-s) * h N ^ s = 1 := by rw [← Real.rpow_add (hh N)]; simp
    linear_combination (e' (‖v‖⁻¹ • v) * ‖v‖ ^ (-s)) * h2
  have hlim : Tendsto (fun N => |C| * ‖v‖ ^ (-(s + δ)) * h N ^ δ) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.comp h0).const_mul (|C| * ‖v‖ ^ (-(s + δ)))
    simpa [Real.zero_rpow hδ.ne'] using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [h0.eventually (gt_mem_nhds hv0)] with N hN
  have h1 : 1 ≤ ‖(h N)⁻¹ • v‖ := by rw [hn, inv_mul_eq_div, le_div_iff₀ (hh N)]; linarith
  have h2 := hg _ h1
  rw [hn, hp] at h2
  have e1 : h N ^ (-s) * g ((h N)⁻¹ • v) - c * jetTerm e' s v = h N ^ (-s) * (g ((h N)⁻¹ • v) - c * jetTerm e' s ((h N)⁻¹ • v)) := by
    rw [← hj N]; ring
  have hs : 0 < h N ^ (-s) := Real.rpow_pos_of_pos (hh N) _
  rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
  calc _ ≤ h N ^ (-s) * (|C| * (h N ^ (s + δ) * ‖v‖ ^ (-(s + δ)))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (Real.rpow_nonneg (hh N).le _) (Real.rpow_nonneg hv0.le _)))) hs.le
    _ = |C| * ‖v‖ ^ (-(s + δ)) * (h N ^ (-s) * h N ^ (s + δ)) := by ring
    _ = _ := by rw [← Real.rpow_add (hh N)]; ring_nf

lemma zE_latticePt (a : ℝ) (q : Fin d → ℤ) : a • (zE q : Freq d) = latticePt d a q := by
  ext i; simp [zE, zvec]

/-- Folding at `u/h`. -/
lemma fold_scale {g : Freq d → ℝ} {e' : Freq d → ℝ} {c s δ C B : ℝ} (hδ : 0 < δ) (hs : (d : ℝ) < s)
    (hg : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω - c * jetTerm e' s ω| ≤ C * ‖ω‖ ^ (-(s + δ)))
    (hB : ∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (-s)) {h : ℕ → ℝ} (hh : ∀ N, 0 < h N) (h0 : Tendsto h atTop (𝓝 0))
    {u : Freq d} (hu : u ≠ 0) (huπ : ‖u‖ ≤ π) :
    Tendsto (fun N => h N ^ (-s) * foldE (h N) g ((h N)⁻¹ • u)) atTop (𝓝 (c * (jetTerm e' s u + Microergodic.aliasSum e' s u))) := by
  classical
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg _).trans (hB 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  set P : (Fin d → ℤ) → Freq d := fun q => latticePt d (2 * π) q
  have hP0 : P 0 = 0 := by ext i; simp [P]
  have hne : ∀ q, u + P q ≠ 0 := fun q => by
    by_cases hq : q = 0
    · rw [hq, hP0, add_zero]; exact hu
    · exact norm_pos_iff.1 (Microergodic.norm_add_latticePt_pos huπ hq)
  have harg : ∀ N q, (h N)⁻¹ • u + (2 * π / h N) • (zE q : Freq d) = (h N)⁻¹ • (u + P q) := fun N q => by
    rw [smul_add, show P q = (2 * π) • (zE q : Freq d) from (zE_latticePt _ _).symm, smul_smul, div_eq_inv_mul]
  set b : (Fin d → ℤ) → ℝ := fun q => B * ((if q = 0 then ‖u‖ ^ (-s) else 0) + (1 / 2 : ℝ) ^ (-s) * ‖P q‖ ^ (-s))
  have hb : Summable b := by
    refine Summable.mul_left _ (Summable.add ?_ ((summable_lattice_rpow_all (d := d) Real.two_pi_pos (by linarith)).mul_left _))
    exact (hasSum_ite_eq 0 _).summable
  have hbd : ∀ N q, ‖h N ^ (-s) * g ((h N)⁻¹ • (u + P q))‖ ≤ b q := fun N q => by
    have hv := norm_pos_iff.2 (hne q)
    have h1 := hB ((h N)⁻¹ • (u + P q))
    have h2 : (1 + ‖(h N)⁻¹ • (u + P q)‖) ^ (-s) ≤ h N ^ s * ‖u + P q‖ ^ (-s) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hh N)).le]
      have h3 : 0 < (h N)⁻¹ * ‖u + P q‖ := mul_pos (inv_pos.2 (hh N)) hv
      refine (Real.rpow_le_rpow_of_nonpos h3 (by linarith) (by linarith)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (inv_pos.2 (hh N)).le hv.le, Real.inv_rpow (hh N).le, Real.rpow_neg (hh N).le, inv_inv]
    have hsN : 0 < h N ^ (-s) := Real.rpow_pos_of_pos (hh N) _
    have h4 : h N ^ (-s) * h N ^ s = 1 := by rw [← Real.rpow_add (hh N)]; simp
    have h5 : ‖u + P q‖ ^ (-s) ≤ (if q = 0 then ‖u‖ ^ (-s) else 0) + (1 / 2 : ℝ) ^ (-s) * ‖P q‖ ^ (-s) := by
      by_cases hq : q = 0
      · rw [ite_eq_left hq, hq, hP0, add_zero]
        have : 0 ≤ (1 / 2 : ℝ) ^ (-s) * ‖(0 : Freq d)‖ ^ (-s) := by positivity
        linarith
      · rw [ite_eq_right hq, zero_add, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
        refine Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (lt_of_lt_of_le Real.two_pi_pos (Microergodic.two_pi_le_norm_latticePt hq))) ?_ (by linarith)
        have := Microergodic.half_norm_le_norm_add huπ hq
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsN]
    calc _ ≤ h N ^ (-s) * (B * (h N ^ s * ‖u + P q‖ ^ (-s))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hB0)) hsN.le
      _ = B * ‖u + P q‖ ^ (-s) := by linear_combination (B * ‖u + P q‖ ^ (-s)) * h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hB0
  have hlim : ∀ q, Tendsto (fun N => h N ^ (-s) * g ((h N)⁻¹ • (u + P q))) atTop (𝓝 (c * jetTerm e' s (u + P q))) :=
    fun q => jet_scale hδ hg hh h0 (hne q)
  have hT := tendsto_tsum_of_dominated_convergence hb hlim (Eventually.of_forall fun N q => hbd N q)
  have hsl : Summable fun q => c * jetTerm e' s (u + P q) := Summable.of_norm_bounded hb fun q =>
    le_of_tendsto (hlim q).norm (Eventually.of_forall fun N => hbd N q)
  have e1 : ∑' q, c * jetTerm e' s (u + P q) = c * (jetTerm e' s u + Microergodic.aliasSum e' s u) := by
    have h1 := (hsl.sum_add_tsum_subtype_compl {0}).symm
    rw [Finset.sum_singleton, hP0, add_zero] at h1
    rw [h1, mul_add, Microergodic.aliasSum, ← tsum_mul_left]
    congr 1
    exact (Equiv.subtypeEquivRight (fun q => by simp)).tsum_eq
      (fun p : {p : Fin d → ℤ // p ≠ 0} => c * (e' (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) * ‖u + latticePt d (2 * π) p‖ ^ (-s)))
  rw [e1] at hT
  refine hT.congr fun N => ?_
  rw [MLEJets.ClosedformA2W.foldE, ← tsum_mul_left]
  exact tsum_congr fun q => by rw [harg]

/-- The score symbol at `u/h`. -/
lemma sym_scale (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) {u : Freq d} (hu : u ≠ 0) (huc : ‖u‖ ≤ D.c * π) :
    Tendsto (fun N => D.h N ^ (-γ j) * whSym D f j N ((D.h N)⁻¹ • u)) atTop (𝓝 (PhiG e β γ j u / μ 0)) := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have huπ : ‖u‖ ≤ π := huc.trans (mul_le_of_le_one_left Real.pi_pos.le M.design.c_lt_one.le)
  have hβ := M.two_beta
  obtain ⟨δ, hδ, C, hC⟩ := b_expansion M j
  obtain ⟨B, hB⟩ := bk_decay M j
  obtain ⟨δ', hδ', C', hC'⟩ := f_expansion M
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  have h1 := fold_scale hδ (by linarith [M.gamma_nonneg j]) hC hB M.design.h_pos M.design.h_tendsto hu huπ
  have h2 := fold_scale hδ' hβ hC' (fun x => by rw [abs_of_pos (M.density.pos x)]; exact (hf x).2) M.design.h_pos M.design.h_tendsto hu huπ
  have hpos : 0 < jetTerm (e 0) (2 * β) u + Microergodic.aliasSum (e 0) (2 * β) u := by
    have a1 : 0 < jetTerm (e 0) (2 * β) u := mul_pos (M.basis.e0_pos _ (MLEJets.ClosedformA2W.normalize_sphere hu)) (Real.rpow_pos_of_pos hu0 _)
    have a2 := Microergodic.aliasSum_nonneg (fun y hy => (M.basis.e0_pos y hy).le) (2 * β) huπ
    linarith
  have hμ := M.density.mu0_pos
  have h3 := h1.div h2 (mul_pos hμ hpos).ne'
  have e1 : 1 * (jetTerm (e j) (2 * β + γ j) u + Microergodic.aliasSum (e j) (2 * β + γ j) u) / (μ 0 * (jetTerm (e 0) (2 * β) u + Microergodic.aliasSum (e 0) (2 * β) u)) =
      PhiG e β γ j u / μ 0 := by
    have p1 : ‖u‖ ^ (2 * β + γ j) * ‖u‖ ^ (-(2 * β + γ j)) = 1 := by rw [← Real.rpow_add hu0]; simp
    have p2 : ‖u‖ ^ (2 * β) * ‖u‖ ^ (-(2 * β)) = 1 := by rw [← Real.rpow_add hu0]; simp
    have p3 : ‖u‖ ^ (-γ j) * ‖u‖ ^ (2 * β + γ j) = ‖u‖ ^ (2 * β) := by rw [← Real.rpow_add hu0]; ring_nf
    have hw : 0 < ‖u‖ ^ (2 * β) := Real.rpow_pos_of_pos hu0 _
    have d0 : e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * Microergodic.aliasSum (e 0) (2 * β) u = ‖u‖ ^ (2 * β) * (jetTerm (e 0) (2 * β) u + Microergodic.aliasSum (e 0) (2 * β) u) := by
      unfold jetTerm; linear_combination (-(e 0 (‖u‖⁻¹ • u))) * p2
    have dj : e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * Microergodic.aliasSum (e j) (2 * β + γ j) u =
        ‖u‖ ^ (2 * β + γ j) * (jetTerm (e j) (2 * β + γ j) u + Microergodic.aliasSum (e j) (2 * β + γ j) u) := by
      unfold jetTerm; linear_combination (-(e j (‖u‖⁻¹ • u))) * p1
    rw [PhiG, gDir, d0, dj, mul_div_assoc', ← mul_assoc, p3, mul_div_mul_left _ _ hw.ne']
    field_simp
  rw [e1] at h3
  refine h3.congr fun N => ?_
  have hh := M.design.h_pos N
  have p4 : D.h N ^ (-(2 * β + γ j)) = D.h N ^ (-γ j) * D.h N ^ (-(2 * β)) := by rw [← Real.rpow_add hh]; ring_nf
  have p5 : D.h N ^ (-(2 * β)) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  show (D.h N ^ (-(2 * β + γ j)) * MLEJets.ClosedformA2W.foldE (D.h N) (D.b j) ((D.h N)⁻¹ • u)) /
    (D.h N ^ (-(2 * β)) * MLEJets.ClosedformA2W.foldE (D.h N) f ((D.h N)⁻¹ • u)) = _
  rw [whSym, p4, mul_right_comm, mul_comm (D.h N ^ (-(2 * β))) (MLEJets.ClosedformA2W.foldE (D.h N) f _), mul_div_mul_right _ _ p5, mul_div_assoc]

lemma measurable_whSym (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (N : ℕ) : Measurable (whSym D f j N) := by
  have h : ∀ g : Freq d → ℝ, Measurable g → Measurable (foldE (D.h N) g) := fun g hg => by
    have e1 : foldE (D.h N) g = fun ω => foldSum (D.h N) (fun y => g (WithLp.toLp 2 y)) (WithLp.ofLp ω) := by
      funext ω; exact foldE_toLp (D.h N) g (WithLp.ofLp ω)
    rw [e1]
    exact (measurable_foldSum (hg.comp (WithLp.measurable_toLp _ _)) _).comp (WithLp.measurable_ofLp _ _)
  exact (h _ (M.basis.meas j)).div (h _ M.density.meas)

/-- The ball part of the Whittle matrix. -/
def ballMat (D : GridDesign d J) (f : Freq d → ℝ) (N : ℕ) (i k : Fin (J + 1)) : ℝ :=
  ∫ ω in closedBall (0 : Freq d) (D.c * π / D.h N), whSym D f i N ω * whSym D f k N ω

set_option maxHeartbeats 1000000 in
lemma ball_scaled (M : GridModelPaper D f μ e β γ γR) (i k : Fin (J + 1)) (hik : γ i + γ k < d) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - (γ i + γ k)) * ballMat D f N i k) atTop
      (𝓝 ((μ 0 ^ 2)⁻¹ * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG e β γ i u * PhiG e β γ k u)) := by
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hr := M.gcHyp.r_pos
  obtain ⟨Ki, hKi⟩ := whSym_abs_bound M i
  obtain ⟨Kk, hKk⟩ := whSym_abs_bound M k
  set G : ℕ → Freq d → ℝ := fun N u => (D.h N ^ (-γ i) * whSym D f i N ((D.h N)⁻¹ • u)) * (D.h N ^ (-γ k) * whSym D f k N ((D.h N)⁻¹ • u))
  have hcv : ∀ N, D.h N ^ ((d : ℝ) - (γ i + γ k)) * ballMat D f N i k = ∫ u in closedBall (0 : Freq d) (D.c * π), G N u := fun N => by
    have hh := M.design.h_pos N
    have h1 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
      (fun w => whSym D f i N w * whSym D f k N w) (closedBall (0 : Freq d) (D.c * π)) (inv_pos.2 hh)
    rw [smul_closedBall _ _ hr.le, smul_zero, hfin, Real.norm_of_nonneg (inv_pos.2 hh).le, inv_mul_eq_div, smul_eq_mul] at h1
    have h2 : ∫ u in closedBall (0 : Freq d) (D.c * π), G N u = D.h N ^ (-γ i) * D.h N ^ (-γ k) *
        ∫ u in closedBall (0 : Freq d) (D.c * π), whSym D f i N ((D.h N)⁻¹ • u) * whSym D f k N ((D.h N)⁻¹ • u) := by
      rw [← integral_const_mul]; congr 1; funext u; simp only [G]; ring
    rw [h2, h1, ballMat, ← mul_assoc]
    congr 1
    rw [inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_add hh, ← Real.rpow_add hh]; ring_nf
  simp only [hcv]
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |Ki| * |Kk| * ‖u‖ ^ (-(γ i + γ k))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun N => Measurable.aestronglyMeasurable ?_
    exact (((measurable_whSym M i N).comp (measurable_const_smul _)).const_mul _).mul (((measurable_whSym M k N).comp (measurable_const_smul _)).const_mul _)
  · filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (ae_ne_zero_freq M.d_pos)] with u hu hu0
    have hh := M.design.h_pos N
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hmem : (D.h N)⁻¹ • u ∈ whCell (D.h N) := closedBall_subset_whCell (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ((mem_closedBall_zero_iff.1 hu).trans ?_) hh.le
      exact mul_le_of_le_one_left Real.pi_pos.le M.design.c_lt_one.le)
    have key : ∀ (l : Fin (J + 1)) (K : ℝ), (∀ N, D.h N ≤ 1 → ∀ ω ∈ whCell (D.h N), |whSym D f l N ω| ≤ K * (1 + ‖ω‖) ^ (-γ l)) →
        |D.h N ^ (-γ l) * whSym D f l N ((D.h N)⁻¹ • u)| ≤ |K| * ‖u‖ ^ (-γ l) := fun l K hK => by
      have h1 := hK N hN _ hmem
      have hl := M.gamma_nonneg l
      have h2 : (1 + ‖(D.h N)⁻¹ • u‖) ^ (-γ l) ≤ D.h N ^ γ l * ‖u‖ ^ (-γ l) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le]
        refine (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hh) hun) (by linarith) (by linarith)).trans (le_of_eq ?_)
        rw [Real.mul_rpow (inv_pos.2 hh).le hun.le, Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv]
      have h3 : 0 < D.h N ^ (-γ l) := Real.rpow_pos_of_pos hh _
      have h4 : D.h N ^ (-γ l) * D.h N ^ γ l = 1 := by rw [← Real.rpow_add hh]; simp
      rw [abs_mul, abs_of_pos h3]
      calc _ ≤ D.h N ^ (-γ l) * (|K| * (D.h N ^ γ l * ‖u‖ ^ (-γ l))) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) h3.le
            exact mul_le_mul (le_abs_self _) h2 (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
        _ = _ := by linear_combination (|K| * ‖u‖ ^ (-γ l)) * h4
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (key i Ki hKi) (key k Kk hKk) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [neg_add, Real.rpow_add hun]; ring
  · have h1 : IntegrableOn (fun u : Freq d => |Ki| * |Kk| * ‖u‖ ^ (-(γ i + γ k))) (ball 0 (D.c * π + 1)) volume :=
      integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact M.d_pos) (C := |Ki| * |Kk|) (α := γ i + γ k) (by rw [hfin]; exact hik)
        (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)])
        ((measurable_norm.pow_const _).const_mul _).aestronglyMeasurable
    exact h1.mono_set (closedBall_subset_ball (by linarith))
  · filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (ae_ne_zero_freq M.d_pos)] with u hu hu0
    have h1 := (sym_scale M i hu0 (mem_closedBall_zero_iff.1 hu)).mul (sym_scale M k hu0 (mem_closedBall_zero_iff.1 hu))
    have e1 : PhiG e β γ i u / μ 0 * (PhiG e β γ k u / μ 0) = (μ 0 ^ 2)⁻¹ * (PhiG e β γ i u * PhiG e β γ k u) := by
      have := M.density.mu0_pos.ne'; field_simp
    rw [← e1]; exact h1

/-! ### The matrices -/

section matrices
open Matrix
variable {n : ℕ}

lemma quad_cauchy {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (j : Fin n) (y : Fin n → ℝ) :
    y j ^ 2 ≤ G⁻¹ j j * (y ⬝ᵥ G *ᵥ y) := by
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hG.isHermitian
  have ht : 0 < G⁻¹ j j := hG.inv.diag_pos
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  set t := G⁻¹ j j
  set z := G⁻¹ *ᵥ Pi.single j 1 with hz
  have h1 : G *ᵥ z = Pi.single j 1 := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 : z j = t := by rw [hz, mulVec_single_one]; rfl
  have hsymm : ∀ a b : Fin n → ℝ, a ⬝ᵥ G *ᵥ b = b ⬝ᵥ G *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGt, dotProduct_comm]
  set v := y - (y j / t) • z
  have hv : 0 ≤ v ⬝ᵥ G *ᵥ v := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg v
  have e1 : v ⬝ᵥ G *ᵥ v = y ⬝ᵥ G *ᵥ y - y j ^ 2 / t := by
    have a1 : y ⬝ᵥ G *ᵥ z = y j := by rw [h1]; simp
    have a2 : z ⬝ᵥ G *ᵥ z = t := by rw [h1]; simp [h2]
    simp only [v, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm z y, a1, a2]
    field_simp; ring
  rw [e1, sub_nonneg, div_le_iff₀ ht] at hv
  linarith

/-- `M ≥ aG` gives `(M⁻¹)_jj ≤ a⁻¹(G⁻¹)_jj`. -/
lemma inv_diag_le {G M : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hMt : Mᵀ = M) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ M *ᵥ x) : M.PosDef ∧ ∀ j, M⁻¹ j j ≤ a⁻¹ * G⁻¹ j j := by
  have hM : M.PosDef := PosDef.of_dotProduct_mulVec_pos (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hMt]) fun x hx => by
    have h1 : 0 < x ⬝ᵥ G *ᵥ x := by simpa using hG.dotProduct_mulVec_pos hx
    simpa using (mul_pos ha h1).trans_le (h x)
  refine ⟨hM, fun j => ?_⟩
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM.det_pos.ne'
  set y := M⁻¹ *ᵥ Pi.single j 1 with hy
  have h1 : M *ᵥ y = Pi.single j 1 := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h2 : y j = M⁻¹ j j := by rw [hy, mulVec_single_one]; rfl
  have h3 : y ⬝ᵥ M *ᵥ y = M⁻¹ j j := by rw [h1]; simp [h2]
  have ht : 0 < M⁻¹ j j := hM.inv.diag_pos
  have hg : 0 < G⁻¹ j j := hG.inv.diag_pos
  have h4 := quad_cauchy hG j y
  have h5 : y ⬝ᵥ G *ᵥ y ≤ a⁻¹ * M⁻¹ j j := by
    rw [← h3, ← div_eq_inv_mul, le_div_iff₀ ha, mul_comm]; exact h y
  rw [h2] at h4
  have h6 : M⁻¹ j j * M⁻¹ j j ≤ M⁻¹ j j * (a⁻¹ * G⁻¹ j j) := by
    calc _ = M⁻¹ j j ^ 2 := by ring
      _ ≤ G⁻¹ j j * (a⁻¹ * M⁻¹ j j) := h4.trans (mul_le_mul_of_nonneg_left h5 hg.le)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 ht

lemma quad_entry (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ k, x i * A i k * x k := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Entrywise convergence gives a uniform lower bound of the quadratic form. -/
lemma quad_lower_ev {P : ℕ → Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (hP : ∀ i k, Tendsto (fun N => P N i k) atTop (𝓝 (G i k))) {a : ℝ} (ha : a < 1) :
    ∀ᶠ N in atTop, ∀ x, a * (x ⬝ᵥ G *ᵥ x) ≤ x ⬝ᵥ P N *ᵥ x := by
  obtain ⟨m, hm, hlow⟩ := GaussianLean.posDef_quad_lower G hG
  set η := (1 - a) * m / (n + 1)
  have hη : 0 < η := div_pos (mul_pos (by linarith) hm) (by positivity)
  have hev : ∀ᶠ N in atTop, ∀ i k, |P N i k - G i k| < η := eventually_all.2 fun i => eventually_all.2 fun k => by
    have := (Metric.tendsto_nhds.1 (hP i k)) η hη
    simpa [Real.dist_eq] using this
  filter_upwards [hev] with N hN x
  have h1 : |x ⬝ᵥ P N *ᵥ x - x ⬝ᵥ G *ᵥ x| ≤ η * (n * ∑ i, x i ^ 2) := by
    rw [quad_entry, quad_entry, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ∑ k, |x i * P N i k * x k - x i * G i k * x k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ k, η * (|x i| * |x k|) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
          rw [show x i * P N i k * x k - x i * G i k * x k = (P N i k - G i k) * (x i * x k) by ring, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hN i k).le (by positivity)
      _ = η * (∑ i, |x i|) ^ 2 := by rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; simp only [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
          simpa using this
  have h2 : m * ∑ i, x i ^ 2 ≤ x ⬝ᵥ G *ᵥ x := by
    have := hlow (WithLp.toLp 2 x)
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa using this
  have h3 : η * (n * ∑ i, x i ^ 2) ≤ (1 - a) * (x ⬝ᵥ G *ᵥ x) := by
    have hS : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : η * n ≤ (1 - a) * m := by
      simp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_pos (by linarith : 0 < 1 - a) hm; nlinarith
    calc _ = (η * n) * ∑ i, x i ^ 2 := by ring
      _ ≤ ((1 - a) * m) * ∑ i, x i ^ 2 := mul_le_mul_of_nonneg_right this hS
      _ = (1 - a) * (m * ∑ i, x i ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 := (abs_le.1 h1).1
  linarith
end matrices

/-- `h^{d-2γ_j}D_{N,jj} → ½(L/2π)^d∫Φ_j²`, `γ_j < d/2`. -/
lemma diag_scaled (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j < d / 2) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - (γ j + γ j)) * gramDiag (D.K N) (D.a N) j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d / 2 * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG e β γ j u * PhiG e β γ j u)) := by
  have hr := M.gcHyp.r_pos
  have h := (M.gram_scaled_tendsto j j (by linarith)).const_mul ((D.c * π) ^ ((d : ℝ) - (γ j + γ j)))
  have hp : (D.c * π) ^ ((d : ℝ) - (γ j + γ j)) * (((D.c * π) ^ d)⁻¹ * ((D.c * π) ^ γ j * (D.c * π) ^ γ j)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    rw [show (d : ℝ) - (γ j + γ j) + (-(d : ℝ) + (γ j + γ j)) = 0 by ring, Real.rpow_zero]
  rw [M.integral_prof j j] at h
  convert h using 1
  · funext N
    have hh := M.design.h_pos N
    rw [gramOn_apply_diag, inv_div, Real.div_rpow hh.le hr.le]
    have := (Real.rpow_pos_of_pos hr ((d : ℝ) - (γ j + γ j))).ne'
    field_simp
  · congr 1
    linear_combination (-((D.L / (2 * π)) ^ d / 2 * ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG e β γ j u * PhiG e β γ j u)) * hp

open Matrix in
set_option maxHeartbeats 2000000 in
/-- **`cor:closedform`, headline, every coordinate `μ_j` of a linear jet model** (also those with `0 < γ_j < d/2`, and the leading one with
any other coordinates): the efficiency `(Ĩ_h⁻¹)_jj/{μ₀²κ_χ(G_c⁻¹)_jj/D_{N,jj}}` stays above a positive constant (same rate) and
`limsup ≤ eff_tap < 1` (suboptimal). -/
theorem closedform_eff_lt_one (M : GridModelPaper D f μ e β γ γR) {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0)
    (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    MLEJets.TaperEff.effTap volume D.χ Dd < 1 ∧ (∀ᶠ N in atTop, (whMat D f (volume.real Dd) N).PosDef) ∧ ∀ j,
      (∃ c > 0, ∀ᶠ N in atTop, c ≤ (whMat D f (volume.real Dd) N)⁻¹ j j /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) ∧
      ∀ ρ > MLEJets.TaperEff.effTap volume D.χ Dd, ∀ᶠ N in atTop, (whMat D f (volume.real Dd) N)⁻¹ j j /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j) ≤ ρ := by
  classical
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ :=
    MLEJets.ClosedformBMatern.taper_facts_d M.design.chi_smooth M.design.chi_compact hχD hχ0 hDf
  have hlt := MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff
    (not_ae_sq_eq_const M.d_pos M.design.chi_smooth.continuous M.design.chi_compact hχD hχ0 _)
  have heff : 0 < MLEJets.TaperEff.effTap volume D.χ Dd := by unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap D.χ D.L Dd hV hp2 hp4
  set V := volume.real Dd
  set eff := MLEJets.TaperEff.effTap volume D.χ Dd
  have hμ := M.density.mu0_pos
  have hL := M.design.L_pos
  have hGpd := M.gram_posDef
  set G := gridGc e β γ D.c
  set W := whMat D f V
  set dg := fun N j => gramDiag (D.K N) (D.a N) j
  set κ0 := V / (2 * (2 * π) ^ d)
  set c0 := V / (μ 0 ^ 2 * D.L ^ d)
  have hκ0 : 0 < κ0 := by positivity
  have hc0 : 0 < c0 := by positivity
  set I : Fin (J + 1) → Fin (J + 1) → ℝ := fun i k => ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG e β γ i u * PhiG e β γ k u
  set Q := (D.L / (2 * π)) ^ d / 2
  have hQ : 0 < Q := by positivity
  have hIpos : ∀ j, γ j < d / 2 → 0 < I j j := fun j hj => M.gcHyp.integral_Phi_sq_pos j (by linarith)
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have : Tendsto (fun N => 1 / D.h N) atTop atTop := by
      simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    exact Real.tendsto_log_atTop.comp this
  have hbd : ∀ j, ¬ γ j < d / 2 → γ j = d / 2 := fun j hj => le_antisymm (M.gamma_le j) (not_lt.1 hj)
  -- lower rates of `D`
  have hdI : ∀ j, γ j < d / 2 → ∃ c > 0, ∀ᶠ N in atTop, c * D.h N ^ (2 * γ j - d) ≤ dg N j := fun j hj => M.diag_rate_interior j hj
  have hdB : ∀ j, γ j = d / 2 → ∃ c > 0, ∀ᶠ N in atTop, c * Real.log (1 / D.h N) ≤ dg N j := fun j hj => by
    have hj0 : j ≠ 0 := fun h => by
      rw [h, M.gamma_zero] at hj; have : (0 : ℝ) < d := by exact_mod_cast M.d_pos
      linarith
    obtain ⟨c, hc, h⟩ := M.gridRegJ.diag_rate_pos j hj0
    exact ⟨c, hc, h.mono fun N hN => by simpa [hj] using hN⟩
  have hdpos : ∀ᶠ N in atTop, ∀ j, 0 < dg N j := eventually_all.2 fun j => by
    by_cases hj : γ j < d / 2
    · obtain ⟨c, hc, h⟩ := hdI j hj
      exact h.mono fun N hN => (mul_pos hc (Real.rpow_pos_of_pos (M.design.h_pos N) _)).trans_le hN
    · obtain ⟨c, hc, h⟩ := hdB j (hbd j hj)
      filter_upwards [h, hlog.eventually_gt_atTop 0] with N h1 h2
      exact (mul_pos hc h2).trans_le h1
  -- the normalised matrices
  set Mn : ℕ → Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun N i k => W N i k / (c0 * (√(dg N i) * √(dg N k)))
  set P : ℕ → Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun N i k =>
    if γ i < d / 2 ∧ γ k < d / 2 then κ0 * ballMat D f N i k / (c0 * (√(dg N i) * √(dg N k))) else Mn N i k
  have hMt : ∀ N, (Mn N)ᵀ = Mn N := fun N => by
    ext i k
    show whMat D f V N k i / (c0 * (√(dg N k) * √(dg N i))) = whMat D f V N i k / (c0 * (√(dg N i) * √(dg N k)))
    rw [whMat_comm V N k i, mul_comm (√(dg N k))]
  -- diagonal boundary entry
  have hbb : ∀ j, γ j = d / 2 → Tendsto (fun N => Mn N j j) atTop (𝓝 1) := fun j hj => by
    have h1 := (closedform_a2_general_whittle M j hj hχD hχ0 hD hDf).1
    have hinv : IsUnit (gridGc e β γ D.c).det := isUnit_iff_ne_zero.2 hGpd.det_pos.ne'
    have h2 := MLEJets.ClosedformSmall.gridGc_inv_apply_self e β γ D.c hj hinv
    have h3 := (h1.inv₀ heff.ne').mul_const eff
    rw [inv_mul_cancel₀ heff.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [hdpos] with N hN
    have hd := hN j
    simp only [Mn, W]
    rw [whMat_self, Real.mul_self_sqrt hd.le, h2, mul_one, hκ, inv_div]
    simp only [dg] at hd ⊢
    by_cases hw : whInfo D f V j N = 0
    · rw [show whInfo D f (volume.real Dd) j N = 0 from hw]; simp [hw]
    · have hw' : whInfo D f (volume.real Dd) j N ≠ 0 := hw
      show _ = whInfo D f (volume.real Dd) j N / _
      simp only [c0]
      field_simp
  -- cross entries
  have hcross : ∀ b k, γ b = d / 2 → γ k < d / 2 → Tendsto (fun N => Mn N b k) atTop (𝓝 0) := fun b k hb hk => by
    obtain ⟨C, hC⟩ := whMat_cross_le M V hb hk
    obtain ⟨cb, hcb, hbev⟩ := hdB b hb
    obtain ⟨ck, hck, hkev⟩ := hdI k hk
    have hlim : Tendsto (fun N => |C| / (c0 * (√cb * √ck)) * (√(Real.log (1 / D.h N)))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)).const_mul (|C| / (c0 * (√cb * √ck)))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, hbev, hkev, hlog.eventually_gt_atTop 0] with N h1 h2 h3 h4
    have hh := M.design.h_pos N
    set x := D.h N ^ (2 * γ k - d)
    have hx : 0 < x := Real.rpow_pos_of_pos hh _
    have hsx := Real.sqrt_pos.2 hx
    have hsl := Real.sqrt_pos.2 h4
    have hcb' := Real.sqrt_pos.2 hcb
    have hck' := Real.sqrt_pos.2 hck
    have h5 : √cb * √(Real.log (1 / D.h N)) ≤ √(dg N b) := by rw [← Real.sqrt_mul hcb.le]; exact Real.sqrt_le_sqrt h2
    have h6 : √ck * √x ≤ √(dg N k) := by rw [← Real.sqrt_mul hck.le]; exact Real.sqrt_le_sqrt h3
    have h7 : 0 < c0 * ((√cb * √(Real.log (1 / D.h N))) * (√ck * √x)) := by positivity
    simp only [Mn, W]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ c0 * (√(dg N b) * √(dg N k)))]
    calc _ ≤ (|C| * √x) / (c0 * ((√cb * √(Real.log (1 / D.h N))) * (√ck * √x))) := by
          refine div_le_div₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hsx.le)) h7 ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (by positivity) (Real.sqrt_nonneg _)) hc0.le
      _ = _ := by field_simp
  have hPlim : ∀ i k, Tendsto (fun N => P N i k) atTop (𝓝 (G i k)) := fun i k => by
    by_cases hi : γ i < d / 2
    · by_cases hk : γ k < d / 2
      · simp only [P, hi, hk, and_self, ite_true]
        have a1 := ball_scaled M i k (by linarith)
        have a2 := diag_scaled M i hi
        have a3 := diag_scaled M k hk
        have a4 := (a1.const_mul κ0).div ((a2.sqrt.mul a3.sqrt).const_mul c0) (by
          have := hIpos i hi; have := hIpos k hk
          have p1 := Real.sqrt_pos.2 (mul_pos hQ (hIpos i hi)); have p2 := Real.sqrt_pos.2 (mul_pos hQ (hIpos k hk))
          exact (mul_pos hc0 (mul_pos p1 p2)).ne')
        have e1 : κ0 * ((μ 0 ^ 2)⁻¹ * I i k) / (c0 * (√(Q * I i i) * √(Q * I k k))) = G i k := by
          have p1 := Real.sqrt_pos.2 (hIpos i hi); have p2 := Real.sqrt_pos.2 (hIpos k hk)
          rw [show G i k = _ from M.gcHyp.gridGc_eq_of_lt i k hi hk, Real.sqrt_mul hQ.le, Real.sqrt_mul hQ.le,
            show √Q * √(I i i) * (√Q * √(I k k)) = (√Q * √Q) * (√(I i i) * √(I k k)) by ring, Real.mul_self_sqrt hQ.le,
            Real.sqrt_mul (hIpos i hi).le]
          have p3 : κ0 * (μ 0 ^ 2)⁻¹ = c0 * Q := by simp only [κ0, c0, Q]; rw [div_pow]; field_simp
          show κ0 * ((μ 0 ^ 2)⁻¹ * I i k) / (c0 * (Q * (√(I i i) * √(I k k)))) = I i k / (√(I i i) * √(I k k))
          rw [← mul_assoc, p3, ← mul_assoc c0 Q, mul_div_mul_left _ _ (mul_pos hc0 hQ).ne']
        rw [← e1]
        refine a4.congr fun N => ?_
        have hh := M.design.h_pos N
        have q1 : ∀ l, √(D.h N ^ ((d : ℝ) - (γ l + γ l)) * gramDiag (D.K N) (D.a N) l) = D.h N ^ ((d : ℝ) / 2 - γ l) * √(dg N l) := fun l => by
          rw [Real.sqrt_mul (Real.rpow_nonneg hh.le _)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
        have q2 : D.h N ^ ((d : ℝ) - (γ i + γ k)) = D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k) := by
          rw [← Real.rpow_add hh]; congr 1; ring
        show κ0 * (D.h N ^ ((d : ℝ) - (γ i + γ k)) * ballMat D f N i k) / (c0 * (√(D.h N ^ ((d : ℝ) - (γ i + γ i)) * gramDiag (D.K N) (D.a N) i) *
          √(D.h N ^ ((d : ℝ) - (γ k + γ k)) * gramDiag (D.K N) (D.a N) k))) = _
        rw [q1, q1, q2]
        have hz : D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k) ≠ 0 :=
          (mul_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos hh _)).ne'
        rw [show κ0 * (D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k) * ballMat D f N i k) =
            (D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k)) * (κ0 * ballMat D f N i k) by ring,
          show c0 * (D.h N ^ ((d : ℝ) / 2 - γ i) * √(dg N i) * (D.h N ^ ((d : ℝ) / 2 - γ k) * √(dg N k))) =
            (D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k)) * (c0 * (√(dg N i) * √(dg N k))) by ring, mul_div_mul_left _ _ hz]
      · have hk' := hbd k hk
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        have e1 : G i k = 0 := by simp [G, gridGc, hk', hne]
        simp only [P, hk, and_false, ite_false]
        rw [e1]
        refine (hcross k i hk' hi).congr fun N => ?_
        exact congrFun (congrFun (hMt N) i) k
    · have hi' := hbd i hi
      simp only [P, hi, false_and, ite_false]
      by_cases hik : i = k
      · subst hik
        have e1 : G i i = 1 := by simp [G, gridGc, hi']
        rw [e1]; exact hbb i hi'
      · have e1 : G i k = 0 := by simp [G, gridGc, hi', hik]
        have hk : γ k < d / 2 := by
          rcases lt_or_gt_of_ne hik with h | h
          · have := M.gamma_mono h; have := M.gamma_le k; linarith
          · have := M.gamma_mono h; linarith
        rw [e1]; exact hcross i k hi' hk
  -- `Mn - P` is a Gram matrix
  have hint : ∀ᶠ N in atTop, ∀ i k, IntegrableOn (fun ω => whSym D f i N ω * whSym D f k N ω) (whCell (D.h N)) := by
    choose K hK using fun l => whSym_abs_bound M l
    filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN i k
    refine Measure.integrableOn_of_bounded (M := |K i| * |K k|) (MLEJets.ClosedformBJ.volume_whCell_lt_top _).ne
      (((measurable_whSym M i N).mul (measurable_whSym M k N)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_whCell _)] with ω hω
    have hb : ∀ l, |whSym D f l N ω| ≤ |K l| := fun l => by
      refine (hK l N hN ω hω).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [M.gamma_nonneg l]))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb i) (hb k) (abs_nonneg _) (abs_nonneg _)
  have hMP : ∀ᶠ N in atTop, ∀ x, x ⬝ᵥ P N *ᵥ x ≤ x ⬝ᵥ Mn N *ᵥ x := by
    filter_upwards [hint, hdpos] with N hN hdN x
    have hsub : closedBall (0 : Freq d) (D.c * π / D.h N) ⊆ whCell (D.h N) :=
      (closedBall_subset_closedBall (div_le_div_of_nonneg_right (mul_le_of_le_one_left Real.pi_pos.le M.design.c_lt_one.le)
        (M.design.h_pos N).le)).trans closedBall_subset_whCell
    set R := whCell (D.h N) \ closedBall (0 : Freq d) (D.c * π / D.h N)
    set y : Fin (J + 1) → ℝ := fun i => if γ i < d / 2 then x i / √(dg N i) else 0
    have hsplit : ∀ i k, γ i < d / 2 → γ k < d / 2 → Mn N i k - P N i k =
        κ0 / c0 * (√(dg N i))⁻¹ * (√(dg N k))⁻¹ * ∫ ω in R, whSym D f i N ω * whSym D f k N ω := fun i k hi hk => by
      have h1 := setIntegral_sdiff measurableSet_closedBall (hN i k) hsub
      have e2 : P N i k = κ0 * ballMat D f N i k / (c0 * (√(dg N i) * √(dg N k))) := by simp only [P, hi, hk, and_self, ite_true]
      have e3 : Mn N i k = κ0 * (∫ ω in whCell (D.h N), whSym D f i N ω * whSym D f k N ω) / (c0 * (√(dg N i) * √(dg N k))) := rfl
      rw [e2, e3, show ∫ ω in R, whSym D f i N ω * whSym D f k N ω = _ from h1, ballMat]
      have s1 := (Real.sqrt_pos.2 (hdN i)).ne'; have s2 := (Real.sqrt_pos.2 (hdN k)).ne'
      generalize (∫ ω in whCell (D.h N), whSym D f i N ω * whSym D f k N ω) = A₁
      generalize (∫ ω in closedBall (0 : Freq d) (D.c * π / D.h N), whSym D f i N ω * whSym D f k N ω) = A₂
      generalize √(dg N i) = q₁ at s1 ⊢
      generalize √(dg N k) = q₂ at s2 ⊢
      clear_value κ0 c0
      field_simp
    have hzero : ∀ i k, ¬(γ i < d / 2 ∧ γ k < d / 2) → Mn N i k - P N i k = 0 := fun i k h => by
      simp only [P, h, ite_false, sub_self]
    have e1 : x ⬝ᵥ Mn N *ᵥ x - x ⬝ᵥ P N *ᵥ x = κ0 / c0 * ∫ ω in R, (∑ i, y i * whSym D f i N ω) ^ 2 := by
      have hNR : ∀ i k, IntegrableOn (fun ω => whSym D f i N ω * whSym D f k N ω) R := fun i k => (hN i k).mono_set sdiff_subset
      have e2 : ∀ ω, (∑ i, y i * whSym D f i N ω) ^ 2 = ∑ i, ∑ k, y i * y k * (whSym D f i N ω * whSym D f k N ω) := fun ω => by
        rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      simp only [e2]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hNR i k).const_mul _, quad_entry, quad_entry,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => (hNR i k).const_mul _, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, show x i * Mn N i k * x k - x i * P N i k * x k = x i * x k * (Mn N i k - P N i k) by ring]
      by_cases h : γ i < d / 2 ∧ γ k < d / 2
      · rw [hsplit i k h.1 h.2]; simp only [y, h.1, h.2, ite_true]; ring
      · rw [hzero i k h]
        have : y i * y k = 0 := by
          rcases not_and_or.1 h with h' | h' <;> simp [y, h']
        rw [this]; ring
    have h2 : 0 ≤ κ0 / c0 * ∫ ω in R, (∑ i, y i * whSym D f i N ω) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    linarith
  have hkey : ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ N in atTop, (Mn N).PosDef ∧ ∀ j, (Mn N)⁻¹ j j ≤ a⁻¹ * G⁻¹ j j := fun a ha ha1 => by
    filter_upwards [quad_lower_ev hGpd hPlim ha1, hMP] with N h1 h2
    exact inv_diag_le hGpd (hMt N) ha fun x => (h1 x).trans (h2 x)
  -- back to `W`
  have hWM : ∀ᶠ N in atTop, W N = diagonal (fun i => √(dg N i)) * (c0 • Mn N) * diagonal (fun i => √(dg N i)) := by
    filter_upwards [hdpos] with N hN
    ext i k
    have := (Real.sqrt_pos.2 (hN i)).ne'; have := (Real.sqrt_pos.2 (hN k)).ne'
    rw [mul_diagonal, diagonal_mul, show (c0 • Mn N) i k = c0 * (W N i k / (c0 * (√(dg N i) * √(dg N k)))) from rfl]
    field_simp
  have hWpd : ∀ᶠ N in atTop, (W N).PosDef ∧ ∀ j, (W N)⁻¹ j j = (Mn N)⁻¹ j j / (c0 * dg N j) := by
    filter_upwards [hWM, hkey (1 / 2) (by norm_num) (by norm_num), hdpos] with N h1 h2 h3
    have hs : ∀ i, √(dg N i) ≠ 0 := fun i => (Real.sqrt_pos.2 (h3 i)).ne'
    set T := diagonal (fun i => √(dg N i))
    set T' := diagonal (fun i => (√(dg N i))⁻¹)
    have hTT : T * T' = 1 := by
      simp only [T, T', diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs i)
    have hu : IsUnit (Mn N).det := isUnit_iff_ne_zero.2 h2.1.det_pos.ne'
    have e1 : W N * (T' * (c0⁻¹ • (Mn N)⁻¹) * T') = 1 := by
      have hT'T : T' * T = 1 := mul_eq_one_comm.1 hTT
      rw [h1]
      calc T * (c0 • Mn N) * T * (T' * (c0⁻¹ • (Mn N)⁻¹) * T') = T * (c0 • Mn N) * (T * T') * (c0⁻¹ • (Mn N)⁻¹) * T' := by simp only [Matrix.mul_assoc]
        _ = T * ((c0 • Mn N) * (c0⁻¹ • (Mn N)⁻¹)) * T' := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0.ne', one_smul, mul_nonsing_inv _ hu, Matrix.mul_one, hTT]
    refine ⟨?_, fun j => ?_⟩
    · have hinj : Function.Injective T.vecMul := by
        refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ?_)
        exact isUnit_iff_ne_zero.2 (by simp only [T, det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hs i)
      have h4 := (h2.1.smul hc0).mul_mul_conjTranspose_same hinj
      rw [conjTranspose_eq_transpose_of_trivial, show Tᵀ = T from diagonal_transpose _, ← h1] at h4
      exact h4
    · rw [inv_eq_right_inv e1]
      rw [show (T' * (c0⁻¹ • (Mn N)⁻¹) * T') j j = (√(dg N j))⁻¹ * (c0⁻¹ * (Mn N)⁻¹ j j) * (√(dg N j))⁻¹ by
        simp only [T', mul_diagonal, diagonal_mul]; rfl]
      have h5 := Real.mul_self_sqrt (h3 j).le
      have hsj := hs j
      rw [← h5]; simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
      field_simp
  have hratio : ∀ j, ∀ᶠ N in atTop, (W N)⁻¹ j j / (μ 0 ^ 2 * kappaChi D.χ D.L * G⁻¹ j j / gramDiag (D.K N) (D.a N) j) =
      eff * ((Mn N)⁻¹ j j / G⁻¹ j j) := fun j => by
    filter_upwards [hWpd, hdpos] with N h1 h2
    have hg : 0 < G⁻¹ j j := hGpd.inv.diag_pos
    have hdj : gramDiag (D.K N) (D.a N) j ≠ 0 := (h2 j).ne'
    rw [h1.2 j, hκ]
    simp only [c0, dg]
    field_simp
  refine ⟨hlt, hWpd.mono fun N h => h.1, fun j => ⟨?_, fun ρ hρ => ?_⟩⟩
  · -- `(Mn⁻¹)_jj ≥ 1/Mn_jj`, `Mn_jj` bounded
    have hg : 0 < G⁻¹ j j := hGpd.inv.diag_pos
    obtain ⟨C, hC0, hC⟩ : ∃ C > 0, ∀ᶠ N in atTop, Mn N j j ≤ C := by
      by_cases hj : γ j < d / 2
      · obtain ⟨K, hK⟩ := whSym_abs_bound M j
        obtain ⟨c, hc, hce⟩ := hdI j hj
        have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
        have hd0 : (0 : ℝ) < d := by exact_mod_cast M.d_pos
        have hrr : 0 < √(d : ℝ) * π := by positivity
        have hi1 : ∀ r : ℝ, IntegrableOn (fun u : Freq d => ‖u‖ ^ (-(2 * γ j))) (closedBall 0 r) volume := fun r =>
          (integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact M.d_pos) (C := 1) (α := 2 * γ j) (r := r + 1) (by rw [hfin]; linarith)
            (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity), one_mul])
            (measurable_norm.pow_const _).aestronglyMeasurable).mono_set (closedBall_subset_ball (by linarith))
        set A := ∫ u in closedBall (0 : Freq d) (√d * π), ‖u‖ ^ (-(2 * γ j))
        have hA : 0 ≤ A := integral_nonneg fun u => by positivity
        refine ⟨κ0 * (K ^ 2 * A) / (c0 * c) + 1, by positivity, ?_⟩
        filter_upwards [hce, hdpos, M.design.h_tendsto.eventually (ge_mem_nhds one_pos), hint] with N h1 h2 hN hiN
        have hh := M.design.h_pos N
        have hsc : ∫ ω in closedBall (0 : Freq d) (√d * π / D.h N), ‖ω‖ ^ (-(2 * γ j)) = D.h N ^ (2 * γ j - d) * A := by
          have h3 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
            (fun w : Freq d => ‖w‖ ^ (-(2 * γ j))) (closedBall (0 : Freq d) (√d * π)) (inv_pos.2 hh)
          rw [smul_closedBall _ _ hrr.le, smul_zero, hfin, Real.norm_of_nonneg (inv_pos.2 hh).le, inv_mul_eq_div, smul_eq_mul] at h3
          have h4 : ∫ u in closedBall (0 : Freq d) (√d * π), ‖(D.h N)⁻¹ • u‖ ^ (-(2 * γ j)) = D.h N ^ (2 * γ j) * A := by
            simp only [A]; rw [← integral_const_mul]; congr 1; funext u
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le, Real.mul_rpow (inv_pos.2 hh).le (norm_nonneg _), Real.inv_rpow hh.le,
              Real.rpow_neg hh.le, inv_inv]
          rw [h4, inv_pow, inv_inv] at h3
          have hp : D.h N ^ d ≠ 0 := (pow_pos hh d).ne'
          rw [Real.rpow_sub hh, Real.rpow_natCast, div_mul_eq_mul_div, h3]; field_simp
        have hWle : W N j j ≤ κ0 * (K ^ 2 * (D.h N ^ (2 * γ j - d) * A)) := by
          simp only [W, whMat]
          refine mul_le_mul_of_nonneg_left ?_ hκ0.le
          rw [← hsc, ← integral_const_mul]
          have hae : ∀ᵐ ω ∂(volume.restrict (whCell (D.h N))), whSym D f j N ω * whSym D f j N ω ≤ K ^ 2 * ‖ω‖ ^ (-(2 * γ j)) := by
            filter_upwards [ae_restrict_mem (measurableSet_whCell _), ae_restrict_of_ae (ae_ne_zero_freq M.d_pos)] with ω hω hω0
            have hn := norm_pos_iff.2 hω0
            have h5 := hK N hN ω hω
            have h6 : (1 + ‖ω‖) ^ (-γ j) ≤ ‖ω‖ ^ (-γ j) := Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith [M.gamma_nonneg j])
            have h7 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h5) (Real.rpow_pos_of_pos (by positivity) _)
            have h8 := h5.trans (mul_le_mul_of_nonneg_left h6 h7)
            calc _ = |whSym D f j N ω| ^ 2 := by rw [sq_abs, sq]
              _ ≤ (K * ‖ω‖ ^ (-γ j)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h8 2
              _ = _ := by rw [mul_pow, ← Real.rpow_natCast (‖ω‖ ^ (-γ j)), ← Real.rpow_mul hn.le]; congr 2; push_cast; ring
          have hi2 : IntegrableOn (fun ω : Freq d => K ^ 2 * ‖ω‖ ^ (-(2 * γ j))) (closedBall 0 (√d * π / D.h N)) volume := (hi1 (√d * π / D.h N)).const_mul (K ^ 2)
          exact (integral_mono_ae (hiN j j) (hi2.mono_set whCell_subset_closedBall) hae).trans
            (setIntegral_mono_set hi2 (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall whCell_subset_closedBall))
        have hx : 0 < D.h N ^ (2 * γ j - d) := Real.rpow_pos_of_pos hh _
        simp only [Mn]
        rw [Real.mul_self_sqrt (h2 j).le]
        calc W N j j / (c0 * dg N j) ≤ κ0 * (K ^ 2 * (D.h N ^ (2 * γ j - d) * A)) / (c0 * (c * D.h N ^ (2 * γ j - d))) :=
              div_le_div₀ (by positivity) hWle (by positivity) (mul_le_mul_of_nonneg_left h1 hc0.le)
          _ = κ0 * (K ^ 2 * A) / (c0 * c) := by field_simp
          _ ≤ _ := by linarith
      · exact ⟨2, by norm_num, (hbb j (hbd j hj)).eventually (ge_mem_nhds (by norm_num))⟩
    refine ⟨eff * (C⁻¹ / G⁻¹ j j), by positivity, ?_⟩
    filter_upwards [hratio j, hkey (1 / 2) (by norm_num) (by norm_num), hC] with N h1 h2 h3
    rw [h1]
    have h4 := quad_cauchy h2.1 j (Pi.single j 1)
    have h5 : (Pi.single j (1 : ℝ) : Fin (J + 1) → ℝ) ⬝ᵥ Mn N *ᵥ Pi.single j 1 = Mn N j j := by simp
    rw [h5] at h4
    simp only [Pi.single_eq_same, one_pow] at h4
    have h6 : 0 < (Mn N)⁻¹ j j := h2.1.inv.diag_pos
    have h7 : C⁻¹ ≤ (Mn N)⁻¹ j j := by
      rw [inv_le_iff_one_le_mul₀ hC0]; exact h4.trans (mul_le_mul_of_nonneg_left h3 h6.le)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h7 hg.le) heff.le
  · have hg : 0 < G⁻¹ j j := hGpd.inv.diag_pos
    have hρ0 : 0 < ρ := heff.trans hρ
    have ha : 0 < eff / ρ := by positivity
    have ha1 : eff / ρ < 1 := by rw [div_lt_one hρ0]; exact hρ
    filter_upwards [hratio j, hkey (eff / ρ) ha ha1] with N h1 h2
    rw [h1]
    calc eff * ((Mn N)⁻¹ j j / G⁻¹ j j) ≤ eff * ((eff / ρ)⁻¹ * G⁻¹ j j / G⁻¹ j j) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h2.2 j) hg.le) heff.le
      _ = ρ := by field_simp
end part4

section part5
section close3
open MeasureTheory Filter Topology GaussianLean GaussianLean.Taper
open scoped ENNReal
universe u
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`gd-lem:close`, the three contributions**: below `Ω = λK`, `p_k` above `Ω`, `q_k` above `Ω`; for the power
weights and for `log²(2+|ω|)`. `C` and `C_M` depend only on `χ, c, C, β, d, m, C_W` (and `M`). -/
theorem close_contributions {χ : E → ℝ} (hχ : IsTaper χ) {β cf Cf CW : ℝ} {m : ℕ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hd : 1 ≤ d) (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ CM : ℝ → ℝ, (∀ M, 0 ≤ CM M) ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {K lam : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) →
        (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) → ∀ k : E, ‖k‖ ≤ K →
      let T := (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ))
      let p : E → ℂ := lprM t u (modul k (cplx χ))
      let q : E → ℂ := angFT (modul k (cplx χ))
      (∀ γ : ℝ, 0 ≤ γ → 2 * γ ≤ d →
        (∫⁻ ω in {ω : E | ‖ω‖ < lam * K}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (C * T * ((1 + ‖k‖) ^ (-(2 * γ)) * f k))) ∧
        (∫⁻ ω in {ω : E | lam * K ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖p ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (C * lam ^ (-(2 * β)) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k))) ∧
        ∀ M : ℝ, 0 ≤ M →
        ∫⁻ ω in {ω : E | lam * K ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖q ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (CM M * lam ^ (-M) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k))) ∧
      ((∫⁻ ω in {ω : E | ‖ω‖ < lam * K}, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * (C * T) * f k)) ∧
        (∫⁻ ω in {ω : E | lam * K ≤ ‖ω‖}, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖p ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * (C * lam ^ (-(2 * β))) * f k)) ∧
        ∀ M : ℝ, 0 ≤ M →
        ∫⁻ ω in {ω : E | lam * K ≤ ‖ω‖}, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖q ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * (CM M * lam ^ (-M)) * f k)) := by
  have hdE : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨C₁, hC₁, H1⟩ := gd_lem_high_b_i.{u} (V := E)
  obtain ⟨C₂, hC₂, H2⟩ := gd_lem_high_b_ii.{u} (V := E)
  choose CG hCG0 hCG using fun N : ℝ => hχ.cplx.decay N
  set B : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * β) / cf with hB
  have hB0 : 0 < B := by positivity
  set A1 : ℝ := Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, |χ x|) ^ 2 *
      ballRpowConst E (2 * (m : ℝ) + 2 - 2 * β) with hA1
  have hA10 : 0 ≤ A1 := by
    have := ballRpowConst_nonneg (V := E) (2 * (m : ℝ) + 2 - 2 * β); positivity
  set A2 : ℝ := 3 ^ d * dyadicSum d β * Cf * (C₁ * |CW| * ∫ x, χ x ^ 2) with hA2
  set A3 : ℝ := 3 ^ d * dyadicSum d β * (4 * Cf) * (C₂ * |CW| * ∫ x, χ x ^ 2) with hA3
  have hS := dyadicSum_nonneg d β
  have hI2 : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hA20 : 0 ≤ A2 := by positivity
  have hA30 : 0 ≤ A3 := by positivity
  set Q : ℝ → ℝ := fun M => let N := M + (d : ℝ) + 2 * β + 2
    Cf * CG N ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst E N with hQ
  have hQ0 : ∀ M, 0 ≤ Q M := fun M => by
    have := decayConst_nonneg (V := E) (M + (d : ℝ) + 2 * β + 2)
    simp only [hQ]; positivity
  refine ⟨B * (A1 + A2 + A3), by positivity, fun M => B * Q M, fun M => mul_nonneg hB0.le (hQ0 M), ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ K lam hK hlam hΩh f hfm hflo hf k hk T p q
  have hCW := hW.CW_nonneg
  have hCWa : |CW| = CW := abs_of_nonneg hCW
  have hh := hW.h_nonneg
  have hK0 : 0 < K := by linarith
  have hlam0 : 0 < lam := by linarith
  set Ω := lam * K with hΩdef
  have hΩ : 0 < Ω := by positivity
  have hΩ2 : 2 ≤ Ω := by rw [hΩdef]; nlinarith
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (by positivity : 0 ≤ cf * (1 + ‖ω‖) ^ (-(2 * β))).trans (hflo ω)
  have hfC : ∀ ω, f ω ≤ Cf := fun ω => (hf ω).trans
    (mul_le_of_le_one_right hCf.le (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)))
  have hg := hχ.cplx.modul k
  have hgc : Continuous (modul k (cplx χ)) := hg.smooth.continuous
  have hg2 : MemLp (modul k (cplx χ)) 2 := hgc.memLp_of_hasCompactSupport hg.compact
  have hgi : Integrable (modul k (cplx χ)) := hgc.integrable_of_hasCompactSupport hg.compact
  have hgs : ∀ x, x ∉ K₁ → modul k (cplx χ) x = 0 := fun x hx => by simp [modul, cplx, hK₁ x hx]
  have n1 : ∫ x, ‖modul k (cplx χ) x‖ = ∫ x, |χ x| := by
    congr 1; ext x; rw [norm_modul]; simp [cplx]
  have n2 : ∫ x, ‖modul k (cplx χ) x‖ ^ 2 = ∫ x, χ x ^ 2 := by
    congr 1; ext x; rw [norm_modul]; simp [cplx]
  have hD : 0 ≤ max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖modul k (cplx χ) x‖ :=
    mul_nonneg ((by linarith : (0 : ℝ) ≤ CW + 1).trans (le_max_left _ _))
      (integral_nonneg fun _ => norm_nonneg _)
  have hlow := fun (W : E → ℝ) (Wst : ℝ) (a : ∀ ω, 0 ≤ W ω) (b : ∀ ω, ‖ω‖ < Ω → W ω ≤ Wst) =>
    close_low_integral_le hD hh hβ0 (gd_eq_low hW hgi hgs) a b hf0 hf
  rw [n1, setLIntegral_norm_rpow_ball_eq (by rw [hdE]; exact hd) (by rw [hdE]; linarith) hΩ] at hlow
  have hk2 : ‖k‖ ≤ Ω / 2 := by rw [hΩdef]; nlinarith
  have hT0 : 0 ≤ T := by positivity
  have hqk : ∀ ω, q ω = angFT (cplx χ) (ω - k) := fun ω => angFT_modul _ k ω
  -- the real inequalities
  have hfk : K ^ (-(2 * β)) ≤ B * f k := (rpow_neg_le_of_lower hK hβ0 hcf (norm_nonneg k) hk (hflo k)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hcf.le) (hf0 k))
  have e0 := close_low_exponent (D := (d : ℝ)) m hh hK (by linarith : (1 : ℝ) ≤ lam) hβ0
  have eT : ∀ N X : ℝ, 0 ≤ N → ∀ M, 0 ≤ M → M ≤ N → K ^ (-N) ≤ X → Ω ^ (-N) ≤ lam ^ (-M) * X := by
    intro N X hN M hM hMN hX
    rw [hΩdef, Real.mul_rpow hlam0.le hK0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hX
      (by positivity) (by positivity)
  have hCsum : ∀ A Y : ℝ, 0 ≤ Y → A ≤ A1 + A2 + A3 → A * (B * Y) ≤ B * (A1 + A2 + A3) * Y := by
    intro A Y hY hA
    calc A * (B * Y) ≤ (A1 + A2 + A3) * (B * Y) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = _ := by ring
  constructor
  · intro γ hγ hγd
    set X := (1 + ‖k‖) ^ (-(2 * γ)) * f k with hX
    have hX0 : 0 ≤ X := mul_nonneg (by positivity) (hf0 k)
    have hW1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ 1 := fun ω =>
      Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
    have hKX : K ^ (-((d : ℝ) + 2 * β)) ≤ B * X := by
      rw [neg_add, Real.rpow_add hK0, hB, hX, Real.rpow_add (by norm_num)]
      calc K ^ (-(d : ℝ)) * K ^ (-(2 * β)) ≤ ((2 : ℝ) ^ (d : ℝ) * (1 + ‖k‖) ^ (-(2 * γ))) *
            ((2 : ℝ) ^ (2 * β) / cf * f k) :=
            mul_le_mul (rpow_neg_dim_le hK hγ hγd (norm_nonneg k) hk)
              (rpow_neg_le_of_lower hK hβ0 hcf (norm_nonneg k) hk (hflo k)) (by positivity) (by positivity)
        _ = _ := by ring
    refine ⟨?_, ?_, fun M hM => ?_⟩
    · refine (hlow (fun ω => (1 + ‖ω‖) ^ (-(2 * γ))) 1 (fun ω => by positivity) (fun ω _ => hW1 ω)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (e0.trans (mul_le_mul_of_nonneg_left hKX hT0)) hA10
      rw [hdE]
      calc _ = A1 * (h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + d - 2 * β)) := by
            rw [hA1, hΩdef]; ring_nf
        _ ≤ A1 * (T * (B * X)) := this
        _ = A1 * (B * (T * X)) := by ring
        _ ≤ _ := (hCsum A1 (T * X) (by positivity) (by linarith)).trans (le_of_eq (by ring))
    · refine (H1 t u K₁ h CW κ m hW _ hg2 hgs hΩ hΩh hCf.le hγ (by rw [hdE]; exact hβ) hf0 hf).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [n2, hdE]
      have e2 : (1 + Ω) ^ (-(2 * γ)) * Ω ^ (-(2 * β)) ≤ lam ^ (-(2 * β)) * (B * X) := by
        have hΩk : (1 + Ω) ^ (-(2 * γ)) ≤ (1 + ‖k‖) ^ (-(2 * γ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        calc _ ≤ (1 + ‖k‖) ^ (-(2 * γ)) * (lam ^ (-(2 * β)) * (B * f k)) :=
              mul_le_mul hΩk (eT (2 * β) _ (by linarith) _ (by linarith) le_rfl hfk)
                (by positivity) (by positivity)
          _ = _ := by rw [hX]; ring
      calc _ = A2 * ((1 + Ω) ^ (-(2 * γ)) * Ω ^ (-(2 * β))) := by rw [hA2, hCWa]; ring
        _ ≤ A2 * (lam ^ (-(2 * β)) * (B * X)) := mul_le_mul_of_nonneg_left e2 hA20
        _ = A2 * (B * (lam ^ (-(2 * β)) * X)) := by ring
        _ ≤ _ := (hCsum A2 (lam ^ (-(2 * β)) * X) (by positivity) (by linarith)).trans (le_of_eq (by ring))
    · set N := M + (d : ℝ) + 2 * β + 2 with hN
      have hN0 : 0 ≤ N := by linarith
      have h3 := tail_shift_le hN0 (hCG N) hk2 (W := fun ω => (1 + ‖ω‖) ^ (-(2 * γ)))
        (fun ω => by positivity) hW1 hf0 hfC
      rw [lintegral_one_add_norm_eq (by rw [hdE]; linarith)] at h3
      simp only [hqk]
      refine h3.trans ?_
      rw [← ENNReal.ofReal_mul (by have := hCG0 N; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e3 : (1 + Ω) ^ (-N) ≤ lam ^ (-M) * (B * X) :=
        (Real.rpow_le_rpow_of_nonpos hΩ (by linarith) (by linarith)).trans
          (eT N _ hN0 M hM (by linarith) ((Real.rpow_le_rpow_of_exponent_le hK (by linarith)).trans hKX))
      calc _ = Q M * (1 + Ω) ^ (-N) := by simp only [hQ]; ring
        _ ≤ Q M * (lam ^ (-M) * (B * X)) := mul_le_mul_of_nonneg_left e3 (hQ0 M)
        _ = _ := by ring
  · have hlog0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ Real.log (2 + r) := fun r hr => Real.log_nonneg (by linarith)
    set L2 := Real.log (2 + Ω) ^ 2 with hL2
    have hL1 : 1 ≤ L2 := by
      rw [hL2]; have := one_le_log_two_add hΩ2; nlinarith
    have hfk0 := hf0 k
    have hKK : K ^ (-((d : ℝ) + 2 * β)) ≤ B * f k :=
      (Real.rpow_le_rpow_of_exponent_le hK (by linarith)).trans hfk
    refine ⟨?_, ?_, fun M hM => ?_⟩
    · refine (hlow (fun ω => Real.log (2 + ‖ω‖) ^ 2) L2 (fun ω => sq_nonneg _) (fun ω hω =>
        pow_le_pow_left₀ (hlog0 _ (norm_nonneg _)) (Real.log_le_log (by positivity) (by linarith)) 2)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (e0.trans (mul_le_mul_of_nonneg_left hKK hT0)) hA10
      rw [hdE]
      calc _ = L2 * (A1 * (h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + d - 2 * β))) := by
            rw [hA1, hΩdef]; ring_nf
        _ ≤ L2 * (A1 * (T * (B * f k))) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = L2 * (A1 * (B * (T * f k))) := by ring
        _ ≤ L2 * (B * (A1 + A2 + A3) * (T * f k)) :=
            mul_le_mul_of_nonneg_left (hCsum A1 (T * f k) (by positivity) (by linarith)) (by linarith)
        _ = _ := by ring
    · refine (H2 t u K₁ h CW κ m hW _ hg2 hgs hΩ hΩh hCf.le (by rw [hdE]; exact hβ) hf0 hf).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [n2, hdE]
      have e2 := eT (2 * β) _ (by linarith) _ (by linarith) le_rfl hfk
      calc _ = L2 * (A3 * Ω ^ (-(2 * β))) := by rw [hA3, hCWa]; ring
        _ ≤ L2 * (A3 * (lam ^ (-(2 * β)) * (B * f k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hA30) (by linarith)
        _ = L2 * (A3 * (B * (lam ^ (-(2 * β)) * f k))) := by ring
        _ ≤ L2 * (B * (A1 + A2 + A3) * (lam ^ (-(2 * β)) * f k)) :=
            mul_le_mul_of_nonneg_left (hCsum A3 _ (by positivity) (by linarith)) (by linarith)
        _ = _ := by ring
    · set N := M + (d : ℝ) + 2 * β + 2 with hN
      have h3 := tail_shift_growth_le (s := 2) (by norm_num) (by linarith) (hCG N) hk2
        (W := fun ω => Real.log (2 + ‖ω‖) ^ 2) (C := Cf) (fun ω => mul_nonneg (sq_nonneg _) (hf0 ω))
        (fun ω => by
          have h1 : Real.log (2 + ‖ω‖) ≤ 1 + ‖ω‖ := by
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + ‖ω‖); linarith
          have h2 : Real.log (2 + ‖ω‖) ^ 2 ≤ (1 + ‖ω‖) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; exact pow_le_pow_left₀ (hlog0 _ (norm_nonneg _)) h1 2
          calc Real.log (2 + ‖ω‖) ^ 2 * f ω ≤ (1 + ‖ω‖) ^ (2 : ℝ) * Cf :=
                mul_le_mul h2 (hfC ω) (hf0 ω) (by positivity)
            _ = Cf * (1 + ‖ω‖) ^ (2 : ℝ) := by ring)
      rw [lintegral_one_add_norm_eq (by rw [hdE]; linarith)] at h3
      simp only [hqk]
      refine h3.trans ?_
      rw [← ENNReal.ofReal_mul (by have := hCG0 N; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e3 : (1 + Ω) ^ (2 - N) ≤ lam ^ (-M) * (B * f k) := by
        rw [show 2 - N = -(N - 2) by ring]
        exact (Real.rpow_le_rpow_of_nonpos hΩ (by linarith) (by linarith)).trans
          (eT (N - 2) _ (by linarith) M hM (by linarith)
            ((Real.rpow_le_rpow_of_exponent_le hK (by linarith)).trans hfk))
      have h5 : 0 ≤ Q M * (lam ^ (-M) * (B * f k)) :=
        mul_nonneg (hQ0 M) (by positivity)
      calc _ = Q M * (1 + Ω) ^ (2 - N) := by simp only [hQ]; ring
        _ ≤ Q M * (lam ^ (-M) * (B * f k)) := mul_le_mul_of_nonneg_left e3 (hQ0 M)
        _ ≤ L2 * (Q M * (lam ^ (-M) * (B * f k))) := le_mul_of_one_le_left h5 hL1
        _ = _ := by ring
end close3
end part5

section part6
open MeasureTheory
/-- `cor:verify`(a), the parenthesis: if `σ_j` is the constant `c`, `𝒜_jj = c²|S^{d-1}|`. -/
theorem gramDir_const {d q : ℕ} (σ : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin q) (c : ℝ)
    (h : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, σ j y = c) :
    MLEJets.Part1Lower.gramDir σ j j =
      c ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ := by
  unfold MLEJets.Part1Lower.gramDir
  simp [h, sq, mul_comm]
end part6

end RvKA
