import MLEJets.GridTaper.Companion5bStatement
/-!
# Companion Theorem 5(b): the algebra of the one-step expansion (exact identities)

(companion paper: `supplement_aos_flat.tex`, proof of Proposition `prop:onestep`, step (a) "Exact expansion" and
"Centered coordinates", used verbatim for the gridded estimator in the proof of Theorem 5(b).)

* `gn_step_error` (eq. `eq:onestep`): if `θ̂ = θ̃ + 𝓗⁻¹∑_k ∇m_k(Z_k - m_k(θ̃))`, `𝓗 = ∑_k ∇m_k∇m_kᵀ` invertible, and
  `m_k(θ) = m_k(θ̃) + ∇m_kᵀ(θ - θ̃) + q_k` (Taylor), then `θ̂ - θ = 𝓗⁻¹∑_k ∇m_k(Z_k - m_k(θ) + q_k)`: the linear term
  cancels `θ̃ - θ` exactly. (With `Z̄_k = m_k(θ) + ϱ_k`, `Z_k - m_k(θ) = (Z_k - Z̄_k) + ϱ_k`.)
* `gramOn_mulVec_left`: `∑_k (Q∇m_k)(Q∇m_k)ᵀ = Q𝓗Qᵀ` (`𝓗^c = Q𝓗Qᵀ`).
* `transpose_mulVec_inv_conj`: `Qᵀ(Q𝓗Qᵀ)⁻¹Q v = 𝓗⁻¹v`, so `θ̂ - θ = Qᵀφ` with
  `φ = 𝓗^c(θ̃)⁻¹∑_k ∇^c m_k(...)`.
* `Qc c = I + c e_β e_0ᵀ` (`c = 2μ̃_0 log N`), `Qc_det`, and `Qc_transpose_mulVec`: `(Qᵀφ)_0 = φ_0 + cφ_β`, the other
  coordinates are those of `φ`. Hence `β̂ - β = φ_β`, `μ̂_j - μ_j = φ_j` (`j ≥ 1`), `μ̂_0 - μ_0 = φ_0 + cφ_β`.
-/

open Matrix Finset GaussianLean

noncomputable section

namespace Microergodic.C5b

variable {ι : Type*} {p : ℕ}

/-- **The exact one-step expansion** (eq. `eq:onestep`). -/
theorem gn_step_error (K : Finset ι) (g : ι → Fin p → ℝ) (Z mt m q : ι → ℝ) (θt θ θh : Fin p → ℝ)
    (hH : IsUnit (gramOn K g).det)
    (hθh : θh = θt + (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, (Z k - mt k) • g k)
    (htaylor : ∀ k ∈ K, m k = mt k + g k ⬝ᵥ (θ - θt) + q k) :
    θh - θ = (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, (Z k - m k + q k) • g k := by
  have hsplit : ∑ k ∈ K, (Z k - mt k) • g k =
      ∑ k ∈ K, (Z k - m k + q k) • g k + ∑ k ∈ K, (g k ⬝ᵥ (θ - θt)) • g k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← add_smul, htaylor k hk]; congr 1; ring
  rw [hθh, hsplit, ← gramOn_mulVec, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]
  abel

/-- `∑_k (Qv_k)(Qv_k)ᵀ = Q(∑_k v_kv_kᵀ)Qᵀ`. -/
theorem gramOn_mulVec_left (K : Finset ι) (g : ι → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    gramOn K (fun k => Q *ᵥ g k) = Q * gramOn K g * Qᵀ := by
  simp only [gramOn, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `Qᵀ(Q𝓗Qᵀ)⁻¹(Qv) = 𝓗⁻¹v` for invertible `Q`. -/
theorem transpose_mulVec_inv_conj (Q H : Matrix (Fin p) (Fin p) ℝ) (hQ : IsUnit Q.det) (v : Fin p → ℝ) :
    Qᵀ *ᵥ ((Q * H * Qᵀ)⁻¹ *ᵥ (Q *ᵥ v)) = H⁻¹ *ᵥ v := by
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hQt, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]

variable {J : ℕ}

/-- `Q = I + c e_β e_0ᵀ` (the centring at `|k| = N`, `c = 2μ̃_0 log N`); `β` is the last coordinate. -/
def Qc (c : ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := 1 + Matrix.single (Fin.last (J + 1)) 0 c

lemma last_ne_zero' : (Fin.last (J + 1) : Fin (J + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

lemma Qc_mul_inv (c : ℝ) :
    Qc (J := J) c * (1 - Matrix.single (Fin.last (J + 1)) (0 : Fin (J + 2)) c) = 1 := by
  have hne : (0 : Fin (J + 2)) ≠ Fin.last (J + 1) := (last_ne_zero' (J := J)).symm
  have hAA : Matrix.single (Fin.last (J + 1)) (0 : Fin (J + 2)) c *
      Matrix.single (Fin.last (J + 1)) (0 : Fin (J + 2)) c = 0 :=
    Matrix.single_mul_single_of_ne c _ _ _ hne c
  rw [Qc, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  abel

/-- `Q` is invertible. -/
lemma Qc_det (c : ℝ) : IsUnit (Qc (J := J) c).det := by
  have h := congrArg det (Qc_mul_inv (J := J) c)
  rw [det_mul, det_one] at h
  exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one h)

/-- `(Qᵀφ)_i = φ_i + c φ_β [i = 0]`. -/
lemma Qc_transpose_mulVec (c : ℝ) (φ : Fin (J + 2) → ℝ) (i : Fin (J + 2)) :
    ((Qc (J := J) c)ᵀ *ᵥ φ) i = φ i + if i = 0 then c * φ (Fin.last (J + 1)) else 0 := by
  simp only [Qc, transpose_add, transpose_one, transpose_single, add_mulVec, one_mulVec, Pi.add_apply,
    single_mulVec]
  split_ifs <;> simp_all

/-- **The centred one-step expansion**: `θ̂ - θ = Qᵀφ`, `φ = (Q𝓗Qᵀ)⁻¹∑_k (Q∇m_k)(Z_k - m_k(θ) + q_k)`, with
`𝓗^c = ∑_k (Q∇m_k)(Q∇m_k)ᵀ`. -/
theorem gn_step_error_centred (K : Finset ι) (g : ι → Fin (J + 2) → ℝ) (Z mt m q : ι → ℝ)
    (θt θ θh : Fin (J + 2) → ℝ) (c : ℝ)
    (hH : IsUnit (gramOn K g).det)
    (hθh : θh = θt + (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, (Z k - mt k) • g k)
    (htaylor : ∀ k ∈ K, m k = mt k + g k ⬝ᵥ (θ - θt) + q k) :
    θh - θ = (Qc c)ᵀ *ᵥ ((gramOn K fun k => Qc c *ᵥ g k)⁻¹ *ᵥ
      ∑ k ∈ K, (Z k - m k + q k) • (Qc c *ᵥ g k)) := by
  rw [gn_step_error K g Z mt m q θt θ θh hH hθh htaylor, gramOn_mulVec_left]
  have : ∑ k ∈ K, (Z k - m k + q k) • (Qc c *ᵥ g k) = Qc c *ᵥ ∑ k ∈ K, (Z k - m k + q k) • g k := by
    rw [mulVec_sum]; simp only [mulVec_smul]
  rw [this, transpose_mulVec_inv_conj _ _ (Qc_det c)]

end Microergodic.C5b
