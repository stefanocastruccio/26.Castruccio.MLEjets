import Mathlib

/-!
# Unit-cube covers and their lattice tails

Cube centres `cⱼ` (indexed by `ℕ`) covering a set, with `∑_{‖cⱼ‖ ≥ T} ‖cⱼ‖^{-s} → 0` as `T → ∞` uniformly in the set
(used in the MLE-jets paper, `MLEJets.DeriveScoreTail`, proof of (d), Step 2: `∑_{|u_P| ≥ T} |u_P|^{-s} ≤ CT^{q-s}`).
This file gives the generic lattice facts, for the centres
`k + ½·𝟙` of the unit cubes `k + [0,1]^q`, `k ∈ ℤ^q`, with the sup norm of `Fin q → ℝ`.

## Main results

* `summable_norm_intCast_rpow`: `∑_{k ∈ ℤ^q} ‖k‖^r < ∞` for `r < -q` (Mathlib's `ZLattice.summable_norm_rpow`).
* `cubeCtr`, `tsum_cubeCtr_ne_top`: `∑_{‖cₖ‖ ≥ 1} ‖cₖ‖^{-s} < ∞` for `s > q`.
* `exists_tail_cubeCtr_le`: for `s > q`, `ε > 0` there is `T ≥ 1` with `∑_{‖cₖ‖ ≥ T} ‖cₖ‖^{-s} ≤ ε`.
* `ctrOf`, `exists_norm_sub_ctrOf_le`, `ctrOf_cases`, `tsum_ctrOf_le`: centres indexed by `ℕ` (through
  `Encodable.decode₂`) of the cubes meeting a set `U` (and `0` for the other indices): they cover `U` at sup-distance
  `½`, and their tail sums are bounded by the lattice tail sums (uniformly in `U`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean.TailLattice

open Filter Topology Set
open scoped ENNReal

variable {q : ℕ}

/-- **Lattice sums** (sup norm): `∑_{k ∈ ℤ^q} ‖k‖^r < ∞` for `r < -q`. -/
theorem summable_norm_intCast_rpow {r : ℝ} (hr : r < -(q : ℝ)) :
    Summable (fun k : Fin q → ℤ => ‖(fun i => (k i : ℝ))‖ ^ r) := by
  classical
  set b := Pi.basisFun ℝ (Fin q)
  set L := Submodule.span ℤ (Set.range b)
  set bZ := b.restrictScalars ℤ
  have hrank : Module.finrank ℤ L = q := by
    rw [Module.finrank_eq_card_basis bZ, Fintype.card_fin]
  have hL : Summable fun z : L => ‖z‖ ^ r :=
    ZLattice.summable_norm_rpow L r (by rw [hrank]; exact hr)
  have h1 := (bZ.equivFun.symm.summable_iff).2 hL
  have hpt : ∀ k : Fin q → ℤ, ((bZ.equivFun.symm k : L) : Fin q → ℝ) = fun i => (k i : ℝ) := by
    intro k
    have : ((bZ.equivFun.symm k : L) : Fin q → ℝ) = ∑ i, (k i : ℝ) • b i := by
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul_of_tower, Module.Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]
    rw [this]
    ext i
    simp [b, Finset.sum_apply, Pi.single_apply]
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← hpt k]; rfl

/-- The centre `k + ½·𝟙` of the unit cube `k + [0,1]^q`. -/
noncomputable def cubeCtr (k : Fin q → ℤ) : Fin q → ℝ := fun i => (k i : ℝ) + 1 / 2

/-- `‖k‖ ≤ ‖cₖ‖ + ½`. -/
lemma norm_int_le (k : Fin q → ℤ) : ‖(fun i => (k i : ℝ))‖ ≤ ‖cubeCtr k‖ + 1 / 2 := by
  have e : (fun i => (k i : ℝ)) = cubeCtr k - fun _ => (1 / 2 : ℝ) := by
    ext i; simp [cubeCtr]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp

/-- The terms `‖cₖ‖^{-s}` on `‖cₖ‖ ≥ 1` are dominated by `2^s ‖k‖^{-s}`. -/
lemma term_le {s : ℝ} (hs : 0 < s) (k : Fin q → ℤ) (hk : 1 ≤ ‖cubeCtr k‖) :
    (ENNReal.ofReal ‖cubeCtr k‖ ^ s)⁻¹ ≤ ENNReal.ofReal (2 ^ s * ‖(fun i => (k i : ℝ))‖ ^ (-s)) := by
  set x := ‖cubeCtr k‖
  set y := ‖(fun i => (k i : ℝ))‖
  have hy := norm_int_le k
  have hy0 : 0 ≤ y := norm_nonneg _
  have hx0 : 0 < x := by linarith
  have hxy : y / 2 ≤ x := by
    by_cases h : y ≤ 2
    · linarith
    · linarith
  have hy1 : 0 < y := by
    by_contra h
    push Not at h
    have : y = 0 := le_antisymm h hy0
    -- `k = 0` forces `x = ½`
    have hk0 : ∀ i, (k i : ℝ) = 0 := fun i => by
      have h1 := norm_le_pi_norm (fun i => (k i : ℝ)) i
      rw [Real.norm_eq_abs] at h1
      have h2 : |(k i : ℝ)| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      exact abs_eq_zero.1 h2
    have hx : x ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      simp [cubeCtr, hk0 i]
    linarith
  rw [ENNReal.ofReal_rpow_of_pos hx0, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx0 s)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_neg hx0.le]
  calc x ^ (-s) ≤ (y / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
    _ = 2 ^ s * y ^ (-s) := by
        rw [Real.div_rpow hy0 (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp

/-- `∑_{‖cₖ‖ ≥ 1} ‖cₖ‖^{-s} < ∞` for `s > q`. -/
theorem tsum_cubeCtr_ne_top {s : ℝ} (hs : (q : ℝ) < s) :
    ∑' k : Fin q → ℤ, (if 1 ≤ ‖cubeCtr k‖ then (ENNReal.ofReal ‖cubeCtr k‖ ^ s)⁻¹ else 0) ≠ ⊤ := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg q) hs
  have hsum : Summable fun k : Fin q → ℤ => 2 ^ s * ‖(fun i => (k i : ℝ))‖ ^ (-s) :=
    (summable_norm_intCast_rpow (q := q) (by linarith)).mul_left _
  refine ne_top_of_le_ne_top (b := ∑' k : Fin q → ℤ, ENNReal.ofReal (2 ^ s * ‖(fun i => (k i : ℝ))‖ ^ (-s)))
    ?_ (tsum_le_tsum fun k => ?_)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]; exact ENNReal.ofReal_ne_top
  · split_ifs with hk
    · exact term_le hs0 k hk
    · exact zero_le

/-- **Lattice tail**: for `s > q` and `ε > 0` there is `T ≥ 1` with `∑_{‖cₖ‖ ≥ T} ‖cₖ‖^{-s} ≤ ε`. -/
theorem exists_tail_cubeCtr_le {s : ℝ} (hs : (q : ℝ) < s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧
      ∑' k : Fin q → ℤ, (if T ≤ ‖cubeCtr k‖ then (ENNReal.ofReal ‖cubeCtr k‖ ^ s)⁻¹ else 0) ≤ ε := by
  classical
  set F : (Fin q → ℤ) → ℝ≥0∞ := fun k => if 1 ≤ ‖cubeCtr k‖ then (ENNReal.ofReal ‖cubeCtr k‖ ^ s)⁻¹ else 0
  have hF := ENNReal.tendsto_tsum_compl_atTop_zero (tsum_cubeCtr_ne_top hs)
  obtain ⟨s0, hs0⟩ := (((tendsto_order.1 hF).2 ε hε).and (Eventually.of_forall fun _ => True.intro)).exists
  have h0 : 0 ≤ ∑ k ∈ s0, ‖cubeCtr k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨1 + ∑ k ∈ s0, ‖cubeCtr k‖, by linarith, le_trans ?_ hs0.1.le⟩
  have hsub := tsum_subtype ((s0 : Set (Fin q → ℤ))ᶜ) F
  refine le_trans ?_ (le_of_eq hsub.symm)
  refine tsum_le_tsum fun k => ?_
  split_ifs with hk
  · have hks : k ∉ s0 := by
      intro hk0
      have := Finset.single_le_sum (f := fun k => ‖cubeCtr k‖) (fun k _ => norm_nonneg _) hk0
      linarith
    have hk1 : 1 ≤ ‖cubeCtr k‖ := le_trans (by linarith) hk
    rw [Set.indicator_of_mem (by simpa using hks)]
    simp only [F, hk1, ite_true, le_refl]
  · exact zero_le

/-- The centres indexed by `ℕ`: index `j` decodes (`Encodable.decode₂`) to a lattice point `k`; the centre is `cₖ` if
the cube `k + [0,1]^q` meets `U`, and `0` otherwise. -/
noncomputable def ctrOf (U : Set (Fin q → ℝ)) (j : ℕ) : Fin q → ℝ := by
  classical
  exact match Encodable.decode₂ (Fin q → ℤ) j with
  | some k => if ∃ y ∈ U, ∀ i, (k i : ℝ) ≤ y i ∧ y i ≤ k i + 1 then cubeCtr k else 0
  | none => 0

/-- `ctrOf U j` is `0` or the centre of a cube meeting `U`. -/
lemma ctrOf_cases (U : Set (Fin q → ℝ)) (j : ℕ) :
    ctrOf U j = 0 ∨ ∃ k : Fin q → ℤ, ctrOf U j = cubeCtr k ∧ ∃ y ∈ U, ∀ i, (k i : ℝ) ≤ y i ∧ y i ≤ k i + 1 := by
  classical
  unfold ctrOf
  rcases Encodable.decode₂ (Fin q → ℤ) j with _ | k
  · exact Or.inl rfl
  · simp only
    split_ifs with h
    · exact Or.inr ⟨k, rfl, h⟩
    · exact Or.inl rfl

/-- **Cover**: every `u ∈ U` lies at sup-distance `≤ ½` of some centre `ctrOf U j`. -/
lemma exists_norm_sub_ctrOf_le {U : Set (Fin q → ℝ)} {u : Fin q → ℝ} (hu : u ∈ U) :
    ∃ j, ‖u - ctrOf U j‖ ≤ 1 / 2 := by
  classical
  set k : Fin q → ℤ := fun i => ⌊u i⌋
  have hk : ∀ i, (k i : ℝ) ≤ u i ∧ u i ≤ k i + 1 := fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine ⟨Encodable.encode k, ?_⟩
  have e : ctrOf U (Encodable.encode k) = cubeCtr k := by
    unfold ctrOf
    rw [Encodable.encodek₂]
    simp only
    split_ifs with h
    · rfl
    · exact absurd ⟨u, hu, hk⟩ h
  rw [e]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  simp only [cubeCtr]
  constructor <;> linarith [(hk i).1, Int.lt_floor_add_one (u i)]

/-- **Tail sums over the centres are bounded by the lattice tail sums** (uniformly in `U`), for `T > 0`. -/
lemma tsum_ctrOf_le (U : Set (Fin q → ℝ)) {T s : ℝ} (hT : 0 < T) :
    ∑' j, (if T ≤ ‖ctrOf U j‖ then (ENNReal.ofReal ‖ctrOf U j‖ ^ s)⁻¹ else 0) ≤
      ∑' k : Fin q → ℤ, (if T ≤ ‖cubeCtr k‖ then (ENNReal.ofReal ‖cubeCtr k‖ ^ s)⁻¹ else 0) := by
  classical
  set f : (Fin q → ℝ) → ℝ≥0∞ := fun x => if T ≤ ‖x‖ then (ENNReal.ofReal ‖x‖ ^ s)⁻¹ else 0 with hf
  have hf0 : f 0 = 0 := by simp [hf, not_le.2 hT]
  set G : ℕ → ℝ≥0∞ := fun j => match Encodable.decode₂ (Fin q → ℤ) j with
    | some k => f (cubeCtr k)
    | none => 0 with hG
  have hle : ∀ j, f (ctrOf U j) ≤ G j := by
    intro j
    simp only [hG]
    unfold ctrOf
    rcases Encodable.decode₂ (Fin q → ℤ) j with _ | k
    · simp [hf0]
    · simp only
      split_ifs
      · exact le_rfl
      · rw [hf0]; exact zero_le
  have hGe : ∑' j, G j = ∑' k : Fin q → ℤ, f (cubeCtr k) := by
    rw [← Function.Injective.tsum_eq (Encodable.encode_injective (α := Fin q → ℤ)) (f := G)]
    · refine tsum_congr fun k => ?_
      simp only [hG, Encodable.encodek₂]
    · intro j hj
      simp only [hG, Function.mem_support] at hj
      rcases h : Encodable.decode₂ (Fin q → ℤ) j with _ | k
      · rw [h] at hj; exact absurd rfl hj
      · exact ⟨k, (Encodable.mem_decode₂.1 h)⟩
  exact (tsum_le_tsum hle).trans hGe.le

end GaussianLean.TailLattice
