import MLEJets.MaternWitness

/-!
# a design of `n` points for every `n` that satisfies `ass:design` and the whole of `ass:quasi`

`n` points of the grid of side `1/(2m)` in `[0,1]^d`, `m = max{m : m^d ≤ n}`, among them the grid of side `1/m`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology Set MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The point `g/(2m)`. -/
def halfPt_56d (m : ℕ) (g : Fin d → Fin (2 * m)) : E := WithLp.toLp 2 fun i => ((g i : ℕ) : ℝ) / (2 * m)

lemma halfPt_sep_56d {m : ℕ} (hm : 0 < m) {g g' : Fin d → Fin (2 * m)} (h : g ≠ g') :
    1 / (2 * (m : ℝ)) ≤ dist (halfPt_56d m g) (halfPt_56d m g') := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  have ha' : ((g a : ℕ) : ℤ) - ((g' a : ℕ) : ℤ) ≠ 0 := fun h => ha (Fin.ext (by omega))
  have h1 : (1 : ℝ) ≤ |((g a : ℕ) : ℝ) - ((g' a : ℕ) : ℝ)| := by
    have := Int.one_le_abs ha'
    exact_mod_cast this
  have h2 := PiLp.norm_apply_le (halfPt_56d m g - halfPt_56d m g') a
  rw [← dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] at h2
  refine le_trans ?_ h2
  have e : (halfPt_56d m g) a - (halfPt_56d m g') a = (((g a : ℕ) : ℝ) - ((g' a : ℕ) : ℝ)) / (2 * m) := by
    simp only [halfPt_56d]; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma halfPt_mem_56d {m : ℕ} (hm : 0 < m) (g : Fin d → Fin (2 * m)) : halfPt_56d m g ∈ unitCube d := fun i => by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ((g i : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (g i).2.le
  show ((g i : ℕ) : ℝ) / (2 * m) ∈ Icc (0 : ℝ) 1
  exact ⟨by positivity, (div_le_one (by positivity)).2 h⟩

/-- The sublattice of side `1/m`. -/
def dbl_56d {m : ℕ} (g : Fin d → Fin m) : Fin d → Fin (2 * m) := fun i => ⟨2 * (g i : ℕ), by have := (g i).2; omega⟩

lemma dbl_inj_56d {m : ℕ} : Function.Injective (dbl_56d (d := d) (m := m)) := fun g g' h => by
  funext i
  have := congrArg Fin.val (congrFun h i)
  simp only [dbl_56d] at this
  exact Fin.ext (by omega)

lemma dbl_near_56d {m : ℕ} (hm : 0 < m) {z : E} (hz : z ∈ unitCube d) :
    ∃ g : Fin d → Fin m, dist (halfPt_56d m (dbl_56d g)) z ≤ √d / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => ⟨min ⌊z i * m⌋₊ (m - 1), by omega⟩, ?_⟩
  have key : ∀ i, |(halfPt_56d m (dbl_56d fun i => (⟨min ⌊z i * m⌋₊ (m - 1), by omega⟩ : Fin m)) - z) i| ≤ 1 / m := fun i => by
    obtain ⟨h0, h1⟩ := hz i
    have e : (halfPt_56d m (dbl_56d fun i => (⟨min ⌊z i * m⌋₊ (m - 1), by omega⟩ : Fin m)) - z) i =
        (((min ⌊z i * m⌋₊ (m - 1) : ℕ) : ℝ) - z i * m) / m := by
      rw [PiLp.sub_apply]
      show ((2 * (min ⌊z i * m⌋₊ (m - 1)) : ℕ) : ℝ) / (2 * m) - z i = _
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos hm']
    refine div_le_div_of_nonneg_right ?_ hm'.le
    have hx0 : 0 ≤ z i * m := by positivity
    have hx1 : z i * m ≤ m := by nlinarith
    have hf := Nat.floor_le hx0
    have hf2 := Nat.lt_floor_add_one (z i * m)
    rcases min_cases ⌊z i * m⌋₊ (m - 1) with ⟨h, -⟩ | ⟨h, h'⟩
    · rw [h, abs_le]; constructor <;> linarith
    · have h3 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
      have h4 : (m : ℝ) ≤ ⌊z i * m⌋₊ := by exact_mod_cast (by omega : m ≤ ⌊z i * m⌋₊)
      rw [h, h3, abs_le]; constructor <;> linarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  calc √(∑ i, _) ≤ √(∑ _i : Fin d, (1 / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (key i) 2)
    _ = √d / m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]; ring

/-- **`n` points for every `n`, with `ass:design` and both parts of `ass:quasi`** (`K₂ = D = [0,1]^d`). -/
theorem exists_quasi_design_56d (hd : 1 ≤ d) :
    ∃ x : ∀ n : ℕ, Fin n → E, (∀ n, Function.Injective (x n)) ∧ (∀ n j, x n j ∈ unitCube d) ∧
      AssDesign (unitCube d) x ∧
      (∀ᶠ n : ℕ in atTop, ∀ y ∈ unitCube d, ∃ i, dist (x n i) y ≤ (2 * √d) * (n : ℝ) ^ (-(1 / (d : ℝ)))) ∧
      ∀ n (j k : Fin n), j ≠ k → 1 / 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k) := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have step : ∀ n : ℕ, ∃ y : Fin n → E, (∀ j k, j ≠ k → 1 / (2 * (cubeM d n : ℝ)) ≤ dist (y j) (y k)) ∧
      (∀ j, y j ∈ unitCube d) ∧ (1 ≤ n → ∀ z ∈ unitCube d, ∃ i, dist (y i) z ≤ √d / cubeM d n) := fun n => by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun h => by omega⟩
    have hm := cubeM_pos (d := d) hn
    set m := cubeM d n
    obtain ⟨u, hu1, -, hu2⟩ := Finset.exists_subsuperset_card_eq (n := n)
      (Finset.subset_univ ((Finset.univ : Finset (Fin d → Fin m)).image dbl_56d))
      (by rw [Finset.card_image_of_injective _ dbl_inj_56d]; simpa using cubeM_pow_le hd0 n)
      (by
        have h1 := lt_cubeM_succ_pow hd0 n
        have h2 : (m + 1) ^ d ≤ (2 * m) ^ d := Nat.pow_le_pow_left (by omega) d
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        exact h1.le.trans h2)
    let e := u.equivFinOfCardEq hu2
    refine ⟨fun j => halfPt_56d m (e.symm j).1, fun j k hjk => halfPt_sep_56d hm fun h => hjk ?_,
      fun j => halfPt_mem_56d hm _, fun _ z hz => ?_⟩
    · exact e.symm.injective (Subtype.ext h)
    · obtain ⟨g, hg⟩ := dbl_near_56d hm hz
      have hmem : dbl_56d g ∈ u := hu1 (Finset.mem_image_of_mem _ (Finset.mem_univ g))
      exact ⟨e ⟨_, hmem⟩, by simpa using hg⟩
  choose x hsep hmem hfill using step
  have hrp : ∀ n : ℕ, 1 ≤ n → √(d : ℝ) / cubeM d n ≤ (2 * √d) * (n : ℝ) ^ (-(1 / (d : ℝ))) := fun n hn => by
    have h1 := rpow_inv_le_two_cubeM hd0 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : (0 : ℝ) < cubeM d n := by exact_mod_cast cubeM_pos (d := d) hn
    have hp : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn0 _
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_div_iff₀ hm hp]
    have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (d : ℝ))
    linarith
  have hsep' : ∀ n (j k : Fin n), j ≠ k → 1 / 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k) := fun n j k hjk => by
    refine le_trans ?_ (hsep n j k hjk)
    have hn : 1 ≤ n := by have := j.2; omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : (0 : ℝ) < cubeM d n := by exact_mod_cast cubeM_pos (d := d) hn
    have h2 : (cubeM d n : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
      have h3 : ((cubeM d n : ℝ)) ^ (d : ℝ) ≤ n := by
        rw [Real.rpow_natCast]; exact_mod_cast cubeM_pow_le hd0 n
      calc (cubeM d n : ℝ) = ((cubeM d n : ℝ) ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by
            rw [← Real.rpow_mul hm.le, mul_one_div_cancel hdR.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)
    rw [Real.rpow_neg hn0.le, show 1 / (2 * (cubeM d n : ℝ)) = 1 / 2 * (cubeM d n : ℝ)⁻¹ by field_simp]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hm h2) (by norm_num)
  refine ⟨x, fun n j k hjk => ?_, hmem, ?_, ?_, hsep'⟩
  · by_contra hne
    have hn : 1 ≤ n := by have := j.2; omega
    have hm : (0 : ℝ) < cubeM d n := by exact_mod_cast cubeM_pos (d := d) hn
    have h1 := hsep n j k hne
    rw [hjk, dist_self] at h1
    have : 0 < 1 / (2 * (cubeM d n : ℝ)) := by positivity
    linarith
  · intro K _ hK
    refine ⟨fun n => Real.log (2 * √d) / Real.log n,
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnr : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog : 0 < Real.log n := Real.log_pos hnr
    have hsd : 0 < 2 * √(d : ℝ) := by have := Real.sqrt_pos.2 hdR; positivity
    have e : (n : ℝ) ^ (Real.log (2 * √d) / Real.log n) = 2 * √d := by
      rw [Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hlog.ne', Real.exp_log hsd]
    rw [Real.rpow_add (by positivity), e, mul_comm]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := hfill n (by omega) z (interior_subset (hK hz))
    refine (ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact dist_nonneg⟩ i).trans ?_
    rw [dist_comm]
    exact hi.trans (hrp n (by omega))
  · filter_upwards [eventually_ge_atTop 1] with n hn y hy
    obtain ⟨i, hi⟩ := hfill n hn y hy
    exact ⟨i, hi.trans (hrp n hn)⟩

end MLEJets.Bridge
end
