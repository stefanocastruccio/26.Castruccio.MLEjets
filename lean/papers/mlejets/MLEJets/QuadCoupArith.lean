import Mathlib
import GaussianLean.Quadrature.LatticeSums
import MLEJets.QuadThresholds

/-!
# The exponent arithmetic of the proof of `prop:quad`(a) (class 1)

Paper: `part1.tex`, proof of Proposition `prop:quad`(a): conditions (i), (ii) of Lemma `lem:quadcoup` hold for
`N = h^{-a}`, `a` below the threshold, given the bounds of Lemma `lem:quadleak` on `e_k²` and `η_N`, the lattice bound
`∑_{k ∈ 𝒦_N} |k|^r ≤ C N^{r+d}` and `D_{N,ii} ≥ c N^{d - 2γ_i}` (`≥ c log N` at `γ_i = d/2`).

* `lattice_sum_rpow_le`, `lattice_hsum` (general, in `GaussianLean.Quadrature.LatticeSums`, re-exported here):
  `∑_{k ∈ S} |k|^r ≤ (L/π + 1)^d N^{r+d}` for any finite set `S` of points of `Λ = (2π/L)ℤ^d` with `|k| ≤ N`;
* `condI_le`, `condII_le`: the two generic bounds `(i) ≤ c^{-1/2} C B N^{2β+d/2}`, `(ii) ≤ c^{-1} C η N^{2β}`
  for `e_k² ≤ B` on `𝒦_N`;
* `Dlow_of_log`: `D ≥ c log N` gives `D ≥ c N^{d - 2γ}` eventually at `γ = d/2`;
* **`quadcoup_conditions_iid`**, **`quadcoup_conditions_strat`**: (i) → 0 and (ii) → 0 on designs (I) and (II).

The quantities (i), (ii) are written exactly as in Lemma `lem:quadcoup`:
`(i) = D_{N,ii}^{-1/2} ∑_{k ∈ 𝒦_N} |k|^{2β - γ_i} e_k²`, `(ii) = η_N D_{N,ii}^{-1} ∑_{k ∈ 𝒦_N} |k|^{2β - 2γ_i}`.
The index set of the asymptotics is an arbitrary filter `l` with `h → 0⁺`; design (I) is the case `h = n^{-1/d}`, where
`1/n = h^d`.
-/

open Real Filter Topology Finset
open GaussianLean

namespace MLEJets.Quad

export GaussianLean (lattice_sum_rpow_le lattice_hsum)

/-! ### Generic bounds for (i) and (ii) -/

section Generic

variable {κ : Type*} (S : Finset κ) (nk : κ → ℝ)

/-- **(i), generic bound.** If `D ≥ c N^{d - 2γ}`, `e_k² ≤ B` on `𝒦_N` and `∑ |k|^{2β-γ} ≤ C N^{2β-γ+d}`, then
`D^{-1/2} ∑ |k|^{2β-γ} e_k² ≤ c^{-1/2} C B N^{2β + d/2}`. -/
theorem condI_le (hnk : ∀ k ∈ S, 0 ≤ nk k) (e2 : κ → ℝ) {B D N c C β γ d : ℝ}
    (hN : 0 < N) (hc : 0 < c) (hD : c * N ^ (d - 2 * γ) ≤ D) (he : ∀ k ∈ S, e2 k ≤ B) (hB : 0 ≤ B)
    (hsum : ∑ k ∈ S, nk k ^ (2 * β - γ) ≤ C * N ^ ((2 * β - γ) + d)) :
    D ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S, nk k ^ (2 * β - γ) * e2 k ≤
      c ^ (-(1 / 2 : ℝ)) * C * B * N ^ (2 * β + d / 2) := by
  have hcN : 0 < c * N ^ (d - 2 * γ) := mul_pos hc (rpow_pos_of_pos hN _)
  have hD0 : 0 < D := hcN.trans_le hD
  have hS0 : 0 ≤ ∑ k ∈ S, nk k ^ (2 * β - γ) :=
    Finset.sum_nonneg fun k hk => rpow_nonneg (hnk k hk) _
  have hC : 0 ≤ C * N ^ ((2 * β - γ) + d) := hS0.trans hsum
  have h1 : D ^ (-(1 / 2 : ℝ)) ≤ (c * N ^ (d - 2 * γ)) ^ (-(1 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos hcN hD (by norm_num)
  have h2 : ∑ k ∈ S, nk k ^ (2 * β - γ) * e2 k ≤ B * (C * N ^ ((2 * β - γ) + d)) := by
    calc ∑ k ∈ S, nk k ^ (2 * β - γ) * e2 k ≤ ∑ k ∈ S, nk k ^ (2 * β - γ) * B :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (he k hk) (rpow_nonneg (hnk k hk) _)
      _ = B * ∑ k ∈ S, nk k ^ (2 * β - γ) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * (C * N ^ ((2 * β - γ) + d)) := mul_le_mul_of_nonneg_left hsum hB
  calc D ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S, nk k ^ (2 * β - γ) * e2 k
      ≤ (c * N ^ (d - 2 * γ)) ^ (-(1 / 2 : ℝ)) * (B * (C * N ^ ((2 * β - γ) + d))) :=
        (mul_le_mul_of_nonneg_left h2 (rpow_nonneg (hcN.trans_le hD).le _)).trans
          (mul_le_mul_of_nonneg_right h1 (mul_nonneg hB hC))
    _ = c ^ (-(1 / 2 : ℝ)) * C * B * N ^ (2 * β + d / 2) := by
        rw [mul_rpow hc.le (rpow_nonneg hN.le _), ← rpow_mul hN.le]
        have : N ^ ((d - 2 * γ) * -(1 / 2 : ℝ)) * N ^ ((2 * β - γ) + d) = N ^ (2 * β + d / 2) := by
          rw [← rpow_add hN]; ring_nf
        rw [← this]; ring

/-- **(ii), generic bound.** If `D ≥ c N^{d - 2γ}`, `η ≥ 0` and `∑ |k|^{2β-2γ} ≤ C N^{2β-2γ+d}`, then
`η D^{-1} ∑ |k|^{2β-2γ} ≤ c^{-1} C η N^{2β}`. -/
theorem condII_le {η D N c C β γ d : ℝ} (hN : 0 < N) (hc : 0 < c) (hD : c * N ^ (d - 2 * γ) ≤ D) (hη : 0 ≤ η)
    (hnk : ∀ k ∈ S, 0 ≤ nk k)
    (hsum : ∑ k ∈ S, nk k ^ (2 * β - 2 * γ) ≤ C * N ^ ((2 * β - 2 * γ) + d)) :
    η * D⁻¹ * ∑ k ∈ S, nk k ^ (2 * β - 2 * γ) ≤ c⁻¹ * C * η * N ^ (2 * β) := by
  have hcN : 0 < c * N ^ (d - 2 * γ) := mul_pos hc (rpow_pos_of_pos hN _)
  have hS0 : 0 ≤ ∑ k ∈ S, nk k ^ (2 * β - 2 * γ) :=
    Finset.sum_nonneg fun k hk => rpow_nonneg (hnk k hk) _
  have h1 : D⁻¹ ≤ (c * N ^ (d - 2 * γ))⁻¹ := inv_anti₀ hcN hD
  calc η * D⁻¹ * ∑ k ∈ S, nk k ^ (2 * β - 2 * γ)
      ≤ η * (c * N ^ (d - 2 * γ))⁻¹ * (C * N ^ ((2 * β - 2 * γ) + d)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hη) hsum hS0 (by positivity)
    _ = c⁻¹ * C * η * N ^ (2 * β) := by
        have : (N ^ (d - 2 * γ))⁻¹ * N ^ ((2 * β - 2 * γ) + d) = N ^ (2 * β) := by
          rw [← rpow_neg hN.le, ← rpow_add hN]; ring_nf
        rw [mul_inv, ← this]; ring

end Generic

/-- At the boundary `γ = d/2`, `D ≥ c log N` and `N → ∞` give `D ≥ c N^{d-2γ} = c` eventually. -/
theorem Dlow_of_log {ι : Type*} {l : Filter ι} {N D : ι → ℝ} {c d γ : ℝ} (hc : 0 < c) (hγ : γ = d / 2)
    (hN : Tendsto N l atTop) (hD : ∀ᶠ i in l, c * Real.log (N i) ≤ D i) :
    ∀ᶠ i in l, c * N i ^ (d - 2 * γ) ≤ D i := by
  filter_upwards [hD, hN.eventually_ge_atTop (Real.exp 1)] with i hi hNi
  have h1 : 1 ≤ Real.log (N i) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hNi)]; exact hNi
  have : d - 2 * γ = 0 := by rw [hγ]; ring
  rw [this, rpow_zero, mul_one]; nlinarith

/-! ### Limits of powers of `h` -/

lemma tendsto_rpow_nhdsGT_zero {e : ℝ} (he : 0 < e) :
    Tendsto (fun h : ℝ => h ^ e) (𝓝[>] 0) (𝓝 0) := by
  have := (continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
  rw [zero_rpow he.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `h^e (1 + log(1/h)) → 0` as `h → 0⁺`, `e > 0`. -/
lemma tendsto_rpow_mul_log_nhdsGT_zero {e : ℝ} (he : 0 < e) :
    Tendsto (fun h : ℝ => h ^ e * (1 + Real.log (1 / h))) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_rpow_nhdsGT_zero he
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero he
  have : Tendsto (fun h : ℝ => h ^ e - Real.log h * h ^ e) (𝓝[>] 0) (𝓝 (0 - 0)) := h1.sub h2
  rw [sub_zero] at this
  refine this.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
  dsimp only
  rw [one_div, Real.log_inv]; ring

/-- `h^d (h^{-a})^x = h^{d - a x}`. -/
lemma rpow_mul_Npow {h : ℝ} (hh : 0 < h) (d a x : ℝ) :
    h ^ d * (h ^ (-a)) ^ x = h ^ (d - a * x) := by
  rw [← rpow_mul hh.le, ← rpow_add hh]; ring_nf

/-! ### Design (I) -/

/-- **Proof of `prop:quad`(a), design (I).** Let `h → 0⁺`, `N = h^{-a}` with `0 < a < a_iid`, `0 ≤ γ ≤ d/2`,
`2β > d`, and suppose (Lemma `lem:quadleak`(I), with `1/n = h^d`) `0 ≤ e_k² ≤ C h^d` on `𝒦_N` and
`0 ≤ η_N ≤ C h^d`, the lattice bound `∑_{𝒦_N} |k|^r ≤ C_r N^{r+d}` (`lattice_sum_rpow_le`) and
`D_{N,ii} ≥ c N^{d-2γ}` (from `quad-eq:DN`; `Dlow_of_log` at the boundary). Then conditions (i) and (ii) of
Lemma `lem:quadcoup` hold. -/
theorem quadcoup_conditions_iid {ι κ : Type*} {l : Filter ι} {β d γ a : ℝ} (hd : 0 < d) (hβ : d < 2 * β)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ d / 2) (ha0 : 0 < a) (ha : a < aIid β d)
    {h N D η : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hN : ∀ i, N i = h i ^ (-a))
    (S : ι → Finset κ) (nk : κ → ℝ) (hnk : ∀ i, ∀ k ∈ S i, 0 ≤ nk k)
    (hsum : ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ᶠ i in l, ∑ k ∈ S i, nk k ^ r ≤ C * N i ^ (r + d))
    (hD : ∃ c > 0, ∀ᶠ i in l, c * N i ^ (d - 2 * γ) ≤ D i)
    (e2 : ι → κ → ℝ) (he0 : ∀ i, ∀ k ∈ S i, 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ S i, e2 i k ≤ C * h i ^ d)
    (hη0 : ∀ i, 0 ≤ η i) (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ d) :
    Tendsto (fun i => D i ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S i, nk k ^ (2 * β - γ) * e2 i k) l (𝓝 0) ∧
    Tendsto (fun i => η i * (D i)⁻¹ * ∑ k ∈ S i, nk k ^ (2 * β - 2 * γ)) l (𝓝 0) := by
  obtain ⟨c, hc, hD⟩ := hD
  obtain ⟨C1, hC1⟩ := hsum (2 * β - γ) (by linarith)
  obtain ⟨C2, hC2⟩ := hsum (2 * β - 2 * γ) (by linarith)
  obtain ⟨Ce, hCe⟩ := he
  obtain ⟨Cη, hCη⟩ := hη
  have hpos : ∀ᶠ i in l, 0 < h i := hh (self_mem_nhdsWithin)
  have e1 := iid_exponent_pos hd hβ ha
  have e2' := iid_exponent_pos' hd hβ ha0 ha
  have hlim1 := ((tendsto_rpow_nhdsGT_zero e1).comp hh).const_mul (c ^ (-(1 / 2 : ℝ)) * C1 * |Ce|)
  have hlim2 := ((tendsto_rpow_nhdsGT_zero e2').comp hh).const_mul (c⁻¹ * |C2| * |Cη|)
  rw [mul_zero] at hlim1 hlim2
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1 ?_ ?_
    · filter_upwards [hpos, hD] with i hi hDi
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hD0 : 0 < D i := (mul_pos hc (rpow_pos_of_pos hN0 _)).trans_le hDi
      exact mul_nonneg (rpow_nonneg hD0.le _) (Finset.sum_nonneg fun k hk =>
        mul_nonneg (rpow_nonneg (hnk i k hk) _) (he0 i k hk))
    · filter_upwards [hpos, hD, hC1, hCe] with i hi hDi hC1i hCei
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hB : ∀ k ∈ S i, e2 i k ≤ |Ce| * h i ^ d := fun k hk =>
        (hCei k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg hi.le _))
      refine (condI_le (S i) nk (hnk i) (e2 i) hN0 hc hDi hB (by positivity) hC1i).trans (le_of_eq ?_)
      simp only [Function.comp]
      rw [hN, mul_assoc (c ^ _ * C1), mul_assoc |Ce|, rpow_mul_Npow hi]; ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
    · filter_upwards [hD, hpos] with i hDi hi
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hD0 : 0 < D i := (mul_pos hc (rpow_pos_of_pos hN0 _)).trans_le hDi
      exact mul_nonneg (mul_nonneg (hη0 i) (inv_nonneg.mpr hD0.le))
        (Finset.sum_nonneg fun k hk => rpow_nonneg (hnk i k hk) _)
    · filter_upwards [hpos, hD, hC2, hCη] with i hi hDi hC2i hCηi
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      refine (condII_le (S i) nk hN0 hc hDi (hη0 i) (hnk i)
        (hC2i.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg hN0.le _)))).trans ?_
      have hc2 : 0 ≤ c⁻¹ * |C2| := by positivity
      simp only [Function.comp]
      calc c⁻¹ * |C2| * η i * N i ^ (2 * β) ≤ c⁻¹ * |C2| * (|Cη| * h i ^ d) * N i ^ (2 * β) := by
            gcongr
            exact hCηi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg hi.le _))
        _ = c⁻¹ * |C2| * |Cη| * h i ^ (d - a * (2 * β)) := by
            rw [hN, ← rpow_mul_Npow hi]; ring

/-! ### Design (II) -/

/-- `h^d (h² N² + h^s ℓ) N^x = h^{d+2-a(x+2)} + h^{d+s-ax} ℓ` for `N = h^{-a}`. -/
lemma strat_alg {h : ℝ} (hh : 0 < h) (ℓ d s a x : ℝ) :
    h ^ d * (h ^ 2 * (h ^ (-a)) ^ 2 + h ^ s * ℓ) * (h ^ (-a)) ^ x =
      h ^ (d + 2 - a * (x + 2)) + h ^ (d + s - a * x) * ℓ := by
  have e1 : (h ^ (-a)) ^ 2 = h ^ (-a * 2) := by
    rw [← rpow_natCast, ← rpow_mul hh.le]; norm_num
  have e2 : (h ^ (-a)) ^ x = h ^ (-a * x) := by rw [← rpow_mul hh.le]
  have e3 : h ^ 2 = h ^ (2 : ℝ) := (rpow_two h).symm
  have r1 : h ^ (d + 2 - a * (x + 2)) = h ^ d * h ^ (2 : ℝ) * h ^ (-a * 2) * h ^ (-a * x) := by
    rw [← rpow_add hh, ← rpow_add hh, ← rpow_add hh]; congr 1; ring
  have r2 : h ^ (d + s - a * x) = h ^ d * h ^ s * h ^ (-a * x) := by
    rw [← rpow_add hh, ← rpow_add hh]; congr 1; ring
  rw [e1, e2, e3, r1, r2]; ring

/-- **Proof of `prop:quad`(a), design (II).** Let `h → 0⁺`, `N = h^{-a}` with `0 < a < a_strat`, `0 ≤ γ ≤ d/2`,
`2β > d`, `s = min(2β - d, 2)`, and suppose (Lemma `lem:quadleak`(II)) for `k ∈ 𝒦_N` (so `|k| ≤ N`)
`0 ≤ e_k² ≤ C h^d {min(1, h²|k|²) + h² + δ_Y(h)}`, `0 ≤ η_N ≤ C h^d {h²N² + h² + δ_Y(h)}` and
`0 ≤ δ_Y(h) ≤ C h^s {1 + log(1/h)}^{1{2β-d=2}}`, together with the lattice bound and `D_{N,ii} ≥ c N^{d-2γ}`. Then
conditions (i) and (ii) of Lemma `lem:quadcoup` hold. -/
theorem quadcoup_conditions_strat {ι κ : Type*} {l : Filter ι} {β d γ a : ℝ} (hd : 0 < d) (hβ : d < 2 * β)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ d / 2) (ha0 : 0 < a) (ha : a < aStrat β d)
    {h N D η δ : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hN : ∀ i, N i = h i ^ (-a))
    (S : ι → Finset κ) (nk : κ → ℝ) (hnk : ∀ i, ∀ k ∈ S i, 0 ≤ nk k) (hSN : ∀ i, ∀ k ∈ S i, nk k ≤ N i)
    (hsum : ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ᶠ i in l, ∑ k ∈ S i, nk k ^ r ≤ C * N i ^ (r + d))
    (hD : ∃ c > 0, ∀ᶠ i in l, c * N i ^ (d - 2 * γ) ≤ D i)
    (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∃ C, ∀ᶠ i in l, δ i ≤ C * h i ^ sQ β d *
      (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0))
    (e2 : ι → κ → ℝ) (he0 : ∀ i, ∀ k ∈ S i, 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ S i, e2 i k ≤ C * h i ^ d * (min 1 (h i ^ 2 * nk k ^ 2) + h i ^ 2 + δ i))
    (hη0 : ∀ i, 0 ≤ η i) (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ 2 + δ i)) :
    Tendsto (fun i => D i ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S i, nk k ^ (2 * β - γ) * e2 i k) l (𝓝 0) ∧
    Tendsto (fun i => η i * (D i)⁻¹ * ∑ k ∈ S i, nk k ^ (2 * β - 2 * γ)) l (𝓝 0) := by
  obtain ⟨c, hc, hD⟩ := hD
  obtain ⟨C1, hC1⟩ := hsum (2 * β - γ) (by linarith)
  obtain ⟨C2, hC2⟩ := hsum (2 * β - 2 * γ) (by linarith)
  obtain ⟨Ce, hCe⟩ := he
  obtain ⟨Cη, hCη⟩ := hη
  obtain ⟨Cδ, hCδ⟩ := hδ
  have hs0 := sQ_pos hβ
  have hs2 : sQ β d ≤ 2 := sQ_le_two
  have hpos : ∀ᶠ i in l, 0 < h i := hh self_mem_nhdsWithin
  have hlt1 : ∀ᶠ i in l, h i < 1 := by
    have : Tendsto h l (𝓝 0) := hh.mono_right nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds one_pos)
  set ℓ : ι → ℝ := fun i => 1 + Real.log (1 / h i) with hℓ
  -- the common bound `A_i = h^d (h² N² + h^s ℓ)`
  have hbase : ∀ᶠ i in l, 0 < h i ∧ 1 ≤ ℓ i ∧ h i ^ 2 ≤ h i ^ sQ β d * ℓ i ∧
      δ i ≤ |Cδ| * (h i ^ sQ β d * ℓ i) := by
    filter_upwards [hpos, hlt1, hCδ] with i hi hi1 hδi
    have hl : 1 ≤ ℓ i := by
      simp only [hℓ]
      have : 0 ≤ Real.log (1 / h i) := Real.log_nonneg (by rw [le_div_iff₀ hi]; linarith)
      linarith
    have hhs : h i ^ 2 ≤ h i ^ sQ β d := by
      rw [← rpow_two]; exact rpow_le_rpow_of_exponent_ge hi hi1.le hs2
    have hsp : 0 ≤ h i ^ sQ β d := rpow_nonneg hi.le _
    refine ⟨hi, hl, hhs.trans (le_mul_of_one_le_right hsp hl), hδi.trans ?_⟩
    have hpow : (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0) ≤ ℓ i := by
      split_ifs
      · simp [hℓ]
      · simpa using hl
    calc Cδ * h i ^ sQ β d * (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0)
        ≤ |Cδ| * h i ^ sQ β d * (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hsp)
            (pow_nonneg (le_trans zero_le_one hl) _)
      _ ≤ |Cδ| * h i ^ sQ β d * ℓ i := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = |Cδ| * (h i ^ sQ β d * ℓ i) := by ring
  have E1 := strat_exponent₁_pos hd hβ ha
  have E2 := strat_exponent₂_pos hd hβ ha
  have E1' := strat_exponent₁_pos' hd hβ ha0 ha
  have E2' := strat_exponent₂_pos' hd hβ ha0 ha
  have L1 := (tendsto_rpow_nhdsGT_zero E1).comp hh
  have L2 := (tendsto_rpow_mul_log_nhdsGT_zero E2).comp hh
  have L1' := (tendsto_rpow_nhdsGT_zero E1').comp hh
  have L2' := (tendsto_rpow_mul_log_nhdsGT_zero E2').comp hh
  set K := |Ce| * (2 + |Cδ|) with hK
  set K' := |Cη| * (3 + |Cδ|) with hK'
  have hlim1 := (L1.add L2).const_mul (c ^ (-(1 / 2 : ℝ)) * |C1| * K)
  have hlim2 := (L1'.add L2').const_mul (c⁻¹ * |C2| * K')
  rw [add_zero, mul_zero] at hlim1 hlim2
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1 ?_ ?_
    · filter_upwards [hpos, hD] with i hi hDi
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hD0 : 0 < D i := (mul_pos hc (rpow_pos_of_pos hN0 _)).trans_le hDi
      exact mul_nonneg (rpow_nonneg hD0.le _) (Finset.sum_nonneg fun k hk =>
        mul_nonneg (rpow_nonneg (hnk i k hk) _) (he0 i k hk))
    · filter_upwards [hbase, hD, hC1, hCe] with i ⟨hi, hl, hhs, hδi⟩ hDi hC1i hCei
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hsp : 0 ≤ h i ^ sQ β d := rpow_nonneg hi.le _
      have hhd : 0 ≤ h i ^ d := rpow_nonneg hi.le _
      have hB : ∀ k ∈ S i, e2 i k ≤ K * (h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i)) := by
        intro k hk
        have hm : min 1 (h i ^ 2 * nk k ^ 2) ≤ h i ^ 2 * N i ^ 2 :=
          (min_le_right _ _).trans (by gcongr; exacts [hnk i k hk, hSN i k hk])
        have hinner : min 1 (h i ^ 2 * nk k ^ 2) + h i ^ 2 + δ i ≤
            (2 + |Cδ|) * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i) := by
          have : 0 ≤ h i ^ 2 * N i ^ 2 := by positivity
          have : 0 ≤ h i ^ sQ β d * ℓ i := mul_nonneg hsp (by linarith)
          have : 0 ≤ |Cδ| * (h i ^ 2 * N i ^ 2) := by positivity
          nlinarith
        have hnn : 0 ≤ min 1 (h i ^ 2 * nk k ^ 2) + h i ^ 2 + δ i :=
          add_nonneg (add_nonneg (le_min zero_le_one (by positivity)) (by positivity)) (hδ0 i)
        calc e2 i k ≤ Ce * h i ^ d * (min 1 (h i ^ 2 * nk k ^ 2) + h i ^ 2 + δ i) := hCei k hk
          _ ≤ |Ce| * h i ^ d * (min 1 (h i ^ 2 * nk k ^ 2) + h i ^ 2 + δ i) := by
              gcongr; exact le_abs_self _
          _ ≤ |Ce| * h i ^ d * ((2 + |Cδ|) * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i)) := by gcongr
          _ = _ := by rw [hK]; ring
      have hB0 : 0 ≤ K * (h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i)) := by
        have : 0 ≤ ℓ i := by linarith
        positivity
      refine (condI_le (S i) nk (hnk i) (e2 i) hN0 hc hDi hB hB0
        (hC1i.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg hN0.le _)))).trans (le_of_eq ?_)
      simp only [Function.comp, hℓ]
      rw [hN]
      have := strat_alg hi (1 + Real.log (1 / h i)) d (sQ β d) a (2 * β + d / 2)
      calc c ^ (-(1 / 2 : ℝ)) * |C1| * (K * (h i ^ d * (h i ^ 2 * (h i ^ (-a)) ^ 2 +
            h i ^ sQ β d * (1 + Real.log (1 / h i))))) * (h i ^ (-a)) ^ (2 * β + d / 2)
          = c ^ (-(1 / 2 : ℝ)) * |C1| * K * (h i ^ d * (h i ^ 2 * (h i ^ (-a)) ^ 2 +
            h i ^ sQ β d * (1 + Real.log (1 / h i))) * (h i ^ (-a)) ^ (2 * β + d / 2)) := by ring
        _ = _ := by rw [this]; ring_nf
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
    · filter_upwards [hD, hpos] with i hDi hi
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hD0 : 0 < D i := (mul_pos hc (rpow_pos_of_pos hN0 _)).trans_le hDi
      exact mul_nonneg (mul_nonneg (hη0 i) (inv_nonneg.mpr hD0.le))
        (Finset.sum_nonneg fun k hk => rpow_nonneg (hnk i k hk) _)
    · filter_upwards [hbase, hD, hC2, hCη] with i ⟨hi, hl, hhs, hδi⟩ hDi hC2i hCηi
      have hN0 : 0 < N i := by rw [hN]; exact rpow_pos_of_pos hi _
      have hsp : 0 ≤ h i ^ sQ β d := rpow_nonneg hi.le _
      have hhd : 0 ≤ h i ^ d := rpow_nonneg hi.le _
      have hηb : η i ≤ K' * (h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i)) := by
        have hinner : h i ^ 2 * N i ^ 2 + h i ^ 2 + δ i ≤
            (3 + |Cδ|) * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i) := by
          have : 0 ≤ h i ^ 2 * N i ^ 2 := by positivity
          have : 0 ≤ h i ^ sQ β d * ℓ i := mul_nonneg hsp (by linarith)
          have : 0 ≤ |Cδ| * (h i ^ 2 * N i ^ 2) := by positivity
          nlinarith
        have hnn : 0 ≤ h i ^ 2 * N i ^ 2 + h i ^ 2 + δ i := by have := hδ0 i; positivity
        calc η i ≤ Cη * h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ 2 + δ i) := hCηi
          _ ≤ |Cη| * h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ 2 + δ i) := by gcongr; exact le_abs_self _
          _ ≤ |Cη| * h i ^ d * ((3 + |Cδ|) * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i)) := by gcongr
          _ = _ := by rw [hK']; ring
      refine (condII_le (S i) nk hN0 hc hDi (hη0 i) (hnk i)
        (hC2i.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg hN0.le _)))).trans ?_
      have hc2 : 0 ≤ c⁻¹ * |C2| := by positivity
      have hNp : 0 ≤ N i ^ (2 * β) := rpow_nonneg hN0.le _
      calc c⁻¹ * |C2| * η i * N i ^ (2 * β)
          ≤ c⁻¹ * |C2| * (K' * (h i ^ d * (h i ^ 2 * N i ^ 2 + h i ^ sQ β d * ℓ i))) * N i ^ (2 * β) := by
            gcongr
        _ = c⁻¹ * |C2| * K' * (h i ^ (d + 2 - a * (2 * β + 2)) + h i ^ (d + sQ β d - a * (2 * β)) * ℓ i) := by
            rw [hN, ← strat_alg hi (ℓ i) d (sQ β d) a (2 * β)]; ring
        _ = _ := by simp only [Function.comp, hℓ]

end MLEJets.Quad
