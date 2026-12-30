import MLEJets.Bridge.FarUCore_58c

/-!
# The three settings of `cor:far` give the far bound with growth

`FarBd_58c` (the far bound for the data and all contrasts, `log m_n → ∞`, `𝓛_n = O(log m_n)`, `κ_n/log m_n → ∞`) in the settings of `cor:far`:
* `farBd_a_58f`: grids, no noise, `𝓛 = log(1/h)`, `C_min = 1`;
* `farBd_b_58f`: quasi-uniform designs, no noise, `𝓛 = d⁻¹log n`, `C_min = 2`;
* `farBd_c_58f`: measurement error, `𝓛 = log N_n`, `N_n = n^{1/(2β₀)}`, `C_min = 2`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Far56c
open scoped ENNReal

namespace MLEJets.FarU58c

variable {q r d : ℕ}

lemma mem_prodSet_58f {Θ : Set (Fin q → ℝ)} {H : Set (Fin r → ℝ)} {ϑ : Fin q → ℝ} {η : Fin r → ℝ} (h1 : ϑ ∈ Θ) (h2 : η ∈ H) :
    Fin.append ϑ η ∈ prodSet_58c Θ H := ⟨ϑ, h1, η, h2, rfl⟩

/-- `CL^e ≤ e^L` for large `L`. -/
lemma pow_le_exp_58f (C e : ℝ) : ∀ᶠ y : ℝ in atTop, C * y ^ e ≤ Real.exp y := by
  have h := (tendsto_exp_mul_div_rpow_atTop e 1 one_pos).eventually_ge_atTop C
  filter_upwards [h, eventually_gt_atTop 0] with y h1 h2
  rw [one_mul, le_div_iff₀ (Real.rpow_pos_of_pos h2 e)] at h1
  exact h1

/-- `FarBd_58c` from the bound with a prefactor `≤ m^B` and `κ ≥ c₀e^𝓛𝓛^{-e}`, `𝓛` comparable to `log m`. -/
theorem farBd_mk_58f {m : ℕ → ℕ} {C : CovData m q (Fin r → ℝ)} {K : Coord_58c q} {noise : Option (Fin (q + r))}
    {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
    {Θ : Set (Fin q → ℝ)} {H : Set (Fin r → ℝ)} {L : ℕ → ℝ} {Cm : ℝ} {κ : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {A B c₀ e B' : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (h1 : ∀ᶠ n in atTop, Real.log (m n) ≤ A * L n)
    (h2 : ∀ᶠ n in atTop, L n ≤ B * Real.log (m n)) (hκ : ∀ᶠ n in atTop, c₀ * Real.exp (L n) * L n ^ (-e) ≤ κ n)
    {pre : ℕ → ℝ} (hpre : ∀ᶠ n in atTop, pre n ≤ Real.exp (B' * Real.log (m n)))
    (hfar : ∃ cκ > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      pC (SigP noise f (x n)) (Fin.append K.ϑ0 C.η₀) (Pfar (Fin.castAdd r K.iβ) (prodSet_58c Θ H) (Fin.append K.ϑ0 C.η₀) Cm (L n)) t ≤
        ENNReal.ofReal (pre n * Real.exp (t / 2 - cκ * κ n))) :
    FarBd_58c C K noise f x Θ H L Cm κ := by
  have hlog0 : ∀ n, 0 ≤ Real.log (m n) := fun n => Real.log_natCast_nonneg _
  have hlow : ∀ᶠ n in atTop, L n / (B + 1) ≤ Real.log (m n) := by
    filter_upwards [h2] with n hn
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hlog0 n]
  have hlT : Tendsto (fun n => Real.log (m n)) atTop atTop :=
    tendsto_atTop_mono' atTop hlow (hL.atTop_div_const (by linarith))
  refine ⟨hlT, hL.eventually_gt_atTop 0, ⟨B, hB, h2⟩, ?_, ?_⟩
  · have h3 : Tendsto (fun n => c₀ / A * (Real.exp (1 * L n) / L n ^ (e + 1))) atTop atTop :=
      ((tendsto_exp_mul_div_rpow_atTop (e + 1) 1 one_pos).comp hL).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ h3
    filter_upwards [h1, hκ, hL.eventually_gt_atTop 0, hlT.eventually_gt_atTop 0] with n a1 a2 a3 a4
    have hp : 0 < L n ^ e := Real.rpow_pos_of_pos a3 e
    rw [le_div_iff₀ a4]
    refine le_trans ?_ a2
    have e1 : c₀ / A * (Real.exp (1 * L n) / L n ^ (e + 1)) * (A * L n) = c₀ * Real.exp (L n) * L n ^ (-e) := by
      rw [Real.rpow_add a3, Real.rpow_one, Real.rpow_neg a3.le, one_mul]; field_simp
    rw [← e1]
    exact mul_le_mul_of_nonneg_left a1 (by positivity)
  · obtain ⟨cκ, hcκ, h⟩ := hfar
    refine ⟨cκ, hcκ, B', ?_⟩
    filter_upwards [h, hpre] with n hn hp t ht
    refine (hn t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_sub_assoc, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

variable {K : Coord_58c q} {P' : Set (Fin (q + r) → ℝ)} {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c Cb : ℝ}
  {Θ : Set (Fin q → ℝ)} {H : Set (Fin r → ℝ)} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- **`cor:far`(a), grids.** -/
theorem farBd_a_58f (hd : 1 ≤ d) (S : FarSetting (Fin.castAdd r K.iβ) none P' f βlo βhi c Cb) (hc : 0 < c) (hC : 0 < Cb)
    (hΘ : IsCompact Θ) (hH : IsCompact H) (hPP : prodSet_58c Θ H ⊆ P') (h0 : K.ϑ0 ∈ Θ)
    {nn : ℝ → ℕ} {t : ∀ h, Fin (nn h) → EuclideanSpace ℝ (Fin d)} {h : ℕ → ℝ} {C : CovData (fun k => nn (h k)) q (Fin r → ℝ)}
    (hη : C.η₀ ∈ H) (hband : BandGrid (Fin.castAdd r K.iβ) (prodSet_58c Θ H) f (Fin.append K.ϑ0 C.η₀))
    (hDb : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (ht : ∀ᶠ h in 𝓝[>] 0, IsGrid D h (t h))
    (hh : Tendsto h atTop (𝓝[>] 0)) :
    FarBd_58c C K none f (fun k => t (h k)) Θ H (fun k => Real.log (1 / h k)) 1
      (fun k => nn (h k) / Real.log (1 / h k) ^ (2 * d + 2)) := by
  obtain ⟨cκ, hcκ, CN, hCN, hb⟩ := cor_far_a_57c hd S hc hC (compact_prodSet hΘ hH) hPP (mem_prodSet_58f h0 hη) hband le_rfl hDb hDi ht
  obtain ⟨cn, hcn, h₀, hh₀, Hlo⟩ := grid_card_lower hDi
  obtain ⟨Cn, hCn, Hhi⟩ := grid_card_upper hDb
  have hL : Tendsto (fun k => Real.log (1 / h k)) atTop atTop := tendsto_logInv.comp hh
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : ∀ᶠ k in atTop, 0 < h k := hh.eventually self_mem_nhdsWithin
  have hsm : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, h k ≤ ε := fun ε hε =>
    hh.eventually ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hε)))
  have hlo : ∀ᶠ k in atTop, cn * Real.exp (d * Real.log (1 / h k)) ≤ (nn (h k) : ℝ) := by
    filter_upwards [hh.eventually ht, hpos, hsm h₀ hh₀] with k a1 a2 a3
    have := Hlo (h k) a2 a3 _ _ a1
    rwa [← exp_logInv a2, ← Real.exp_nat_mul] at this
  have hhi : ∀ᶠ k in atTop, (nn (h k) : ℝ) ≤ Cn * Real.exp (d * Real.log (1 / h k)) := by
    filter_upwards [hh.eventually ht, hpos, hsm 1 one_pos] with k a1 a2 a3
    have := Hhi (h k) a2 a3 _ _ a1
    rwa [← exp_logInv a2, ← Real.exp_nat_mul] at this
  have h2 : ∀ᶠ k in atTop, Real.log (1 / h k) ≤ 2 * Real.log (nn (h k)) := by
    filter_upwards [hlo, hL.eventually_ge_atTop (2 * |Real.log cn|)] with k a1 a2
    have := Real.log_le_log (mul_pos hcn (Real.exp_pos _)) a1
    rw [Real.log_mul hcn.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have a3 := neg_abs_le (Real.log cn)
    have a4 : 0 ≤ Real.log (1 / h k) := le_trans (by positivity) a2
    nlinarith
  refine farBd_mk_58f (A := d + 1) (B := 2) (c₀ := cn) (e := ((2 * d + 2 : ℕ) : ℝ)) (B' := 2) hL (by positivity) (by norm_num) hcn ?_ h2 ?_
    (pre := fun k => CN * Real.log (1 / h k) ^ ((2 * d + 3) * (q + r))) ?_ ⟨cκ, hcκ, hh.eventually hb⟩
  · filter_upwards [hlo, hhi, hL.eventually_ge_atTop |Real.log Cn|] with k a0 a1 a2
    have hn : (0 : ℝ) < nn (h k) := lt_of_lt_of_le (mul_pos hcn (Real.exp_pos _)) a0
    have := Real.log_le_log hn a1
    rw [Real.log_mul hCn.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith [le_abs_self (Real.log Cn)]
  · filter_upwards [hlo, hL.eventually_gt_atTop 0] with k a1 a2
    rw [Real.rpow_neg a2.le, Real.rpow_natCast, div_eq_mul_inv (nn (h k) : ℝ)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ a1) (inv_nonneg.2 (pow_nonneg a2.le _))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hcn.le
    nlinarith
  · filter_upwards [hL.eventually (pow_le_exp_58f CN (((2 * d + 3) * (q + r) : ℕ) : ℝ)), h2] with k a1 a2
    rw [Real.rpow_natCast] at a1
    exact a1.trans (Real.exp_le_exp.2 a2)

/-- **`cor:far`(b), quasi-uniform designs.** -/
theorem farBd_b_58f (hd : 1 ≤ d) (S : FarSetting (Fin.castAdd r K.iβ) none P' f βlo βhi c Cb) (hc : 0 < c) (hC : 0 < Cb)
    (hΘ : IsCompact Θ) (hH : IsCompact H) (hPP : prodSet_58c Θ H ⊆ P') (h0 : K.ϑ0 ∈ Θ)
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} {C : CovData (fun n => n) q (Fin r → ℝ)} (hη : C.η₀ ∈ H)
    (hband : BandK (Fin.castAdd r K.iβ) (prodSet_58c Θ H) f (Fin.append K.ϑ0 C.η₀)) (hdes : QuasiDesign D ∅ x) :
    FarBd_58c C K none f x Θ H (fun n => 1 / d * Real.log n) 2
      (fun n => n * (1 / d * Real.log n) ^ (-((kap1 d βlo + 2) * d) - 2)) := by
  obtain ⟨cκ, hcκ, CN, hCN, hb⟩ := cor_far_b_57c hd S hc hC (compact_prodSet hΘ hH) hPP (mem_prodSet_58f h0 hη) hband le_rfl hdes
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => 1 / (d : ℝ) * Real.log n) atTop atTop := hlog.const_mul_atTop (by positivity)
  have hle : ∀ n : ℕ, 1 / (d : ℝ) * Real.log n ≤ 1 * Real.log n := fun n =>
    mul_le_mul_of_nonneg_right (by rw [div_le_one hd0]; exact hd1) (Real.log_natCast_nonneg n)
  refine farBd_mk_58f (A := d) (B := 1) (c₀ := 1) (e := (kap1 d βlo + 2) * d + 2) (B' := 1) hL hd0 zero_le_one one_pos
    (Eventually.of_forall fun n => le_of_eq (by field_simp)) (Eventually.of_forall hle) ?_
    (pre := fun n => CN * (1 / d * Real.log n) ^ (kap3 d βlo * ((q + r : ℕ) : ℝ))) ?_ ⟨cκ, hcκ, hb⟩
  · filter_upwards [eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with n hn h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_mul, show -((kap1 d βlo + 2) * d + 2) = -((kap1 d βlo + 2) * d) - 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1.le _)
    calc _ ≤ Real.exp (1 * Real.log n) := Real.exp_le_exp.2 (hle n)
      _ = n := by rw [one_mul, Real.exp_log hn']
  · filter_upwards [hL.eventually (pow_le_exp_58f CN (kap3 d βlo * ((q + r : ℕ) : ℝ)))] with n h1
    exact h1.trans (Real.exp_le_exp.2 (hle n))

/-- **`cor:far`(c), measurement error**, the noise variance the coordinate `a` of `p`. -/
theorem farBd_c_58f (hd : 1 ≤ d) {a : Fin (q + r)} (S : FarSetting (Fin.castAdd r K.iβ) (some a) P' f βlo βhi c Cb) (hc : 0 < c)
    (hC : 0 < Cb) (hΘ : IsCompact Θ) (hH : IsCompact H) (hPP : prodSet_58c Θ H ⊆ P')
    (h0 : K.ϑ0 ∈ Θ) {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} {C : CovData (fun n => n) q (Fin r → ℝ)} (hη : C.η₀ ∈ H)
    (hσ : ∀ p ∈ prodSet_58c Θ H, 0 < p a)
    (hband : BandK (Fin.castAdd r K.iβ) (prodSet_58c Θ H) f (Fin.append K.ϑ0 C.η₀))
    (hdes : FillDesign D ∅ x ∨ ∃ (K₁ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ), IsCompact K₁ ∧
      2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d ∧ NlRegDesign D K₁ (K.ϑ0 K.iβ) m x) :
    FarBd_58c C K (some a) f x Θ H (fun n => Real.log ((n : ℝ) ^ (1 / (2 * K.ϑ0 K.iβ)))) 2
      (fun n => ((n : ℝ) ^ (1 / (2 * K.ϑ0 K.iβ))) ^ d *
        Real.log ((n : ℝ) ^ (1 / (2 * K.ϑ0 K.iβ))) ^ (-((kap1 d βlo + 2) * d) - 2)) := by
  have hp : (Fin.append K.ϑ0 C.η₀ : Fin (q + r) → ℝ) (Fin.castAdd r K.iβ) = K.ϑ0 K.iβ := Fin.append_left _ _ _
  obtain ⟨cκ, hcκ, CN, hCN, hb⟩ := cor_far_c_57c hd S hc hC (compact_prodSet hΘ hH) hPP hσ (mem_prodSet_58f h0 hη) hband le_rfl
    (by rw [hp]; exact hdes)
  have hβ : (d : ℝ) < 2 * K.ϑ0 K.iβ := by
    have h1 := (S.range _ (hPP (mem_prodSet_58f h0 hη))).1
    rw [hp] at h1; linarith [S.βlo_gt]
  rw [hp] at hb
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set b := 2 * K.ϑ0 K.iβ with hbdef
  have hb0 : 0 < b := by linarith
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have eL : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) ^ (1 / b)) = 1 / b * Real.log n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.log_rpow (by exact_mod_cast hn) _
  have hL : Tendsto (fun n : ℕ => Real.log ((n : ℝ) ^ (1 / b))) atTop atTop :=
    (hlog.const_mul_atTop (by positivity : 0 < 1 / b)).congr' (eL.mono fun n h => h.symm)
  refine farBd_mk_58f (A := b) (B := 1 / b) (c₀ := 1) (e := (kap1 d βlo + 2) * d + 2) (B' := CN) hL hb0 (by positivity) one_pos
    (eL.mono fun n h => le_of_eq (by rw [h]; field_simp)) (eL.mono fun n h => h.le) ?_
    (pre := fun n => (n : ℝ) ^ CN) ?_ ⟨cκ, hcκ, hb⟩
  · filter_upwards [eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with n hn h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hN : 0 < (n : ℝ) ^ (1 / b) := Real.rpow_pos_of_pos hn' _
    rw [one_mul, show -((kap1 d βlo + 2) * d + 2) = -((kap1 d βlo + 2) * d) - 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1.le _)
    rw [Real.exp_log hN]
    have h2 : 1 ≤ (n : ℝ) ^ (1 / b) := by
      rw [← Real.exp_log hN]; exact Real.one_le_exp h1.le
    exact le_self_pow₀ h2 (by omega)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_def_of_pos hn', mul_comm]

end MLEJets.FarU58c
