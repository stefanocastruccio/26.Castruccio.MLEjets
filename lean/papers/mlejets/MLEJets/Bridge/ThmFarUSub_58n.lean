import MLEJets.Bridge.ThmFarUPaper_58c
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton.LK MLEJets MLEJets.Bridge MLEJets.Far56c MLEJets.MeanE
open MLEJets.FarU58c
open scoped ENNReal
namespace RvG1
variable {q r d : ℕ}

/-- With `m_n = n` for every `n` (settings `quasi`, `noisy` of `FarSet_58c`) there is no mean of rank `r₀ ≥ 1`: clause (c) is empty. -/
theorem no_meanData {N : Type*} {r₀ : ℕ} (hr : 0 < r₀) (D : MeanData (fun n => n) q N r₀) : False := by
  have := D.card 0; omega

/-- The settings of `cor:far` along a sequence of sample sizes `ν_k → ∞`. -/
inductive FarSetSub {Q : ℕ} (iβ : Fin Q) (noise : Option (Fin Q)) (P : Set (Fin Q → ℝ))
    (f : (Fin Q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (p₀ : Fin Q → ℝ) (βlo βhi : ℝ) :
    (m : ℕ → ℕ) → (∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)) → (ℕ → ℝ) → ℝ → (ℕ → ℝ) → Prop
  | mk {m : ℕ → ℕ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)} {L : ℕ → ℝ} {Cmin : ℝ} {κ : ℕ → ℝ}
      (h : FarSet_58c iβ noise P f p₀ βlo βhi m x L Cmin κ) {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) :
      FarSetSub iβ noise P f p₀ βlo βhi (fun k => m (ν k)) (fun k => x (ν k)) (fun k => L (ν k)) Cmin (fun k => κ (ν k))

/-- `FarUHyp_58c` with the setting along a sequence of sample sizes. -/
structure FarUHypSub {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (C : CovData m q (Fin r → ℝ)) (R : L2Rep q (Fin r → ℝ) m X)
    (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (K : Coord_58c q) (noise : Option (Fin (q + r)))
    (f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d))
    (Θ Θ' : Set (Fin q → ℝ)) (H H₁ : Set (Fin r → ℝ)) (L : ℕ → ℝ) (Cmin C₀ : ℝ) (κ : ℕ → ℝ) (P' : Set (Fin (q + r) → ℝ))
    (βlo βhi c Cb : ℝ) : Prop where
  Θc : IsCompact Θ
  mem : K.ϑ0 ∈ Θ
  shear : ∃ Cs : ℝ, ∀ᶠ n in atTop, |K.sh n| ≤ Cs * L n
  link : Link_58c C K noise f x Θ H
  C₀_ge : Cmin ≤ C₀
  U1 : LkFull_57e C R V (near_58c K Θ fun n => C₀ / L n) (near_58c K Θ' fun n => 2 * C₀ / L n) H H₁
  c_pos : 0 < c
  C_pos : 0 < Cb
  bounds : FarSetting (Fin.castAdd r K.iβ) noise P' f βlo βhi c Cb
  sub : prodSet_58c Θ H ⊆ P'
  setting : FarSetSub (Fin.castAdd r K.iβ) noise (prodSet_58c Θ H) f (Fin.append K.ϑ0 C.η₀) βlo βhi m x L Cmin κ

/-- The far bound of a setting. -/
theorem farBd_of_set (hd : 1 ≤ d) {m : ℕ → ℕ} {C : CovData m q (Fin r → ℝ)} {K : Coord_58c q} {noise : Option (Fin (q + r))}
    {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
    {Θ : Set (Fin q → ℝ)} {H : Set (Fin r → ℝ)} {L : ℕ → ℝ} {Cmin : ℝ} {κ : ℕ → ℝ} {P' : Set (Fin (q + r) → ℝ)}
    {βlo βhi c Cb : ℝ} (hΘ : IsCompact Θ) (hH : IsCompact H) (h0 : K.ϑ0 ∈ Θ) (hη : C.η₀ ∈ H) (hc : 0 < c) (hC : 0 < Cb)
    (hS : FarSetting (Fin.castAdd r K.iβ) noise P' f βlo βhi c Cb) (hsub : prodSet_58c Θ H ⊆ P')
    (hset : FarSet_58c (Fin.castAdd r K.iβ) noise (prodSet_58c Θ H) f (Fin.append K.ϑ0 C.η₀) βlo βhi m x L Cmin κ) :
    FarBd_58c C K noise f x Θ H L Cmin κ := by
  cases hset with
  | grid hno hband hDb hDi ht hh =>
    subst hno
    exact farBd_a_58f (hd := hd) (S := hS) (hc := hc) (hC := hC) (hΘ := hΘ) (hH := hH) (hPP := hsub) (h0 := h0) (hη := hη) (hband := hband)
      (hDb := hDb) (hDi := hDi) (ht := ht) (hh := hh)
  | quasi hno hband hdes =>
    subst hno
    exact farBd_b_58f (hd := hd) (S := hS) (hc := hc) (hC := hC) (hΘ := hΘ) (hH := hH) (hPP := hsub) (h0 := h0) (hη := hη) (hband := hband) (hdes := hdes)
  | noisy a hno hσ hband hdes =>
    subst hno
    have := farBd_c_58f (hd := hd) (S := hS) (hc := hc) (hC := hC) (hΘ := hΘ) (hH := hH) (hPP := hsub) (h0 := h0) (hη := hη) (hband := hband)
      (hσ := hσ) (hdes := by simpa only [Fin.append_left] using hdes)
    simpa only [Fin.append_left] using this

/-- A model that only carries `η₀`. -/
def dummy (m : ℕ → ℕ) (η : Fin r → ℝ) : CovData m q (Fin r → ℝ) where
  Sig _ _ _ := 1
  dSig _ _ _ := 0
  η₀ := η
  Sig_pd _ _ _ := Matrix.PosDef.one
  dSig_symm _ _ _ := Matrix.transpose_zero

/-- **`thm:far-U` along any sequence of sample sizes** (`ν = id`: `thm_far_U_paper_58c`). With `ν_k = k + r₀` clause (c) has content in
the settings (b), (c) of `cor:far`. -/
theorem thm_far_U_sub (hd : 1 ≤ d) {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {C : CovData m q (Fin r → ℝ)}
    {R : L2Rep q (Fin r → ℝ) m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {K : Coord_58c q} {noise : Option (Fin (q + r))}
    {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
    {Θ Θ' : Set (Fin q → ℝ)} {H H₁ : Set (Fin r → ℝ)} {L : ℕ → ℝ} {Cmin C₀ : ℝ} {κ : ℕ → ℝ} {P' : Set (Fin (q + r) → ℝ)}
    {βlo βhi c Cb : ℝ} (h : FarUHypSub C R V K noise f x Θ Θ' H H₁ L Cmin C₀ κ P' βlo βhi c Cb) :
    FarUConcl_58c C K noise f x Θ H H₁ L Cmin C₀ κ := by
  have hs := h.U1.all.sets
  have hH : IsCompact H := hs.2.2.2.2.1
  have hη : C.η₀ ∈ H := hs.2.2.2.2.2.2.1
  refine farU_core_58c h.U1 h.C₀_ge ?_ h.link h.Θc h.mem
    (fun n => (continuousOn_SigP h.bounds h.c_pos h.C_pos (x n)).mono h.sub) h.shear
  have hset := h.setting
  have hS := h.bounds
  have hsub := h.sub
  have hΘ := h.Θc
  have h0 := h.mem
  have hc := h.c_pos
  have hC := h.C_pos
  clear h hs
  cases hset with
  | @mk m' x' L' _ κ' hfs ν hν =>
    have hb := farBd_of_set (C := dummy (q := q) m' C.η₀) hd hΘ hH h0 hη hc hC hS hsub hfs
    obtain ⟨B, hB, hLB⟩ := hb.LB
    obtain ⟨cκ, hcκ, B', hfar⟩ := hb.far
    exact ⟨hb.lT.comp hν, hν.eventually hb.Lpos, ⟨B, hB, hν.eventually hLB⟩, hb.κT.comp hν, cκ, hcκ, B', hν.eventually hfar⟩

/-- The hypotheses of the canonical theorem are the case `ν = id`. -/
theorem FarUHypSub.of {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {C : CovData m q (Fin r → ℝ)}
    {R : L2Rep q (Fin r → ℝ) m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {K : Coord_58c q} {noise : Option (Fin (q + r))}
    {f : (Fin (q + r) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {x : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin d)}
    {Θ Θ' : Set (Fin q → ℝ)} {H H₁ : Set (Fin r → ℝ)} {L : ℕ → ℝ} {Cmin C₀ : ℝ} {κ : ℕ → ℝ} {P' : Set (Fin (q + r) → ℝ)}
    {βlo βhi c Cb : ℝ} (h : FarUHyp_58c C R V K noise f x Θ Θ' H H₁ L Cmin C₀ κ P' βlo βhi c Cb) :
    FarUHypSub C R V K noise f x Θ Θ' H H₁ L Cmin C₀ κ P' βlo βhi c Cb :=
  ⟨h.Θc, h.mem, h.shear, h.link, h.C₀_ge, h.U1, h.c_pos, h.C_pos, h.bounds, h.sub, .mk h.setting tendsto_id⟩

/-- **The sets of (U1) are compatible with the coordinates**: hypothesis (P) holds for the images of `Θ_near`, `Θ'_near`, for `Θ` compact with
`ϑ₀` interior, `Θ' ⊇ Θ` open and convex, shear `O(𝓛_n)`, `Δ_n → 0` and `Δ_{n,ββ}𝓛_n → 0`. -/
theorem hypP_near (K : Coord_58c q) {Θ Θ' : Set (Fin q → ℝ)} (hΘ : IsCompact Θ) (h0 : K.ϑ0 ∈ interior Θ) (hΘ' : IsOpen Θ')
    (hcv : Convex ℝ Θ') (hsub : Θ ⊆ Θ') {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {Cs : ℝ} (hsh : ∀ᶠ n in atTop, |K.sh n| ≤ Cs * L n)
    (hΔ : ∀ a, Tendsto (fun n => K.Δ n a) atTop (𝓝 0)) (hΔL : Tendsto (fun n => K.Δ n K.iβ * L n) atTop (𝓝 0)) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {H H₁ : Set (Fin r → ℝ)} {η₀ : Fin r → ℝ} (hH : IsCompact H) (hHv : Convex ℝ H) (hη : η₀ ∈ H) (hH₁ : H₁ ⊆ H) (hH₁c : IsClosed H₁)
    (hH₁n : H₁.Nonempty) :
    HypP (near_58c K Θ fun n => C₀ / L n) (near_58c K Θ' fun n => 2 * C₀ / L n) H H₁ η₀ := by
  -- displacement
  have hdisp : ∀ n (u v : Fin q → ℝ) (T : ℝ), 0 ≤ T → (∀ a, |u a - v a| ≤ T) → ∀ a,
      |phi_58c K n u a - phi_58c K n v a| ≤ ((∑ b, K.Δ n b) + |K.sh n| * K.Δ n K.iβ) * T := by
    intro n u v T hT huv a
    have hΔn : ∀ b, 0 ≤ K.Δ n b := fun b => (K.Δ_pos n b).le
    have e : phi_58c K n u a - phi_58c K n v a = K.Δ n a * (u a - v a) +
        if a = K.iτ then K.sh n * (K.Δ n K.iβ * (u K.iβ - v K.iβ)) else 0 := by
      unfold phi_58c; split_ifs <;> ring
    have h1 : |K.Δ n a * (u a - v a)| ≤ (∑ b, K.Δ n b) * T := by
      rw [abs_mul, abs_of_nonneg (hΔn a)]
      exact mul_le_mul (Finset.single_le_sum (f := fun b => K.Δ n b) (fun b _ => hΔn b) (Finset.mem_univ a)) (huv a) (abs_nonneg _)
        (Finset.sum_nonneg fun b _ => hΔn b)
    have h2 : |if a = K.iτ then K.sh n * (K.Δ n K.iβ * (u K.iβ - v K.iβ)) else 0| ≤ |K.sh n| * K.Δ n K.iβ * T := by
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (hΔn K.iβ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (huv _) (hΔn _)) (abs_nonneg _)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (abs_nonneg _) (hΔn _)) hT
    rw [e, add_mul]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hβ : ∀ n u, phi_58c K n u K.iβ - K.ϑ0 K.iβ = K.Δ n K.iβ * u K.iβ := fun n u => by
    unfold phi_58c; rw [ite_eq_right K.ne.symm]; ring
  have hD : Tendsto (fun n => (∑ b, K.Δ n b) + |K.sh n| * K.Δ n K.iβ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ b, K.Δ n b) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun b _ => hΔ b
    have h2 : Tendsto (fun n => |K.sh n| * K.Δ n K.iβ) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (abs_nonneg _) (K.Δ_pos n _).le)
        (hsh.mono fun n hn => ?_) (by simpa using hΔL.const_mul Cs)
      calc |K.sh n| * K.Δ n K.iβ ≤ Cs * L n * K.Δ n K.iβ := mul_le_mul_of_nonneg_right hn (K.Δ_pos n _).le
        _ = Cs * (K.Δ n K.iβ * L n) := by ring
    simpa using h1.add h2
  -- balls in `U_n`
  have hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ near_58c K Θ (fun n => C₀ / L n) n := by
    intro T
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    have h1 : ∀ᶠ n in atTop, ((∑ b, K.Δ n b) + |K.sh n| * K.Δ n K.iβ) * |T| < ε :=
      (by simpa using hD.mul_const |T| : Tendsto (fun n => ((∑ b, K.Δ n b) + |K.sh n| * K.Δ n K.iβ) * |T|) atTop (𝓝 0)).eventually (gt_mem_nhds hε)
    have h2 : ∀ᶠ n in atTop, K.Δ n K.iβ * L n * |T| < C₀ :=
      (by simpa using hΔL.mul_const |T| : Tendsto (fun n => K.Δ n K.iβ * L n * |T|) atTop (𝓝 0)).eventually (gt_mem_nhds hC₀)
    filter_upwards [h1, h2, hL.eventually_gt_atTop 0] with n h1 h2 h3 u hu
    have hua : ∀ a, |u a| ≤ |T| := fun a => by
      have := (norm_le_pi_norm u a).trans (mem_closedBall_zero_iff.1 hu)
      rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self T)
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by
        have := hdisp n u u |T| (abs_nonneg T) (fun a => by simp) K.iβ
        exact (abs_nonneg _).trans this)).2 fun a => ?_) h1
      have := hdisp n u 0 |T| (abs_nonneg T) (fun a => by simpa using hua a) a
      rw [phi_zero] at this; simpa using this
    · rw [hβ, abs_mul, abs_of_pos (K.Δ_pos n _), lt_div_iff₀ h3]
      calc K.Δ n K.iβ * |u K.iβ| * L n ≤ K.Δ n K.iβ * |T| * L n := by
            have := mul_le_mul_of_nonneg_left (hua K.iβ) (K.Δ_pos n K.iβ).le
            exact mul_le_mul_of_nonneg_right this h3.le
        _ = K.Δ n K.iβ * L n * |T| := by ring
        _ < C₀ := h2
  refine ⟨fun n => ?_, fun T => ?_, hballs, ?_, hH, hHv, hη, Set.Nonempty.intrinsicInterior hHv ⟨η₀, hη⟩, hH₁, hH₁c, hH₁n⟩
  · -- convex
    intro u hu v hv s t hs ht hst
    have e : phi_58c K n (s • u + t • v) = s • phi_58c K n u + t • phi_58c K n v := by
      funext a
      have hst' : t = 1 - s := by linarith
      subst hst'
      simp only [phi_58c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    refine ⟨by rw [e]; exact hcv hu.1 hv.1 hs ht hst, ?_⟩
    have h1 := hu.2; have h2 := hv.2
    rw [hβ] at h1 h2 ⊢
    have h3 : K.Δ n K.iβ * (s • u + t • v) K.iβ = s * (K.Δ n K.iβ * u K.iβ) + t * (K.Δ n K.iβ * v K.iβ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h3]
    have := (convex_ball (0 : ℝ) (2 * C₀ / L n)) (mem_ball_zero_iff.2 h1) (mem_ball_zero_iff.2 h2) hs ht hst
    simpa using this
  · filter_upwards [hballs T, hL.eventually_gt_atTop 0] with n hn h3 u hu
    exact ⟨hsub (hn hu).1, (hn hu).2.trans (by
      show C₀ / L n < 2 * C₀ / L n
      rw [div_lt_div_iff_of_pos_right h3]; linarith)⟩
  · obtain ⟨δ, hδ, hthick⟩ := hΘ.exists_thickening_subset_open hΘ' hsub
    have h2 : ∀ᶠ n in atTop, K.Δ n K.iβ * L n < C₀ := hΔL.eventually (gt_mem_nhds hC₀)
    filter_upwards [hD.eventually (gt_mem_nhds hδ), h2, hL.eventually_gt_atTop 0] with n h1 h2 h3 u hu
    obtain ⟨k, hk, y, hy, hky⟩ := hu
    have huy : ∀ a, |u a - y a| ≤ 1 := fun a => by
      have a1 := hk a; have a2 := hky a
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    refine ⟨hthick (Metric.mem_thickening_iff.2 ⟨_, hy.1, ?_⟩), ?_⟩
    · rw [dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg ?_).2 fun a => ?_) h1
      · exact add_nonneg (Finset.sum_nonneg fun b _ => (K.Δ_pos n b).le) (mul_nonneg (abs_nonneg _) (K.Δ_pos n _).le)
      · simpa using hdisp n u y 1 zero_le_one huy a
    · have h4 := hy.2
      rw [hβ, lt_div_iff₀ h3] at h4 ⊢
      have h5 : |K.Δ n K.iβ * u K.iβ| ≤ |K.Δ n K.iβ * y K.iβ| + K.Δ n K.iβ := by
        have e : K.Δ n K.iβ * u K.iβ = K.Δ n K.iβ * y K.iβ + K.Δ n K.iβ * (u K.iβ - y K.iβ) := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos (K.Δ_pos n _)]
        exact mul_le_of_le_one_right (K.Δ_pos n _).le (huy _)
      have h6 := mul_le_mul_of_nonneg_right h5 h3.le
      rw [add_mul] at h6
      linarith

/-- Along `ν_k = k + r₀` means of rank `r₀` exist for every model, so clause (c) is not empty there. -/
theorem exists_meanData {N : Type*} (r₀ : ℕ) (C : CovData (fun k => k + r₀) q N) : ∃ D : MeanData (fun k => k + r₀) q N r₀, D.C = C := by
  refine ⟨MeanData.mk C (fun k => k) (fun k => Matrix.of fun i j => if i = Fin.natAdd k j then 1 else 0)
    (fun k => Matrix.of fun i j => if i = Fin.castAdd r₀ j then 1 else 0) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => rfl), rfl⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : l = Fin.castAdd r₀ i
    · subst h
      have : Fin.castAdd r₀ i ≠ Fin.natAdd k j := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [this]
    · simp [h]
  · intro u v h
    funext j
    have := congrFun h (Fin.castAdd r₀ j)
    simpa [Matrix.mulVec, dotProduct, Fin.castAdd_inj] using this
  · intro u v h
    funext j
    have := congrFun h (Fin.natAdd k j)
    simpa [Matrix.mulVec, dotProduct, Fin.natAdd_inj] using this
end RvG1
