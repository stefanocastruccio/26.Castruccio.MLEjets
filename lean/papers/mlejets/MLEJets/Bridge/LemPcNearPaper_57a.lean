import MLEJets.Bridge.PcNearAll_57a
import MLEJets.Bridge.BoundsSRaw_56a
import MLEJets.Bridge.BoundsSConv_56n
import MLEJets.Bridge.FoldExpC2_57a

/-!
# `lem:pc-near`: the near region (57a)

`lem_pc_near_paper_57a`. The model at the local parameter `u` is the law of the grid data under the raw jet
`ϑ(u) = jetPt u`, `ϑ(u)ᶜ = ϑ₀ᶜ + Δ_hu`; `centU x₀ Θ h Δ n = {u : ϑ(u) ∈ Θ}`; `P3near … C S` is `S ∩ {|β-β₀| < C/log(1/h)}`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density
open P3Model P3Grid

variable {p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-! ### Trivial nuisance -/

theorem assHSU_zero_57a (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    AssHSU (r := 0) (fun _ => L) x₀ U γ Set.univ Set.univ 0 (d / 2 + 1) 0 (fun _ _ _ => 0) (fun _ _ _ _ => 0) where
  toAssHS := assHS_zero hE hF hLS
  second_unif := by obtain ⟨C, hC⟩ := hF.second; exact ⟨C, fun _ _ => hC⟩
  grad_unif := by obtain ⟨C, hC⟩ := hF.grad; exact ⟨C, fun _ _ => hC⟩

theorem assH2S_zero_57a : AssH2S (r := 0) (fun _ => L) U Set.univ (d / 2 + 1) 0 (fun _ _ _ => 0) (fun _ _ _ => 0) where
  hasDeriv _ _ _ _ _ := hasFDerivAt_const _ _
  C2_nonneg := le_rfl
  bd _ _ _ _ _ := by simp

/-! ### `u ↦ f_{ϑ(u),h}(ω)` is `C²` -/

/-- `u ↦ ϑ(u)`, as an affine map of the coordinates. -/
theorem jetPt_affine_57a (x₀ : Jet p) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (t : Fin (p + 2) → ℝ) :
    jetPt_56a x₀ h Δ n (WithLp.toLp 2 t) =
      x₀ + centLinCLM (h n) ((ContinuousLinearMap.pi fun b => Δ n b • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (p + 2) => ℝ) b) t) := by
  have h1 := cent_add_smul (p := p) x₀.2.2 (h n) (ofJet x₀) (WithLp.toLp 2 fun b => Δ n b * t b) 1
  rw [one_smul, one_smul, cent_ofJet] at h1
  exact h1

lemma ck_le_one_57a (a : Fin (p + 2)) : ck a ≤ 1 := by
  refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun j => ?_) b) a
  · rw [ck_tau]; exact zero_le_one
  · rw [ck_beta]
  · rw [ck_theta]; exact zero_le_one

/-- `‖D‖ ≤ ∑_a‖D e_a‖` (sup norm on `ℝ^q`). -/
lemma clm_norm_le_sum_57a {q : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (D : (Fin q → ℝ) →L[ℝ] W) :
    ‖D‖ ≤ ∑ a, ‖D (Pi.single a 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg _)

/-- `∂_u∂_vf = D²f(u,v)` for `f` of class `C²` on an open set. -/
lemma dirD2_eq_57a {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → ℝ} {S : Set W} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S) {x : W} (hx : x ∈ S) (u v : W) : dirD2_56a f x u v = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd : ∀ y ∈ S, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hS.mem_nhds hy)).differentiableAt (by norm_num)
  have h1 : (fun t : ℝ => dirD_56a f (x + t • u) v) =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • u) v :=
    ((line_tendsto_56a x u).eventually (hS.mem_nhds hx)).mono fun t ht => dirD_eq_56a (hd _ ht) v
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hS.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    simpa using hc.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h3 : dirD_56a (fun y => fderiv ℝ f y v) x u = _ := dirD_eq_56a h2.differentiableAt u
  unfold dirD2_56a
  rw [h1.deriv_eq]
  refine h3.trans ?_
  rw [h2.fderiv]; rfl

set_option maxHeartbeats 1600000 in
theorem contDiffOn_foldJet_57a (hF : AssF L x₀ U γ) (hU : IsOpen U) (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (hK : centAssKi L U γ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) :
    ContDiffOn ℝ 2 (fun t : Fin (p + 2) → ℝ => foldSum h (fun η => Real.exp (L (cent x₀.2.2 h (WithLp.toLp 2 t)) η)) ω)
      {t | cent x₀.2.2 h (WithLp.toLp 2 t) ∈ U} := by
  set S : Set (Fin (p + 2) → ℝ) := {t | cent x₀.2.2 h (WithLp.toLp 2 t) ∈ U}
  have hcd : ContDiff ℝ 2 (fun t : Fin (p + 2) → ℝ => cent x₀.2.2 h (WithLp.toLp 2 t)) := by
    have : (fun t : Fin (p + 2) → ℝ => cent x₀.2.2 h (WithLp.toLp 2 t)) = fun t => cent x₀.2.2 h 0 + centLinCLM h t :=
      funext fun t => cent_toLp_eq x₀.2.2 h t
    rw [this]; exact contDiff_const.add (centLinCLM h).contDiff
  have hS : IsOpen S := hU.preimage hcd.continuous
  set ℓ : (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ℝ := fun t η => L (cent x₀.2.2 h (WithLp.toLp 2 t)) η
  have hℓ : ∀ η, ContDiffOn ℝ 2 (fun t => ℓ t η) S := fun η => (hF.smooth η).comp hcd.contDiffOn fun t ht => ht
  have hline : ∀ (t : Fin (p + 2) → ℝ) (s : ℝ) (a : Fin (p + 2)), cent x₀.2.2 h (WithLp.toLp 2 (t + s • Pi.single a 1)) =
      cent x₀.2.2 h (WithLp.toLp 2 t) + s • centLin h (EuclideanSpace.single a 1) := fun t s a => by
    rw [cent_toLp_eq, map_add, map_smul, centLinCLM_single, ← add_assoc, ← cent_toLp_eq]
  have e1 : ∀ t a η, dirD_56a (fun t => ℓ t η) t (Pi.single a 1) =
      pd L (cent x₀.2.2 h (WithLp.toLp 2 t)) (centLin h (EuclideanSpace.single a 1)) η := fun t a η => by
    unfold dirD_56a pd
    simp only [ℓ, hline]
  have e2 : ∀ t a b η, dirD2_56a (fun t => ℓ t η) t (Pi.single b 1) (Pi.single a 1) =
      pd2 L (cent x₀.2.2 h (WithLp.toLp 2 t)) (centLin h (EuclideanSpace.single b 1))
        (centLin h (EuclideanSpace.single a 1)) η := fun t a b η => by
    unfold dirD2_56a pd2
    simp only [e1, hline]
  obtain ⟨A₁, hA₁, hp1⟩ := abs_pd_centLin_le hF hU hLS
  obtain ⟨A₂, hA₂, hp2⟩ := abs_pd2_centLin_le hF hU hLS
  have hγ := cgam_nonneg fun j => (hF.order j).1
  obtain ⟨⟨βm, hβm, hβ⟩, ⟨c, C, hc, hCb⟩, -, -⟩ := hK
  refine contDiffOn_fold_exp_57a hS hℓ hh hh1 (fun t₀ ht₀ => ⟨⟨C, 2 * (cent x₀.2.2 h (WithLp.toLp 2 t₀)).2.2, ?_, fun η => ?_⟩, ?_⟩) ω
  · linarith [hβ _ ht₀]
  · have hC : 0 ≤ C := by
      have h1 := (Real.exp_pos _).le.trans (hCb _ ht₀ 0).2
      by_contra hneg
      have h2 : 0 < (1 + Partials19b.eNorm (0 : Fin d → ℝ)) ^ (-2 * (cent x₀.2.2 h (WithLp.toLp 2 t₀)).2.2) :=
        Real.rpow_pos_of_pos (by linarith [eNorm_nonneg (0 : Fin d → ℝ)]) _
      exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hneg) h2))
    refine (hCb _ ht₀ η).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [show -2 * (cent x₀.2.2 h (WithLp.toLp 2 t₀)).2.2 = -(2 * (cent x₀.2.2 h (WithLp.toLp 2 t₀)).2.2) by ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_eNorm η])
      (by linarith [hβ _ ht₀, Nat.cast_nonneg (α := ℝ) d])
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hS t₀ ht₀
    refine ⟨ρ, hρ, hsub, ∑ _a : Fin (p + 2), A₁ + ∑ _a : Fin (p + 2), ∑ _b : Fin (p + 2), A₂, by positivity, fun t ht η => ?_⟩
    have htS := hsub ht
    have hl := one_le_lamH h η
    have hl2 : 1 ≤ lamH h η ^ 2 := one_le_pow₀ hl
    have hw : ∀ g : ℝ, 0 ≤ g → GaussianLean.wEnv g η ≤ 1 := fun g hg => GaussianLean.wEnv_le_one hg η
    have hd : DifferentiableAt ℝ (fun t => ℓ t η) t := ((hℓ η).contDiffAt (hS.mem_nhds htS)).differentiableAt (by norm_num)
    have b1 : ∀ a, ‖fderiv ℝ (fun t => ℓ t η) t (Pi.single a 1)‖ ≤ A₁ * lamH h η := fun a => by
      rw [← dirD_eq_56a hd, e1, Real.norm_eq_abs]
      refine (hp1 h hh _ htS a η).trans ?_
      have h1 : lamH h η ^ ck a ≤ lamH h η := by
        have : ck a ≤ 1 := ck_le_one_57a a
        exact (pow_le_pow_right₀ hl this).trans (pow_one _).le
      calc A₁ * GaussianLean.wEnv (cgam γ a) η * lamH h η ^ ck a ≤ A₁ * 1 * lamH h η :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hw _ (hγ a)) hA₁) h1 (by positivity) (by positivity)
        _ = _ := by ring
    have b2 : ∀ b a, ‖fderiv ℝ (fderiv ℝ fun t => ℓ t η) t (Pi.single b 1) (Pi.single a 1)‖ ≤ A₂ * lamH h η ^ 2 := fun b a => by
      rw [← dirD2_eq_57a hS (hℓ η) htS, e2, Real.norm_eq_abs]
      refine (hp2 h _ htS a b η).trans (mul_le_mul_of_nonneg_left ((hw _ (add_nonneg (hγ a) (hγ b))).trans hl2) hA₂)
    have p1 : 0 ≤ ∑ _a : Fin (p + 2), A₁ := by positivity
    have p2 : 0 ≤ ∑ _a : Fin (p + 2), ∑ _b : Fin (p + 2), A₂ := by positivity
    refine ⟨?_, ?_⟩
    · refine (clm_norm_le_sum_57a _).trans ((Finset.sum_le_sum fun a _ => b1 a).trans ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · refine (clm_norm_le_sum_57a _).trans ((Finset.sum_le_sum fun b _ =>
        (clm_norm_le_sum_57a _).trans (Finset.sum_le_sum fun a _ => b2 b a)).trans ?_)
      simp only [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-! ### The model is the law of the grid data -/

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}

/-- The covariance of the unclipped model at `u` with `ϑ(u) ∈ U` is that of the grid data under `f_{ϑ(u)}`. -/
theorem centNuisCovU_Sig_true_57a {r : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r}
    {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (Δ : ℕ → Fin (p + 2) → ℝ)
    (noise : Option (Fin (p + 2))) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (n : ℕ) {u : P3Vec (p + 2)} (hu : jetPt_56a x₀ h Δ n u ∈ U) {e : P3Vec r}
    (he : e ∈ H) :
    gridSig_56a h m (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) n =
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u e := by
  set M := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e with hM
  have hpt : M.pt n u ∈ M.Θ' n := hu
  have hptS : M.ptS n u = M.pt n u := by unfold P3FoldModelN.ptS; rw [ite_eq_left hpt]
  have hf : M.fθ n (M.pt n u) = fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω) := by
    show (fun ω => Real.exp (L (cnH H η0 e) _ ω)) = _
    rw [cnH_of_mem he]; rfl
  have hfd : FoldDens (h n) (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) := by
    refine foldDens_of_upper_56a (C := M.B n) (fun ω => (Real.exp_pos _).le) (fun ω => ?_) (M.s_gt n)
      ((hH.E e he).cont _ hu).measurable ((hH.E e he).even _ hu) (hh n) (hh1 n)
    · have := M.hi n _ hpt ω
      rwa [hf] at this
  refine (specCov_grid_fold (hh n) (m n) hfd).trans ?_
  show _ = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M.fθ n (M.ptS n u))))
  rw [hptS, hf]

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-near`.** Assumption K: `Θ` compact convex with `ϑ₀` in its interior, `Θ ⊆ Θ'`, `Θ'` open convex; `H`:
Assumptions E, F, G (with `Γ ≻ 0`), the log-scale structure and the grid design, F(i)–(ii) on `Θ'`; `hK`: K(i); `hKiii`:
K(iii). (K(ii) is not used.) For every `C₀ ≥ 1` there are constants, depending on `C₀`, such that for every envelope
constant `Cr` above them (`M_a = Cr·Δ_aaM^h_a`, the envelope system of `app:unknown`), with
`𝒰ₙ = {u : ϑ(u) ∈ Θ', |β-β₀| < 2C₀/log(1/h)}` and `Uₙ = {u : ϑ(u) ∈ Θ, |β-β₀| < C₀/log(1/h)}`:

1. (P), (F1)–(F5), (E), (K) hold (`AllHyp`; there is no nuisance, `H = H₁` is the one point of `ℝ^0`, so its (N) is void and
   its (B) is the base point `η₀`);
2. the model is the paper's: `Δ = Δ_h`, and for `ϑ(u) ∈ Θ'` the law of the data is `N(0,Σ_h(ϑ(u)))`;
3. the `C²` clause of (E): `u ↦ r_u(ω) = f_{ϑ(u),h}(ω)/f_{ϑ₀,h}(ω) - 1` is `C²` on `{ϑ(u) ∈ Θ'} ⊇ 𝒰ₙ`, every `n`, `ω`. -/
theorem lem_pc_near_paper_57a {Dd : Set (EuclideanSpace ℝ (Fin d))} {Θ Θ' : Set (Jet p)} (H : AssLanS_56a L x₀ Θ' γ Dd N h m Γ) (hN : ∀ n, 0 < N n)
    (hK : centAssKi L Θ' γ) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : x₀ ∈ interior Θ) (hsub : Θ ⊆ Θ')
    (hKiii : centKiii L x₀ Θ h (centDelta Dd L x₀ h)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ Cr₀ Cn : ℝ, ∀ Cr, Cr₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) 0 N) (nobs : ℕ → ℝ),
      let M := (centNuisDU (assHS_zero H.E H.F H.logScale) (fun _ _ => hK) H.isOpen H.mem H.dim N h m H.h_pos H.h_le H.inj
          Dd H.D_pos (Set.mem_univ 0) H.growth).toModel
        (cnJAtoms_KU (2 * C₀) (assHS_zero H.E H.F H.logScale) (fun _ _ => hK) H.isOpen H.mem H.dim N h m H.h_pos H.h_le
          H.inj Dd H.D_pos (Set.mem_univ 0) H.growth Cr Cn A0)
      M.AllHyp nobs (P3near M (iBeta p) (fun n => Real.log (1 / h n)) (2 * C₀) (centU x₀ Θ' h (centDelta Dd L x₀ h)))
          (P3near M (iBeta p) (fun n => Real.log (1 / h n)) C₀ (centU x₀ Θ h (centDelta Dd L x₀ h))) Set.univ Set.univ ∧
        (M.Δ = centDelta Dd L x₀ h ∧ ∀ n, ∀ u ∈ centU x₀ Θ' h (centDelta Dd L x₀ h) n,
          M.Pn n u 0 = (jetLaw_56a L h m n (jetPt_56a x₀ h (centDelta Dd L x₀ h) n u)).map WithLp.ofLp) ∧
        ∀ n (ω : Fin d → ℝ), ContDiffOn ℝ 2 (fun t : Fin (p + 2) → ℝ =>
            foldSum (h n) (fun ξ => Real.exp (L (jetPt_56a x₀ h (centDelta Dd L x₀ h) n (WithLp.toLp 2 t)) ξ)) ω /
              foldSum (h n) (fun ξ => Real.exp (L x₀ ξ)) ω - 1)
          {t | WithLp.toLp 2 t ∈ centU x₀ Θ' h (centDelta Dd L x₀ h) n} := by
  have hx₀Θ := interior_subset hΘn
  obtain ⟨Cr₀, Cn, hall⟩ := centNuis_allHyp_near_57a hC₀ (assHSU_zero_57a H.E H.F H.logScale) assH2S_zero_57a convex_univ
    (by rw [interior_univ]; exact Set.univ_nonempty) H.isOpen H.convex H.mem H.dim N hN h m H.h_pos H.h_le H.inj H.h_lim
    H.D_meas H.D_bdd H.D_pos H.D_null H.grid H.growth H.limit H.posDef (fun _ _ => hK)
    (by obtain ⟨C, hC⟩ := hK.2.2.2; exact ⟨C, fun _ _ x hx ω => (hC x hx ω).1⟩)
    hΘc hΘv hx₀Θ (fun x hx => hsub hx) hKiii (Θ' := Θ') (fun x hx => hx) H.isOpen H.convex hsub
    (mem_interior_iff_mem_nhds.1 hΘn)
  refine ⟨Cr₀, Cn, fun Cr hCr A0 nobs => ⟨hall Cr hCr A0 nobs Set.univ (Set.Subset.refl _) isClosed_univ Set.univ_nonempty,
    ⟨rfl, fun n u hu => ?_⟩, fun n ω => ?_⟩⟩
  · have h1 := centNuisCovU_Sig_true_57a (N := N) (h := h) (m := m) (assHS_zero H.E H.F H.logScale) (fun _ _ => hK) H.isOpen H.mem
      (centDelta Dd L x₀ h) none H.delta_pos H.h_pos H.h_le H.inj n hu (Set.mem_univ 0)
    unfold jetLaw_56a
    rw [h1]
    rfl
  · have h1 := contDiffOn_foldJet_57a H.F H.isOpen H.logScale hK (H.h_pos n) (H.h_le n) ω
    have h2 : ContDiff ℝ 2 (fun t : Fin (p + 2) → ℝ => WithLp.ofLp (ofJet x₀) + fun b => centDelta Dd L x₀ h n b * t b) := by
      fun_prop
    exact ((h1.comp h2.contDiffOn fun t ht => ht).div_const _).sub contDiffOn_const

end MLEJets.Bridge
