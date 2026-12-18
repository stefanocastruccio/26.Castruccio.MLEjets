import MLEJets.Bridge.ComposePart3Local
import GaussianLean.Lattice.FoldingValue

/-!
# Part 3 (grids): `lem:pc-symb`(a),(c) at the nodes, `lem:pc-nuis`; `P3PcLocalSymb` and `HypGlobalVerif` derived

The named hypothesis `HypGlobalVerif nobs calU H : AssABunif → (H = {η₀} ∨ (AssH H ∧ AssH2)) → (F1) ∧ (F2) ∧ (E) ∧ (N)
on calU × H ∧ (B) on H` of `MLEJets.Skeleton.Part3` is an implication between opaque atoms of `P3Model` (`specLo`,
`specHi`, `sigR`, `sigD`, `envE`, `nuis1`, `nuis2`, `baseB`). As in rounds 3a, 12a, 14a (`P3GridEnvLink`,
`P3GridInfoLink`, `P3GridLocalLink`), new links identify them with the finite (whitened, folded) representation `F`
at the truth, now at every nuisance value `η`:

* `P3PcSymbFoldLink`: the symbol of `F` at the nodes is the folded density ratio, `1 + r_{u,η}(ω_j) = f_{u,η,h}/f_{0,h}`,
  `∂_{u_a}r = Δ_{aa}(∂_af)_h/f_{0,h}`, `∂_{u_a}∂_{u_b}r = Δ_{aa}Δ_{bb}(∂_a∂_bf)_h/f_{0,h}` (proof of `lem:pc-local`,
  "(V2)": `∂_ar_u = (∂_aF_u)_h/F_{0,h}`);
* `P3GridGlobalLink`: the atoms read `F` at `(u,η)` (spectrum, `σ(R)`, `σ(∂_{u_a}R)`, (E)); (N) on `calU × H` is
  its finite form (`HN1on`, `HNmixOn`, `HN2on` with weight `w = w'`);
* `P3GridRep`: the structural part of `P3GridLocalLink` for any representation (used at the base points `(ϑ₀,η)`).

Named inputs (class 2), exact hypotheses or consequences of unformalized steps of `supp/part3.tex`:

* `P3DensU` (in `P3PcFoldInput`): the unfolded bounds of (B1)–(B2) at `θ₀ + Δ_hu` (Assumptions A–B uniformly on
  `Θ'`; with nuisance, the unfolded bounds of `lem:pc-symb`(c), from integrating Assumption H(i) along segments):
  `f_{u,η} ≍ (1+|ω|)^{-s}`, `|∂_af| ≤ Aw_{γ_a}f`, `|∂_a∂_bf| ≤ Aw_{γ_a+γ_b}f`;
* `P3PcSymbDiff` (in `P3PcFoldInput`): differentiation under the lattice sum in `u` (the bounds as dominating
  functions, "justify `∂Σ = Σ[∂f]`"), continuity of the second derivatives;
* `lem:pc-nuis`(i),(iii) for a nontrivial `H`: the finite form of (N) (`HN1on`, `HNmixOn`, `HN2on`);
* `P3PcNuisBase` (`lem:pc-nuis`(ii)): the hypotheses of `thm:lk-verify` at the base point `(ϑ₀,η)`.

Proved:
* `pcSymbOn_of_fold` (**`lem:pc-symb`(a), and (c) given the unfolded bounds, at the nodes**: `1 + r ∈ [c/C₁, C₁/c]`,
  `|∂_{u_a}r| ≤ A(C₁/c)Δ_{aa}m_{γ_a}`, `|∂_{u_a}∂_{u_b}r| ≤ A(C₁/c)Δ_{aa}Δ_{bb}m_{γ_a}m_{γ_b}`, from `fold_one`
  (`fold_ratio_bounds`), `fold_two_value_all` (`fold_value_div_le`), `mEnv_add`);
* `pcLocalSymb_of_fold`: the named input `P3PcLocalSymb` of round 14a discharged;
* `localM_of_rep`, `baseB_of_nuisBase` (**`lem:pc-nuis`(ii)**: `thm:lk-verify` at the base point);
* `hypGlobalVerif_of_link` (**`lem:pc-nuis`(i),(iii)** and the proof of `thm:mle`: (F1) from `1 + r ∈ [c,C]`,
  (F2), (E) from (V2)–(V3) through `lk_verify_bounded` on `calU × H`; (N) void for `H = {η₀}`, `nuis_singleton`).

Restated: `P3_thm_lan_paper_global`, `P3_thm_nuislan_paper_global`, `P3_thm_grid_d_paper_global` (without
`P3PcLocalSymb`), `P3_thm_mle_paper_global`, `P3_thm_grid_b_paper_global` (without `P3PcLocalSymb`, `HypGlobalVerif`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {d q : ℕ}

/-! ### `lem:pc-symb`(a),(c) at the nodes -/

section Fold

variable {N : Type*} {m : ℕ → ℕ}

/-- **Unfolded density bounds** on `𝒰ₙ × H` ((B1)–(B2) at `θ₀ + Δ_hu`, uniformly; with nuisance, the unfolded part of
`lem:pc-symb`(c)): `c(1+|ω|)^{-s} ≤ f_{u,η}, f₀ ≤ C(1+|ω|)^{-s}` (`s > d`), `|∂_af_{u,η}| ≤ Aw_{γ_a}f_{u,η}`,
`|∂_a∂_bf_{u,η}| ≤ Aw_{γ_a+γ_b}f_{u,η}`. -/
structure P3DensU (fu : ℕ → (Fin q → ℝ) → N → (Fin d → ℝ) → ℝ)
    (du : ℕ → (Fin q → ℝ) → N → Fin q → (Fin d → ℝ) → ℝ)
    (d2u : ℕ → (Fin q → ℝ) → N → Fin q → Fin q → (Fin d → ℝ) → ℝ)
    (f0 : ℕ → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (c C A s : ℝ) : Prop where
  c_pos : 0 < c
  A_nonneg : 0 ≤ A
  s_gt : (d : ℝ) < s
  γ_nonneg : ∀ a, 0 ≤ γ a
  base_lo : ∀ n ω, c * (1 + ‖ω‖) ^ (-s) ≤ f0 n ω
  base_hi : ∀ n ω, f0 n ω ≤ C * (1 + ‖ω‖) ^ (-s)
  lo : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ fu n u e ω
  hi : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, ∀ ω, fu n u e ω ≤ C * (1 + ‖ω‖) ^ (-s)
  d1 : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, ∀ a ω, |du n u e a ω| ≤ A * wEnv (γ a) ω * fu n u e ω
  d2 : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, ∀ a b ω, |d2u n u e a b ω| ≤ A * wEnv (γ a + γ b) ω * fu n u e ω

/-- **Symbol link** (proof of `lem:pc-local`, (V2)): at the nodes `ω_j`, `1 + r_{u,η} = f_{u,η,h}/f_{0,h}`,
`∂_{u_a}r_{u,η} = Δ_{aa}(∂_af_{u,η})_h/f_{0,h}`, `∂_{u_b}∂_{u_a}r_{u,η} = Δ_{aa}Δ_{bb}(∂_a∂_bf_{u,η})_h/f_{0,h}`. -/
structure P3PcSymbFoldLink (F : FinRep q N m) (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ)
    (node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)) (fu : ℕ → (Fin q → ℝ) → N → (Fin d → ℝ) → ℝ)
    (du : ℕ → (Fin q → ℝ) → N → Fin q → (Fin d → ℝ) → ℝ)
    (d2u : ℕ → (Fin q → ℝ) → N → Fin q → Fin q → (Fin d → ℝ) → ℝ) (f0 : ℕ → (Fin d → ℝ) → ℝ) : Prop where
  r_eq : ∀ n u η j, F.r n u η j =
    foldSum (h n) (fu n u η) (WithLp.ofLp (node n j)) / foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) - 1
  dr_eq : ∀ n u η j a, F.Dr n u η j (Pi.single a 1) =
    Δ n a * (foldSum (h n) (du n u η a) (WithLp.ofLp (node n j)) / foldSum (h n) (f0 n) (WithLp.ofLp (node n j)))
  d2r_eq : ∀ n a u η j b, F.D2r n a u η j (Pi.single b 1) = Δ n a * Δ n b *
    (foldSum (h n) (d2u n u η a b) (WithLp.ofLp (node n j)) / foldSum (h n) (f0 n) (WithLp.ofLp (node n j)))

/-- **Named input: differentiation under the lattice sum** (proof of `lem:pc-local`: the bounds of `lem:pc-symb` are the
dominating functions that justify `∂Σ = Σ[∂f]`): on `𝒰ₙ × H`, `r` is differentiable in `u` with derivative `Dr`,
each `∂_{u_a}r` with derivative `D2r a`; the second derivatives at `η₀` are continuous on balls. -/
def P3PcSymbDiff (F : FinRep q N m) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, HasFDerivAt (fun v => F.r n v η j) (F.Dr n u η j) u ∧
    ∀ a, HasFDerivAt (fun v => F.Dr n v η j (Pi.single a 1)) (F.D2r n a u η j) u) ∧
  ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F.D2r n a u F.η₀ j) (Metric.closedBall 0 T)

/-- The inputs of `lem:pc-symb` at the nodes on `𝒰ₙ × H`: balls in `𝒰ₙ`, `P3PcSymbDiff`, and `P3DensU` with constants
for which `C₁ = Cs` is large enough (`A·foldOneConst C s d / c ≤ Cs`, "for a suitable `C₁`"). -/
def P3PcFoldInput (F : FinRep q N m) (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (γ : Fin q → ℝ)
    (node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)) (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (fu : ℕ → (Fin q → ℝ) → N → (Fin d → ℝ) → ℝ) (du : ℕ → (Fin q → ℝ) → N → Fin q → (Fin d → ℝ) → ℝ)
    (d2u : ℕ → (Fin q → ℝ) → N → Fin q → Fin q → (Fin d → ℝ) → ℝ) (f0 : ℕ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) ∧ P3PcSymbDiff F 𝒰 H ∧
    ∃ c C A s : ℝ, P3DensU fu du d2u f0 γ 𝒰 H c C A s ∧ A * (foldOneConst C s d / c) ≤ Cs

/-- (V2) of `thm:lk-verify`, bounded case, on `𝒰ₙ × H` (the form consumed by `lk_verify_bounded`). -/
def P3PcSymbOn (F : FinRep q N m) (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (γ : Fin q → ℝ)
    (node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)) (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, c ≤ 1 + F.r n u η j ∧ 1 + F.r n u η j ≤ C) ∧
  (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
    HasFDerivAt (fun v => F.r n v η j) (F.Dr n u η j) u ∧
    (∀ a, HasFDerivAt (fun v => F.Dr n v η j (Pi.single a 1)) (F.D2r n a u η j) u) ∧
    (∀ a, |F.Dr n u η j (Pi.single a 1)| ≤ Cs * (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)))) ∧
    (∀ a b, |F.D2r n a u η j (Pi.single b 1)| ≤ Cs * ((Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) *
      (Δ n b * mEnv (h n) (γ b) (WithLp.ofLp (node n j))))))

variable {F : FinRep q N m} {Δ : ℕ → Fin q → ℝ} {h : ℕ → ℝ} {γ : Fin q → ℝ}
  {node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {fu : ℕ → (Fin q → ℝ) → N → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → N → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → N → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}

/-- **`lem:pc-symb`(a) (and (c), given the unfolded bounds) at the nodes**: (V2), bounded case, on `𝒰ₙ × H`, from
`lem:fold`(1)–(2) (`fold_ratio_bounds`, `fold_value_div_le`) and `m_{γ_a+γ_b} = m_{γ_a}m_{γ_b}`. -/
theorem pcSymbOn_of_fold (LS : P3PcSymbFoldLink F Δ h node fu du d2u f0)
    (hin : P3PcFoldInput F Δ h γ node Cs 𝒰 H fu du d2u f0) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hΔ : ∀ n a, 0 ≤ Δ n a) : P3PcSymbOn F Δ h γ node Cs 𝒰 H := by
  obtain ⟨-, ⟨hdiff, -⟩, c, C, A, s, hD, hCs⟩ := hin
  set K := foldOneConst C s d with hKdef
  have hK : 0 < K := by
    obtain ⟨l1, u1⟩ := fold_one hD.c_pos (hD.base_lo 0) (hD.base_hi 0) hD.s_gt (hh 0) (hh1 0) 0
    have hm := mEnv_pos (h 0) s (0 : Fin d → ℝ)
    by_contra hK; push Not at hK
    nlinarith [mul_le_mul_of_nonneg_right hK hm.le, mul_pos hD.c_pos hm]
  refine ⟨⟨c / K, max (c / K) (K / c), div_pos hD.c_pos hK, le_max_left _ _,
    Eventually.of_forall fun n u hu η hη j => ?_⟩, ?_⟩
  · obtain ⟨-, hl, hu'⟩ := fold_ratio_bounds hD.c_pos (hD.lo n u hu η hη) (hD.hi n u hu η hη) (hD.base_lo n)
      (hD.base_hi n) hD.s_gt (hh n) (hh1 n) (WithLp.ofLp (node n j))
    rw [LS.r_eq, add_sub_cancel]
    exact ⟨hl, hu'.trans (le_max_right _ _)⟩
  filter_upwards [hdiff] with n hn u hu η hη j
  refine ⟨(hn u hu η hη j).1, (hn u hu η hη j).2, fun a => ?_, fun a b => ?_⟩
  · have hv := fold_value_div_le hD.c_pos (hD.lo n u hu η hη) (hD.hi n u hu η hη) (hD.base_lo n) (hD.base_hi n)
      hD.s_gt (hD.γ_nonneg a) (hh n) (hh1 n) hD.A_nonneg (hD.d1 n u hu η hη a) (WithLp.ofLp (node n j))
    rw [LS.dr_eq, abs_mul, abs_of_nonneg (hΔ n a)]
    have hm := mEnv_nonneg (h n) (γ a) (WithLp.ofLp (node n j))
    calc Δ n a * |_| ≤ Δ n a * (A * (K / c) * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) :=
          mul_le_mul_of_nonneg_left hv (hΔ n a)
      _ ≤ Δ n a * (Cs * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCs hm) (hΔ n a)
      _ = _ := by ring
  · have hv := fold_value_div_le hD.c_pos (hD.lo n u hu η hη) (hD.hi n u hu η hη) (hD.base_lo n) (hD.base_hi n)
      hD.s_gt (add_nonneg (hD.γ_nonneg a) (hD.γ_nonneg b)) (hh n) (hh1 n) hD.A_nonneg (hD.d2 n u hu η hη a b)
      (WithLp.ofLp (node n j))
    rw [mEnv_add] at hv
    rw [LS.d2r_eq, abs_mul, abs_mul, abs_of_nonneg (hΔ n a), abs_of_nonneg (hΔ n b)]
    have hm := mul_nonneg (mEnv_nonneg (h n) (γ a) (WithLp.ofLp (node n j)))
      (mEnv_nonneg (h n) (γ b) (WithLp.ofLp (node n j)))
    have hΔab := mul_nonneg (hΔ n a) (hΔ n b)
    calc Δ n a * Δ n b * |_| ≤ Δ n a * Δ n b * (A * (K / c) * (mEnv (h n) (γ a) (WithLp.ofLp (node n j)) *
          mEnv (h n) (γ b) (WithLp.ofLp (node n j)))) := by
          exact mul_le_mul_of_nonneg_left hv hΔab
      _ ≤ Δ n a * Δ n b * (Cs * (mEnv (h n) (γ a) (WithLp.ofLp (node n j)) *
          mEnv (h n) (γ b) (WithLp.ofLp (node n j)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCs hm) hΔab
      _ = _ := by ring

end Fold

/-- **The named input `P3PcLocalSymb` of round 14a, discharged**: `lem:pc-symb`(a) at `θ₀ + Δ_hu` read at the nodes,
from the symbol link and the inputs of `lem:pc-symb` (`H = {η₀}`). -/
theorem pcLocalSymb_of_fold {r' : ℕ} {m : ℕ → ℕ} {F : FinRep q (P3Vec r') m} {Δ : ℕ → Fin q → ℝ}
    {h : ℕ → ℝ} {γ : Fin q → ℝ} {node : ∀ n, Fin (F.K n) → EuclideanSpace ℝ (Fin d)} {Cs : ℝ}
    {𝒰 : ℕ → Set (Fin q → ℝ)} {fu : ℕ → (Fin q → ℝ) → P3Vec r' → (Fin d → ℝ) → ℝ}
    {du : ℕ → (Fin q → ℝ) → P3Vec r' → Fin q → (Fin d → ℝ) → ℝ}
    {d2u : ℕ → (Fin q → ℝ) → P3Vec r' → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}
    (LS : P3PcSymbFoldLink F Δ h node fu du d2u f0)
    (hin : P3PcFoldInput F Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hΔ : ∀ n a, 0 ≤ Δ n a) : P3PcLocalSymb F Δ h γ node Cs 𝒰 := by
  obtain ⟨⟨c, C, hc, hcC, hr⟩, hV2⟩ := pcSymbOn_of_fold LS hin hh hh1 hΔ
  obtain ⟨hball, ⟨-, hcont⟩, -⟩ := hin
  exact ⟨hball, ⟨c, C, hc, hcC, hr.mono fun n hn u hu j => hn u hu _ rfl j⟩,
    hV2.mono fun n hn u hu j => hn u hu _ rfl j, hcont⟩


/-! ### (V1), (V3) and the local hypotheses of a grid representation -/

section Rep

variable {r' : ℕ} {m : ℕ → ℕ}

-- `P3GridRep`, `P3GridLocalLink.toRep`, `gridV13`: in `MLEJets.Bridge.ComposePart3Local` (round 17b; `gridV13` is
-- also used there by `hypPcLocal_of_link`).

variable {R : FinRep q (P3Vec r') m} {h : ℕ → ℝ} {γ : Fin q → ℝ} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (R.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (R.K n) → ℝ} {Cs : ℝ} {Δ : ℕ → Fin q → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
  {rc Cd CF Mx Cg Aex : ℝ}

/-- **`thm:lk-verify`, bounded case, for a grid representation**: (V1)–(V3) give the local hypotheses `LocalM`. -/
theorem localM_of_rep {𝒰 : ℕ → Set (Fin q → ℝ)} (RL : P3GridRep R h γ Fh Tg node lam Cs Δ)
    (hdes : P3ChristDesign Fh h Tg D rc Cd) (hPF : P3PcFactsHyp Fh CF Mx Cg) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ Δ n a) (hsymb : P3PcLocalSymb R Δ h γ node Cs 𝒰) : R.LocalM := by
  obtain ⟨C₀, Cv, hC₀, hV1, hL2, hsup⟩ := gridV13 RL hdes hPF hh hh1 hES
  have hΔm : ∀ n a j, 0 ≤ Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)) := fun n a j =>
    mul_nonneg (hΔ0 n a) (mEnv_nonneg _ _ _)
  obtain ⟨hball, ⟨c, C, -, hcC, hrange⟩, hV2, -⟩ := hsymb
  have hCs : max Cs 1 ≤ Cs := max_le le_rfl RL.one_le_Cs
  obtain ⟨-, hF2, hF3, hF4, -, hE⟩ := R.lk_verify_bounded (H := {R.η₀}) hball (R.hF3_specW RL.mu_specW) lam hC₀ d
    hV1 hcC (hrange.mono fun n hn u hu η hη j => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu j)
    (zero_le_one.trans RL.one_le_Cs) hCs RL.M_eq hΔm
    (hV2.mono fun n hn u hu η hη j => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu j) hL2 hsup
  refine ⟨hF2, hF3, hF4, fun T => ?_⟩
  filter_upwards [hE, hball T] with n hn hb u hu η hη using hn u (hb hu) η hη

end Rep

/-- **Named input `lem:pc-nuis`(ii) at `η`**: the hypotheses of `thm:lk-verify` at the base point `(ϑ₀,η)` (the model
at `η`, Assumption H(ii)): a base-point representation `Fb` with its grid link (`P3GridRep`, the Christoffel design and
`lem:pc-facts` for `F = f_{ϑ₀,η,h}`), (V2) (`P3PcLocalSymb`), with the same `Δ_h` and envelopes, and the reading of the
atom: the local hypotheses of `Fb` with continuous second derivatives are (B) at `η`. -/
def P3PcNuisBase {r : ℕ} (M : P3Model q r) (h : ℕ → ℝ) (γ : Fin q → ℝ) (η : P3Vec r) : Prop :=
  ∃ (Fb : FinRep q (P3Vec r) M.N) (Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (node : ∀ n, Fin (Fb.K n) → (EuclideanSpace ℝ (Fin d)))
    (lam : ∀ n, Fin (Fb.K n) → ℝ) (Cs : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) (rc Cd CF Mx Cg : ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)),
    P3GridRep Fb h γ Fh Tg node lam Cs M.Δ ∧ P3ChristDesign Fh h Tg D rc Cd ∧ P3PcFactsHyp Fh CF Mx Cg ∧
    P3PcLocalSymb Fb M.Δ h γ node Cs 𝒰 ∧
    (Fb.LocalM → (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j,
      ContinuousOn (fun u => Fb.D2r n a u Fb.η₀ j) (Metric.closedBall 0 T)) → M.baseB η)

/-- **`lem:pc-nuis`(ii)**: (B) at `η` from `thm:lk-verify` at the base point `(ϑ₀,η)`. -/
theorem baseB_of_nuisBase {r : ℕ} {M : P3Model q r} {h : ℕ → ℝ} {γ : Fin q → ℝ} {Aex : ℝ} {η : P3Vec r}
    (hb : P3PcNuisBase (d := d) M h γ η) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) Aex)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) : M.baseB η := by
  obtain ⟨Fb, Fh, Tg, node, lam, Cs, D, rc, Cd, CF, Mx, Cg, 𝒰, RL, hdes, hPF, hsymb, hread⟩ := hb
  exact hread (localM_of_rep RL hdes hPF hh hh1 hES hΔ0 hsymb) hsymb.2.2.2

/-! ### `lem:pc-nuis`(i),(iii): `HypGlobalVerif` -/

/-- Local coordinates of `calU` in `Fin q → ℝ`. -/
def preU (calU : ℕ → Set (P3Vec q)) : ℕ → Set (Fin q → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ calU n}

/-- **Structural link for `HypGlobalVerif`**: the atoms at `(u,η)` read the representation `F` at the truth (spectrum
of `I + E_{u,η}`, `σ(R_{u,η})`, `σ(∂_{u_a}R_{u,η})`, (E)); (N) on `calU × H` is its finite form with weight `w = w'`,
for the sets `calU × H` that lie (eventually) inside the statement's sets `𝒰₀ × H₀`. -/
structure P3GridGlobalLink {r : ℕ} (M : P3Model q r) (F : FinRep q (P3Vec r) M.N) (w : ℝ → ℝ)
    (𝒰₀ : ℕ → Set (Fin q → ℝ)) (H₀ : Set (P3Vec r)) : Prop where
  w_nonneg : ∀ x, 0 ≤ w x
  spec_le : ∀ n u η (c C : ℝ), (∀ i, c ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ C) →
    c ≤ M.specLo n (WithLp.toLp 2 u) η ∧ M.specHi n (WithLp.toLp 2 u) η ≤ C
  sigR_eq : ∀ n u η, M.sigR n (WithLp.toLp 2 u) η = sig (F.Φ n) (F.r n u η)
  sigD_eq : ∀ n u η a, M.sigD n (WithLp.toLp 2 u) η a = sig (F.Φ n) (F.dr n a u η)
  envE : ∀ n u η, F.Ept n u η → M.envE n (WithLp.toLp 2 u) η
  nuis : ∀ (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (Lη : ∀ n, (Fin q → ℝ) → P3Vec r → Fin (F.K n) → P3Vec r →L[ℝ] ℝ),
    (∀ᶠ n in atTop, ∀ u ∈ preU calU n, ∀ η ∈ H, u ∈ 𝒰₀ n ∧ η ∈ H₀) →
    F.HN1on w (preU calU) H → F.HNmixOn w (preU calU) H Lη → F.HN2on w (preU calU) H Lη → M.HypN calU H

/-- (N) is void for `H = {η₀}`: the finite forms hold with `∂_η r = 0` (derivatives within a point). -/
lemma nuis_singleton {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} (R : FinRep q N m)
    (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x) (hM : ∀ n a j, 0 ≤ R.M n a j) (𝒰 : ℕ → Set (Fin q → ℝ)) (η₀ : N) :
    R.HN1on w 𝒰 {η₀} ∧ R.HNmixOn w 𝒰 {η₀} (fun _ _ _ _ => 0) ∧ R.HN2on w 𝒰 {η₀} (fun _ _ _ _ => 0) := by
  refine ⟨⟨0, Eventually.of_forall fun n u _ j => ⟨fun _ => 0, fun η hη => ⟨?_, by simp⟩⟩⟩,
    Eventually.of_forall fun n u _ η hη j => ⟨?_, 0, hasFDerivWithinAt_const _ _ _, fun a => ?_⟩,
    ⟨0, Eventually.of_forall fun n u _ η hη j => ⟨0, ?_, by rw [zero_mul]; exact le_of_eq ContinuousLinearMap.opNorm_zero⟩⟩⟩
  · rw [Set.mem_singleton_iff.1 hη]; exact hasFDerivWithinAt_singleton _ _
  · rw [Set.mem_singleton_iff.1 hη]; exact hasFDerivWithinAt_singleton _ _
  · simpa using mul_nonneg (hM n a j) (hw (R.ρ n j))
  · rw [Set.mem_singleton_iff.1 hη]; exact hasFDerivWithinAt_singleton _ _

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A cD : ℝ}
  {F : FinRep q (P3Vec r) M.N} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {rc Cd CF Mx Cg : ℝ}
  {𝒰 : ℕ → Set (Fin q → ℝ)} {w : ℝ → ℝ}
  {fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}

lemma Δ_nonneg_of_normJ (hnorm : G.normJ) (n : ℕ) (a : Fin q) : 0 ≤ M.Δ n a := by
  rw [(hnorm n a).2]; exact rpow_nonneg (hnorm n a).1.le _

/-- `P3PcLocalSymb` under `AssAB`, from the fold link (the form taken by the round 14a theorems). -/
lemma hsymb_of_fold (L : P3GridEnvLink G h f g g' γ s A) (hnorm : G.normJ)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0) :
    G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰 := fun hA =>
  pcLocalSymb_of_fold LS (hfin hA) L.hh L.hh1 (Δ_nonneg_of_normJ hnorm)

/-- **`lem:pc-nuis`(i),(iii) and the global verification of `thm:mle`**: `HypGlobalVerif nobs calU H` from the links,
with (V2) on `calU × H` (`P3PcSymbOn`, e.g. `pcSymbOn_of_fold`), the finite (N) for a nontrivial `H`, and (B) on `H`
(`lem:pc-local` at `η₀`, `baseB_of_nuisBase` elsewhere). The envelope system comes from `AssAB η₀`, `AssC1`. -/
theorem hypGlobalVerif_of_link (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hPF : P3PcFactsHyp Fh CF Mx Cg) (hnorm : G.normJ) (hA : G.AssAB M.η0)
    (hC1 : G.AssC1) (nobs : ℕ → ℝ) (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (LG : P3GridGlobalLink M F w (preU calU) H)
    (hsymb : G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) →
      (∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ preU calU n) ∧
      P3PcSymbOn F M.Δ h γ node Cs (preU calU) H)
    (hnuis : G.AssH H → G.AssH2 → ∃ Lη, F.HN1on w (preU calU) H ∧ F.HNmixOn w (preU calU) H Lη ∧
      F.HN2on w (preU calU) H Lη)
    (hB : G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) → ∀ η ∈ H, M.baseB η) :
    G.HypGlobalVerif nobs calU H := by
  intro hAu hH
  have hES := LI.envSys_conc (hypPcEnv_of_link L hnorm hA hC1)
  obtain ⟨C₀, Cv, hC₀, hV1, hL2, hsup⟩ := gridV13 LL.toRep hdes hPF L.hh L.hh1 hES
  have hΔm : ∀ n a j, 0 ≤ M.Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)) := fun n a j =>
    mul_nonneg (Δ_nonneg_of_normJ hnorm n a) (mEnv_nonneg _ _ _)
  obtain ⟨hball, ⟨c, C, hc, hcC, hrange⟩, hV2⟩ := hsymb hAu hH
  have hCs : max Cs 1 ≤ Cs := max_le le_rfl LL.one_le_Cs
  obtain ⟨⟨hspec, hsig⟩, hF2, -, -, -, hE⟩ := F.lk_verify_bounded (H := H) hball (F.hF3_specW LL.mu_specW) lam
    hC₀ d hV1 hcC hrange (zero_le_one.trans LL.one_le_Cs) hCs LL.M_eq hΔm hV2 hL2 hsup
  have hM0 : ∀ n a j, 0 ≤ F.M n a j := fun n a j => by
    rw [LL.M_eq]; exact mul_nonneg (zero_le_one.trans LL.one_le_Cs) (hΔm n a j)
  refine ⟨⟨c, max C (max (C - 1) (1 - c)), hc, ?_⟩, ?_, ?_, ?_, hB hAu hH⟩
  · filter_upwards [hspec, hsig] with n hn hs u hu η hη
    obtain ⟨v, rfl⟩ : ∃ v, u = WithLp.toLp 2 v := ⟨WithLp.ofLp u, (WithLp.toLp_ofLp (p := 2) u).symm⟩
    obtain ⟨h1, h2⟩ := LG.spec_le n v η c C (hn v hu η hη)
    exact ⟨h1, h2.trans (le_max_left _ _), by rw [LG.sigR_eq]; exact (hs v hu η hη).trans (le_max_right _ _)⟩
  · intro T a ε hε
    filter_upwards [hF2 T ε hε] with n hn u hu η hη
    obtain ⟨v, rfl⟩ : ∃ v, u = WithLp.toLp 2 v := ⟨WithLp.ofLp u, (WithLp.toLp_ofLp (p := 2) u).symm⟩
    rw [LG.sigD_eq]
    exact hn v ((norm_ofLp_le_euclid (WithLp.toLp 2 v)).trans hu) η hη a
  · filter_upwards [hE] with n hn u hu η hη
    obtain ⟨v, rfl⟩ : ∃ v, u = WithLp.toLp 2 v := ⟨WithLp.ofLp u, (WithLp.toLp_ofLp (p := 2) u).symm⟩
    exact LG.envE n v η (hn v hu η hη)
  · rcases hH with rfl | ⟨hH1, hH2⟩
    · rw [← LL.η₀_eq]
      obtain ⟨h1, h2, h3⟩ := nuis_singleton F w LG.w_nonneg hM0 (preU calU) F.η₀
      exact LG.nuis calU {F.η₀} _ (Eventually.of_forall fun _ _ hu η hη =>
        ⟨hu, by rw [Set.mem_singleton_iff] at hη ⊢; rw [hη, LL.η₀_eq]⟩) h1 h2 h3
    · obtain ⟨Lη, h1, h2, h3⟩ := hnuis hH1 hH2
      exact LG.nuis calU H Lη (Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩) h1 h2 h3


lemma M_nonneg_of_link (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hnorm : G.normJ) (n : ℕ) (a : Fin q)
    (j : Fin (F.K n)) : 0 ≤ F.M n a j := by
  rw [LL.M_eq]
  exact mul_nonneg (zero_le_one.trans LL.one_le_Cs) (mul_nonneg (Δ_nonneg_of_normJ hnorm n a) (mEnv_nonneg _ _ _))

/-- `HypGlobalVerif` for `H = {η₀}` (the proof of `thm:mle`), with (B) at `η₀` given (from `lem:pc-local`). -/
theorem hypGlobalVerif_singleton (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hPF : P3PcFactsHyp Fh CF Mx Cg) (hnorm : G.normJ) (hA : G.AssAB M.η0)
    (hC1 : G.AssC1) (nobs : ℕ → ℝ) (calU : ℕ → Set (P3Vec q)) (LG : P3GridGlobalLink M F w (preU calU) {M.η0})
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfinU : G.AssABunif → P3PcFoldInput F M.Δ h γ node Cs (preU calU) {F.η₀} fu du d2u f0)
    (hB0 : M.baseB M.η0) : G.HypGlobalVerif nobs calU {M.η0} := by
  have e := LL.η₀_eq
  refine hypGlobalVerif_of_link L LI LL hdes hPF hnorm hA hC1 nobs calU {M.η0} LG (fun hAu _ => ?_) (fun _ _ => ?_)
    (fun _ _ η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hB0)
  · rw [← e]
    exact ⟨(hfinU hAu).1, pcSymbOn_of_fold LS (hfinU hAu) L.hh L.hh1 (Δ_nonneg_of_normJ hnorm)⟩
  · rw [← e]
    exact ⟨_, nuis_singleton F w LG.w_nonneg (M_nonneg_of_link LL hnorm) (preU calU) F.η₀⟩

/-! ### Restated Part 3 theorems: `P3PcLocalSymb` and `HypGlobalVerif` replaced by the links and named inputs -/

open P3Model P3Grid ProbabilityTheory GaussianLean.Skeleton.LK

variable {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {fK : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}

/-- **`thm:lan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived and
`P3PcLocalSymb` discharged (`lem:pc-symb`(a) at the nodes, `pcLocalSymb_of_fold`). -/
theorem P3_thm_lan_paper_global (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ) :=
  P3_thm_lan_paper_local hc h0 L LI hin LL hdes hfacts (hsymb_of_fold L hnorm LS hfin) nobs Γ hnorm hA hC1 hC2

/-- **`thm:nuislan`** with `P3PcLocalSymb` discharged. -/
theorem P3_thm_nuislan_paper_global (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  P3_thm_nuislan_paper_local hc h0 L LI hin LL hdes hfacts (hsymb_of_fold L hnorm LS hfin) nobs Γ hM hac hnorm hA
    hC1 hC2 H hH hnv hwn

/-- **`thm:grid`(d)** with `P3PcLocalSymb` discharged. -/
theorem P3_thm_grid_d_paper_global (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_grid_d_paper_local hc h0 L LI hin LL hdes hfacts (hsymb_of_fold L hnorm LS hfin) nobs Γ hM hac hnorm hA
    hC1 hC2 H hH hη₀H hnv hwn ηs hηs calU hconv hballs hunif ut hpilot Ihat hIh T hT

/-- **`thm:mle`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK`, `HypPcLocal` derived,
`P3PcLocalSymb` discharged and `HypGlobalVerif` derived on `calU × {η₀}` (`hypGlobalVerif_singleton`: `lem:pc-symb`(a) on
`calU = Δ_h⁻¹(Θ'-θ₀)`, link `P3GridGlobalLink`). The proof is that of `P3_thm_mle_paper` with `HypGlobalVerif` needed
only at the given `calU`. -/
theorem P3_thm_mle_paper_global (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fK)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (hlowK : ∀ U, P3PcKLower G h fK Sig U) (hspecK : ∀ U, P3PcKSpec G Sig U)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov Ac hAinj)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (LG : P3GridGlobalLink M F w (preU calU) {M.η0})
    (hfinU : G.AssABunif → P3PcFoldInput F M.Δ h γ node Cs (preU calU) {F.η₀} fu du d2u f0)
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) := by
  obtain ⟨hΓn, hL, hF5, hB0, -, hclt⟩ := P3_thm_lan_paper_local hc.toP3IsCovAt h0 L LI hin LL hdes hfacts
    (hsymb_of_fold L hnorm LS hfin) nobs Γ hnorm hA hC1 hC2
  have hglob := hypGlobalVerif_singleton L LI LL hdes (hfacts hA) hnorm hA hC1 nobs calU LG LS hfinU hB0
  have hall := P3_allHyp_grid G nobs calU U {M.η0} {M.η0} hP hL hF5 hglob
    (hypPcK_of_link hc.toP3IsCovAt LK U (hlowK U) (hspecK U)) hAu (Or.inl rfl) hD
  have hCv := hc.covLik
  have hop := remlOpCond_of_paperHyp0 (paperHyp0_of_p3 hc h0 hM)
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo hc.cov Ac n hc.cov.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto hc.cov hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  refine ⟨fun uh eh hmax => ?_, fun uh eh hmax => ?_⟩
  swap
  · have hm := M.isAsMax_of_max hmax
    obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs hc h0 hM hAM Ac hAinj hk hLreml
      (p3RemlKL_of_paperHyps hc h0 hM hAM Ac hAinj hk) hall
      (Set.mem_singleton M.η0) (fun _ h => h) hm
    obtain ⟨c, K, hc0, hev, -⟩ := hall.2.2.2.2.1
    exact MLEJets.MeanE.expand_euclid (M.QM M.η0) M.η0 hall.1.U_ball hm hd3A hZA hrateA
      (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm hc.cov Ac n hc.cov.η₀)
      (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub hAinj hk hop)
  have hexp := P3_expand_of_cov_HS nobs hCv hc.likPath hall (fun η hη => by
      rw [Set.mem_singleton_iff.1 hη, ← hCv.η₀_eq]; exact fun _ _ h => h)
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM) uh eh (M.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hC2.2 hm⟩

/-- **`thm:grid`(b)** from the paper's hypotheses with `P3PcLocalSymb` discharged and `HypGlobalVerif` derived
(`hypGlobalVerif_of_link`): (V2) on `calU × H` from the unfolded bounds (`lem:pc-symb`(a), and (c) for a nontrivial
`H`); named inputs for a nontrivial `H`: the finite (N) (`lem:pc-nuis`(i),(iii)) and the base-point hypotheses
`P3PcNuisBase` (`lem:pc-nuis`(ii)). -/
theorem P3_thm_grid_b_paper_global (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fK)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (LG : P3GridGlobalLink M F w (preU calU) H)
    (hP : M.HypP calU U H H)
    (hfinH : G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) →
      P3PcFoldInput F M.Δ h γ node Cs (preU calU) H fu du d2u f0)
    (hnuis : G.AssH H → G.AssH2 → ∃ Lη, F.HN1on w (preU calU) H ∧ F.HNmixOn w (preU calU) H Lη ∧
      F.HN2on w (preU calU) H Lη)
    (hbase : G.AssH H → G.AssH2 → ∀ η ∈ H, P3PcNuisBase (d := d) M h γ η)
    (hlowK : P3PcKLower G h fK Sig U) (hspecK : P3PcKSpec G Sig U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) := by
  have hsymb := hsymb_of_fold L hnorm LS hfin
  have hB0 := (P3_thm_lan_paper_local hc.toP3IsCovAt h0 L LI hin LL hdes hfacts hsymb nobs Γ hnorm hA hC1
    hC2).2.2.2.1
  have hES := LI.envSys_conc (hypPcEnv_of_link L hnorm hA hC1)
  have hglob : G.HypGlobalVerif nobs calU H :=
    hypGlobalVerif_of_link L LI LL hdes (hfacts hA) hnorm hA hC1 nobs calU H LG
      (fun hAu hH => ⟨(hfinH hAu hH).1, pcSymbOn_of_fold LS (hfinH hAu hH) L.hh L.hh1 (Δ_nonneg_of_normJ hnorm)⟩)
      hnuis (fun _ hH => hH.elim (fun e η hη => by rw [e, Set.mem_singleton_iff] at hη; rw [hη]; exact hB0)
        (fun hH' η hη => baseB_of_nuisBase (hbase hH'.1 hH'.2 η hη) L.hh L.hh1 hES (Δ_nonneg_of_normJ hnorm)))
  exact P3_thm_grid_b_paper_local hc h0 L LI LK hin LL hdes hfacts hsymb nobs Γ hM hac hAM hnorm hA hC1 hC2 hAu
    calU U H hP hglob hlowK hspecK hH hD

end MLEJets.Bridge
