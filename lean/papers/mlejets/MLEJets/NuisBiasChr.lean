import Mathlib
import MLEJets.Part3Limits

/-!
# `prop:nuisbias`(b): the exceptional-set estimate `hChr` from its parts

Source: `supp/part3.tex`, proof of Proposition `prop:nuisbias`(b). The named input `hChr` of
`MLEJets.P3_prop_nuisbias_b` (the Christoffel function is within `ε` of `c_D` off a set of `mλ`-mass
`≤ ε∑mλ + K_ε`) is assembled in the paper from three estimates; here it is derived from them, with the
order of quantifiers of the proof made explicit:

* `hup` (`lem:pc-facts`(ii)): for every `ε` there is `ρ₀(ε)` with `Π(ω,ω) ≤ c_D + ε` for `|ω| ≥ ρ₀`,
  eventually in `h`;
* `hlow` (taper lower bound, `lem:taper`(1)): for every `ε, δ` there is `ρ(ε,δ)` with `Π(ω,ω) ≥ c_D - ε` on
  `C_h^δ ∩ {|ω| ≥ ρ}`, eventually in `h`;
* `hshell`: the shell `C_h \ C_h^δ` has `mλ`-mass `≤ C_s δ ∑mλ` (`P3_nuisbias_shell_mass`: from
  `m_{γ'} ≤ C h^{γ'}` there, volume `≤ C δ h^{-d}` and `∑mλ ≥ c h^{γ'-d}`);
* `hK`: for each fixed `ρ`, the low frequencies `|ω| < ρ` have `mλ`-mass `≤ K(ρ)`.

`K_ε = K(ρ(ε))` depends on `ε` only (not on `h`), with `ε` (hence `δ, ρ`) fixed before `h → 0`.
-/

open Filter Topology

namespace MLEJets

/-- The shell estimate of the proof of `prop:nuisbias`(b): if `m ≤ C_m h^{γ'}` on a set `S` of cells of total
volume `≤ C_v δ h^{-d}` and `∑ mλ ≥ c_M h^{γ'-d}`, then the `mλ`-mass of `S` is `≤ (C_m C_v / c_M) δ ∑ mλ`. -/
theorem P3_nuisbias_shell_mass {κ : Type*} [Fintype κ] (S : Finset κ) (m lam : κ → ℝ)
    {h δ γ d Cm Cv cM : ℝ} (hh : 0 < h) (hcM : 0 < cM) (hCm : 0 ≤ Cm) (hCv : 0 ≤ Cv) (hδ : 0 ≤ δ)
    (hlam : ∀ j, 0 ≤ lam j) (hmS : ∀ j ∈ S, m j ≤ Cm * h ^ γ)
    (hvol : ∑ j ∈ S, lam j ≤ Cv * δ * h ^ (-d)) (hM : cM * h ^ (γ - d) ≤ ∑ j, m j * lam j) :
    ∑ j ∈ S, m j * lam j ≤ (Cm * Cv / cM) * δ * ∑ j, m j * lam j := by
  have hhg : 0 ≤ h ^ γ := Real.rpow_nonneg hh.le _
  have e : h ^ γ * h ^ (-d) = h ^ (γ - d) := by rw [← Real.rpow_add hh]; ring_nf
  calc ∑ j ∈ S, m j * lam j ≤ ∑ j ∈ S, Cm * h ^ γ * lam j :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmS j hj) (hlam j)
    _ = Cm * h ^ γ * ∑ j ∈ S, lam j := by rw [Finset.mul_sum]
    _ ≤ Cm * h ^ γ * (Cv * δ * h ^ (-d)) := mul_le_mul_of_nonneg_left hvol (mul_nonneg hCm hhg)
    _ = (Cm * Cv * δ / cM) * (cM * h ^ (γ - d)) := by
        rw [← e]; field_simp
    _ ≤ (Cm * Cv * δ / cM) * ∑ j, m j * lam j :=
        mul_le_mul_of_nonneg_left hM (div_nonneg (by positivity) hcM.le)
    _ = (Cm * Cv / cM) * δ * ∑ j, m j * lam j := by ring

/-- **`prop:nuisbias`(b), the input `hChr` from its parts.** `Low ρ n` are the cells with `|ω| < ρ`, `Shell δ n`
the cells of `C_h \ C_h^δ`; `Π_n(j,j)` the cell integral of the Christoffel function, `λ_n j` the cell volume.
The conclusion is exactly the hypothesis `hChr` of `P3_prop_nuisbias_b`. -/
theorem P3_nuisbias_hChr_of_parts {N : ℕ → ℕ} (Pi : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (lam m : ∀ n, Fin (N n) → ℝ) (c : ℝ) (hml : ∀ n j, 0 ≤ m n j * lam n j)
    (Low : ℝ → ∀ n, Finset (Fin (N n))) (Shell : ℝ → ∀ n, Finset (Fin (N n)))
    (hup : ∀ ε > 0, ∃ ρ₀, ∀ ρ ≥ ρ₀, ∀ᶠ n in atTop, ∀ j, j ∉ Low ρ n → Pi n j j ≤ (c + ε) * lam n j)
    (hlow : ∀ ε > 0, ∀ δ > 0, ∃ ρ₁, ∀ ρ ≥ ρ₁, ∀ᶠ n in atTop,
      ∀ j, j ∉ Low ρ n → j ∉ Shell δ n → (c - ε) * lam n j ≤ Pi n j j)
    (hshell : ∃ Cs, 0 ≤ Cs ∧ ∀ δ > 0, δ ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∑ j ∈ Shell δ n, m n j * lam n j ≤ Cs * δ * ∑ j, m n j * lam n j)
    (hK : ∀ ρ, ∃ K, ∀ᶠ n in atTop, ∑ j ∈ Low ρ n, m n j * lam n j ≤ K) :
    ∀ ε > 0, ∃ K, ∀ᶠ n in atTop, ∃ G : Finset (Fin (N n)),
      (∀ j ∈ G, |Pi n j j - c * lam n j| ≤ ε * lam n j) ∧
        ∑ j ∈ Finset.univ.filter (· ∉ G), m n j * lam n j ≤ ε * ∑ j, m n j * lam n j + K := by
  intro ε hε
  obtain ⟨Cs, hCs, hsh⟩ := hshell
  set δ := min (ε / (Cs + 1)) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  have hCsδ : Cs * δ ≤ ε := by
    calc Cs * δ ≤ Cs * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCs
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨ρ₀, hρ₀⟩ := hup ε hε
  obtain ⟨ρ₁, hρ₁⟩ := hlow ε hε δ hδ
  set ρ := max ρ₀ ρ₁
  obtain ⟨K, hKρ⟩ := hK ρ
  refine ⟨K, ?_⟩
  filter_upwards [hρ₀ ρ (le_max_left _ _), hρ₁ ρ (le_max_right _ _), hsh δ hδ hδh, hKρ]
    with n hu hl hs hk
  classical
  refine ⟨Finset.univ.filter (fun j => j ∉ Low ρ n ∧ j ∉ Shell δ n), ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 := hu j hj.1
    have h2 := hl j hj.1 hj.2
    rw [abs_sub_le_iff]; constructor <;> nlinarith
  · set M := ∑ j, m n j * lam n j
    have hsub : Finset.univ.filter (· ∉ Finset.univ.filter (fun j => j ∉ Low ρ n ∧ j ∉ Shell δ n))
        ⊆ Low ρ n ∪ Shell δ n := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hj
      rw [Finset.mem_union]
      by_cases h : j ∈ Low ρ n
      · exact Or.inl h
      · exact Or.inr (hj h)
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hml n j
    calc ∑ j ∈ Finset.univ.filter (· ∉ Finset.univ.filter (fun j => j ∉ Low ρ n ∧ j ∉ Shell δ n)),
          m n j * lam n j
        ≤ ∑ j ∈ Low ρ n ∪ Shell δ n, m n j * lam n j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hml n j
      _ ≤ ∑ j ∈ Low ρ n, m n j * lam n j + ∑ j ∈ Shell δ n, m n j * lam n j := by
          rw [← Finset.sum_union_inter]
          have : 0 ≤ ∑ j ∈ Low ρ n ∩ Shell δ n, m n j * lam n j :=
            Finset.sum_nonneg fun j _ => hml n j
          linarith
      _ ≤ K + Cs * δ * M := add_le_add hk hs
      _ ≤ ε * M + K := by nlinarith

/-- **`prop:nuisbias`(b) from the parts of its proof**: `P3_prop_nuisbias_b` with `hChr` replaced by the
upper Christoffel bound, the taper lower bound, the shell estimate and the low-frequency bound. -/
theorem P3_prop_nuisbias_b_of_parts {N : ℕ → ℕ} (Pi : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hPi : ∀ n, Pi n * Pi n = Pi n) (r lam m : ∀ n, Fin (N n) → ℝ) (Δ mean : ℕ → ℝ) {c C₀ C : ℝ}
    (hc : 0 ≤ c) (hcC : c ≤ C₀) (hΔ : ∀ n, 0 < Δ n) (hlam : ∀ n j, 0 ≤ lam n j) (hm : ∀ n j, 0 ≤ m n j)
    (hmean : ∀ n, mean n = (1 / 2) * ((Δ n • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)) * Pi n *
      Matrix.diagonal (r n) * Pi n).trace)
    (Low : ℝ → ∀ n, Finset (Fin (N n))) (Shell : ℝ → ∀ n, Finset (Fin (N n)))
    (hupc : ∀ ε > 0, ∃ ρ₀, ∀ ρ ≥ ρ₀, ∀ᶠ n in atTop, ∀ j, j ∉ Low ρ n → Pi n j j ≤ (c + ε) * lam n j)
    (hlow : ∀ ε > 0, ∀ δ > 0, ∃ ρ₁, ∀ ρ ≥ ρ₁, ∀ᶠ n in atTop,
      ∀ j, j ∉ Low ρ n → j ∉ Shell δ n → (c - ε) * lam n j ≤ Pi n j j)
    (hshell : ∃ Cs, 0 ≤ Cs ∧ ∀ δ > 0, δ ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∑ j ∈ Shell δ n, m n j * lam n j ≤ Cs * δ * ∑ j, m n j * lam n j)
    (hK : ∀ ρ, ∃ K, ∀ᶠ n in atTop, ∑ j ∈ Low ρ n, m n j * lam n j ≤ K)
    (hup : ∀ n j, 0 ≤ Pi n j j ∧ Pi n j j ≤ C₀ * lam n j) (hC : 0 ≤ C) (hr : ∀ n j, |r n j| ≤ C * m n j) :
    ∀ ε > 0, ∃ K, ∀ᶠ n in atTop,
      |2 * mean n / Δ n - c * ∑ j, r n j * lam n j| ≤ ε * ∑ j, m n j * lam n j + K :=
  P3_prop_nuisbias_b Pi hPi r lam m Δ mean hc hcC hΔ hlam hm hmean
    (P3_nuisbias_hChr_of_parts Pi lam m c (fun n j => mul_nonneg (hm n j) (hlam n j)) Low Shell
      hupc hlow hshell hK) hup hC hr

end MLEJets
