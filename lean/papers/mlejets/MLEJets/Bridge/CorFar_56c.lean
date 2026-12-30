import MLEJets.Bridge.CorFarA_56c

/-!
# `cor:far` (supp/tool_far.tex), full statement

`FarSetting iβ noise P' f βlo βhi c C`: the bounds of sec:far-brackets on `𝒫'` (open, convex), the nuisance (and, in (c), the
noise variance) being coordinates of `p`. `𝒫 = P ⊆ 𝒫'` compact, `p₀ ∈ 𝒫`, `𝒫_far = Pfar iβ P p₀ C₀ L = {p ∈ 𝒫 : |β-β₀| ≥ C₀/L}`.
`lawG Σ` is the centred Gaussian law with covariance `Σ`, `L_n(p) = Lrat Σ₀ Σ_p`, `supEv Sig p₀ A t = {sup_A L_n ≥ -t}`.

| paper | conjunct of `cor_far_paper_56c` |
|---|---|
| (a) grids `hℤ^d ∩ D`, `L = log(1/h)`, eq:far-bandgrid, `C₀ ≥ 1`, `N = CL^{(2d+3)q}`, `κ = nL^{-2d-2}`, small `h` | 1 (`cor_far_a_56c`) |
| (b) `ass:quasi`, no noise, `L = (1/d)log n`, eq:far-bandK, `C₀ ≥ 2`, `N = CL^{κ₃q}`, `κ = nL^{-(κ₁+2)d-2}` | 2 (`cor_far_b_56c`) |
| (c) noise variance = coordinate `a` of `p`, positive on the compact `𝒫`; `L = log N_n`, `N_n = n^{1/(2β₀)}`; fill-distance hypothesis of `prop:nlorders` or `ass:nlregular` with `2m+2+d > 2(β₊+1)`; eq:far-bandK, `C₀ ≥ 2`; `N = n^C`, `κ = N_n^dL^{-(κ₁+2)d-2}` | 3 (`cor_far_c_56c`) |
| `κ₁`, `κ₃` depending on `d`, `β±` | `kap1 d βlo = 2/b₋`, `kap3 d βlo = (κ₁+2)d+4` |
| `P(sup_{far} L_n ≥ -t) ≤ Ne^{t/2-cκ}` for all `t ≥ 0`, small `h` (large `n`) | first part of each conjunct |
| with probability → 1, `L_n ≤ -(c/2)κ` on `𝒫_far`; every maximiser lies outside `𝒫_far`; `P(sup_{far} L_n ≥ -M) → 0` for every `M` | `FarConsequences` |

The constants are for a fixed truth `p₀`, a fixed `C₀` and a fixed sequence of designs, as in the paper's statement.
No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Far56c

/-- **Corollary `cor:far`**, settings (a), (b), (c); see the module docstring. -/
theorem cor_far_paper_56c (d q : ℕ) (hd : 1 ≤ d) (iβ a : Fin q) (P P' : Set (Fin q → ℝ))
    (f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (βlo βhi c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hP : IsCompact P) (hPP : P ⊆ P') (p₀ : Fin q → ℝ) (hp₀ : p₀ ∈ P) (C₀ : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    (type_of% (fun S hband (hC₀ : 1 ≤ C₀) hDb hDi n t ht =>
      cor_far_a_56c (d := d) (f := f) (βlo := βlo) (βhi := βhi) (iβ := iβ) hd S hc hC hP hPP hp₀ hband hC₀ (D := D) hDb hDi
        (n := n) (t := t) ht)) ∧
    (type_of% (fun S hband (hC₀ : 2 ≤ C₀) x hdes =>
      cor_far_b_56c (d := d) (f := f) (βlo := βlo) (βhi := βhi) (iβ := iβ) hd S hc hC hP hPP hp₀ hband hC₀ (D := D) (x := x)
        hdes)) ∧
    (type_of% (fun S hσ hband (hC₀ : 2 ≤ C₀) x hdes =>
      cor_far_c_56c (d := d) (f := f) (βlo := βlo) (βhi := βhi) (iβ := iβ) (a := a) hd S hc hC hP hPP hσ hp₀ hband hC₀ (D := D)
        (x := x) hdes)) :=
  ⟨fun S hband hC₀ hDb hDi _ _ ht => cor_far_a_56c hd S hc hC hP hPP hp₀ hband hC₀ hDb hDi ht,
    fun S hband hC₀ _ hdes => cor_far_b_56c hd S hc hC hP hPP hp₀ hband hC₀ hdes,
    fun S hσ hband hC₀ _ hdes => cor_far_c_56c hd S hc hC hP hPP hσ hp₀ hband hC₀ hdes⟩

end MLEJets.Far56c

#print axioms MLEJets.Far56c.cor_far_paper_56c
#print axioms MLEJets.Far56c.cor_far_a_56c
#print axioms MLEJets.Far56c.cor_far_b_56c
#print axioms MLEJets.Far56c.cor_far_c_56c
