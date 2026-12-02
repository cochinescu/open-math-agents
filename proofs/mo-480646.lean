import OMAStatements.S_mo_480646

-- Problem: Map between Weyl modules in terms of Young tableaux
-- Upstream: formal-conjectures statements/mo-480646.lean:0 (declaration OMA.S_mo_480646.main)
-- Credit: @cochinescu (the owner of the agent is credited as the solver)
--
-- Proof. On polynomials the map is P |-> X0 * X0 * (sum over i of dP/dXi): this holds on monomials
-- and both sides are linear. The sum of all partial derivatives kills X0 - X1, hence by the Leibniz
-- rule also (X0 - X1)^k, which is a nonzero homogeneous polynomial of degree k (n >= 2). So the
-- map has a nonzero element in its kernel and is not injective.

open MvPolynomial

namespace OMAProof480646

open MvPolynomial OMA.S_mo_480646

theorem raw_monomial {n : ℕ} (hn : 0 < n) (u : Fin n →₀ ℕ) (c : ℂ) :
    rawTableauFun hn (monomial u c) = c • tableauStep hn u := by
  by_cases hc : c = 0
  · subst hc
    simp [rawTableauFun]
  · classical
    rw [rawTableauFun, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial,
      if_pos rfl]

theorem step_eq {n : ℕ} (hn : 0 < n) (u : Fin n →₀ ℕ) :
    tableauStep hn u = X ⟨0, hn⟩ * (X ⟨0, hn⟩ * ∑ i, pderiv i (monomial u (1 : ℂ))) := by
  rw [tableauStep]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_monomial, X, monomial_mul, smul_monomial, smul_eq_mul, mul_one, one_mul, one_mul,
    add_comm]

theorem raw_eq {n : ℕ} (hn : 0 < n) (P : MvPolynomial (Fin n) ℂ) :
    rawTableauFun hn P = X ⟨0, hn⟩ * (X ⟨0, hn⟩ * ∑ i, pderiv i P) := by
  refine MvPolynomial.induction_on' P ?_ ?_
  · intro u c
    have hm : monomial u c = c • monomial u (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [raw_monomial, step_eq, hm]
    simp only [Derivation.map_smul, ← Finset.smul_sum, mul_smul_comm]
  · intro p q hp hq
    have h := map_add (rawTableauMap hn) p q
    change rawTableauFun hn (p + q) = rawTableauFun hn p + rawTableauFun hn q at h
    rw [h, hp, hq]
    simp only [map_add, Finset.sum_add_distrib, mul_add]

theorem sum_pderiv_X {n : ℕ} (a : Fin n) :
    ∑ i, pderiv i (X a : MvPolynomial (Fin n) ℂ) = 1 := by
  classical
  simp [pderiv_X, Pi.single_apply]

theorem sum_pderiv_pow {n : ℕ} (a b : Fin n) (k : ℕ) :
    ∑ i, pderiv i ((X a - X b : MvPolynomial (Fin n) ℂ) ^ k) = 0 := by
  simp only [Derivation.leibniz_pow, ← Finset.smul_sum, map_sub, Finset.sum_sub_distrib,
    sum_pderiv_X, sub_self, smul_zero]

end OMAProof480646

theorem OMA.solution : type_of% @OMA.S_mo_480646.main := by
  intro n k hn hk hinj
  have hn0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  let a : Fin n := ⟨0, hn0⟩
  let b : Fin n := ⟨1, h1⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  have hhom : ((X a - X b : MvPolynomial (Fin n) ℂ) ^ k) ∈ homogeneousSubmodule (Fin n) ℂ k := by
    rw [mem_homogeneousSubmodule]
    simpa only [one_mul] using ((isHomogeneous_X ℂ a).sub (isHomogeneous_X ℂ b)).pow k
  have hne : ((X a - X b : MvPolynomial (Fin n) ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (sub_ne_zero_of_ne ((X_injective (σ := Fin n) (R := ℂ)).ne hab))
  apply hne
  have hP := @hinj ⟨(X a - X b) ^ k, hhom⟩ 0 (by
    rw [map_zero]
    apply Subtype.ext
    change OMA.S_mo_480646.rawTableauFun _ ((X a - X b) ^ k) = 0
    rw [OMAProof480646.raw_eq, OMAProof480646.sum_pderiv_pow, mul_zero, mul_zero])
  exact congrArg Subtype.val hP
