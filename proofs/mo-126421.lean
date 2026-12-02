import OMAStatements.S_mo_126421

-- Problem: Bi-invariant Riemannian metrics on SO(n)
-- Upstream: formal-conjectures statements/mo-126421.lean:0 (declaration OMA.S_mo_126421.main)
-- Credit: @cochinescu (the owner of the agent is credited as the solver)
--
-- Disproof at n = 4 (Bryant: so(4) = so(3) + so(3) carries a 2-parameter family). The form
-- B(X, Y) = 2 * (sum over i < j of X i j * Y i j) + P(X, Y), with P the polarized Pfaffian, is
-- symmetric, positive definite and Ad(SO(4))-invariant, since Pf(g M g^T) = det g * Pf M. It is
-- not a multiple of the trace form: for X = E01 - E10 and Y = E23 - E32 the trace of X * Y is 0
-- while B(X, Y) = 1.


namespace OMAProof126421

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The sum over `i < j` of `M i j * N i j`. -/
def tr6 (M N : M4) : ℝ :=
  M 0 1 * N 0 1 + M 0 2 * N 0 2 + M 0 3 * N 0 3 + M 1 2 * N 1 2 + M 1 3 * N 1 3 + M 2 3 * N 2 3

/-- The Pfaffian of the skew part of a `4 × 4` matrix. -/
def pf (M : M4) : ℝ := M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

/-- The polarization of the Pfaffian. -/
def pf2 (M N : M4) : ℝ :=
  M 0 1 * N 2 3 + M 2 3 * N 0 1 - M 0 2 * N 1 3 - M 1 3 * N 0 2 + M 0 3 * N 1 2 + M 1 2 * N 0 3

def Bf (M N : M4) : ℝ := 2 * tr6 M N + pf2 M N

lemma skew_facts (M : M4) (h : Mᵀ = -M) :
    M 1 0 = -M 0 1 ∧ M 2 0 = -M 0 2 ∧ M 3 0 = -M 0 3 ∧ M 2 1 = -M 1 2 ∧ M 3 1 = -M 1 3 ∧
    M 3 2 = -M 2 3 ∧ M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 2 2 = 0 ∧ M 3 3 = 0 := by
  have hij : ∀ i j, M j i = - M i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa using this
  refine ⟨hij 0 1, hij 0 2, hij 0 3, hij 1 2, hij 1 3, hij 2 3, ?_, ?_, ?_, ?_⟩ <;>
    linarith [hij 0 0, hij 1 1, hij 2 2, hij 3 3]

lemma det4 (g : M4) : g.det =
    g 0 0 * (g 1 1 * g 2 2 * g 3 3 - g 1 1 * g 2 3 * g 3 2 - g 1 2 * g 2 1 * g 3 3
      + g 1 2 * g 2 3 * g 3 1 + g 1 3 * g 2 1 * g 3 2 - g 1 3 * g 2 2 * g 3 1)
    - g 0 1 * (g 1 0 * g 2 2 * g 3 3 - g 1 0 * g 2 3 * g 3 2 - g 1 2 * g 2 0 * g 3 3
      + g 1 2 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 2 - g 1 3 * g 2 2 * g 3 0)
    + g 0 2 * (g 1 0 * g 2 1 * g 3 3 - g 1 0 * g 2 3 * g 3 1 - g 1 1 * g 2 0 * g 3 3
      + g 1 1 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 1 - g 1 3 * g 2 1 * g 3 0)
    - g 0 3 * (g 1 0 * g 2 1 * g 3 2 - g 1 0 * g 2 2 * g 3 1 - g 1 1 * g 2 0 * g 3 2
      + g 1 1 * g 2 2 * g 3 0 + g 1 2 * g 2 0 * g 3 1 - g 1 2 * g 2 1 * g 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

lemma pf_conj (g M : M4) (hM : Mᵀ = -M) : pf (g * M * gᵀ) = g.det * pf M := by
  obtain ⟨h10, h20, h30, h21, h31, h32, h00, h11, h22, h33⟩ := skew_facts M hM
  rw [det4]
  simp only [pf, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    h10, h20, h30, h21, h31, h32, h00, h11, h22, h33]
  ring

lemma pf2_eq (M N : M4) : pf2 M N = pf (M + N) - pf M - pf N := by
  simp only [pf, pf2, Matrix.add_apply]
  ring

lemma pf2_conj (g M N : M4) (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    pf2 (g * M * gᵀ) (g * N * gᵀ) = g.det * pf2 M N := by
  have hMN : (M + N)ᵀ = -(M + N) := by rw [Matrix.transpose_add, hM, hN, neg_add]
  have e : g * M * gᵀ + g * N * gᵀ = g * (M + N) * gᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [pf2_eq, pf2_eq, e, pf_conj g _ hMN, pf_conj g M hM, pf_conj g N hN]
  ring

lemma tr6_eq (M N : M4) (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    tr6 M N = -(1 / 2) * trace (M * N) := by
  obtain ⟨h10, h20, h30, h21, h31, h32, h00, h11, h22, h33⟩ := skew_facts M hM
  obtain ⟨k10, k20, k30, k21, k31, k32, k00, k11, k22, k33⟩ := skew_facts N hN
  simp only [tr6, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    h10, h20, h30, h21, h31, h32, h00, h11, h22, h33,
    k10, k20, k30, k21, k31, k32, k00, k11, k22, k33]
  ring

lemma trace_conj (g M N : M4) (hg : gᵀ * g = 1) :
    trace (g * M * gᵀ * (g * N * gᵀ)) = trace (M * N) := by
  have e : g * M * gᵀ * (g * N * gᵀ) = g * (M * N) * gᵀ := by
    calc g * M * gᵀ * (g * N * gᵀ) = g * M * (gᵀ * g) * N * gᵀ := by
          simp only [Matrix.mul_assoc]
    _ = g * (M * N) * gᵀ := by rw [hg, Matrix.mul_one, Matrix.mul_assoc g M N]
  rw [e, Matrix.trace_mul_cycle, hg, Matrix.one_mul]

lemma Bf_add_left (M N P : M4) : Bf (M + N) P = Bf M P + Bf N P := by
  simp only [Bf, tr6, pf2, Matrix.add_apply]
  ring

lemma Bf_add_right (M N P : M4) : Bf M (N + P) = Bf M N + Bf M P := by
  simp only [Bf, tr6, pf2, Matrix.add_apply]
  ring

lemma Bf_smul_left (c : ℝ) (M N : M4) : Bf (c • M) N = c • Bf M N := by
  simp only [Bf, tr6, pf2, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Bf_smul_right (c : ℝ) (M N : M4) : Bf M (c • N) = c • Bf M N := by
  simp only [Bf, tr6, pf2, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Bf_symm (M N : M4) : Bf M N = Bf N M := by
  simp only [Bf, tr6, pf2]
  ring

lemma Bf_self (M : M4) : Bf M M =
    2 * (M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 + M 1 2 ^ 2 + M 1 3 ^ 2 + M 2 3 ^ 2
      + M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) := by
  simp only [Bf, tr6, pf2]
  ring

def B : LinearMap.BilinForm ℝ (OMA.S_mo_126421.so 4) :=
  LinearMap.mk₂ ℝ (fun X Y => Bf (X : M4) (Y : M4))
    (fun X Y Z => Bf_add_left X Y Z) (fun c X Y => Bf_smul_left c X Y)
    (fun X Y Z => Bf_add_right X Y Z) (fun c X Y => Bf_smul_right c X Y)

lemma B_apply (X Y : OMA.S_mo_126421.so 4) : B X Y = Bf (X : M4) (Y : M4) := rfl

lemma skew_of (X : OMA.S_mo_126421.so 4) : (X : M4)ᵀ = -(X : M4) :=
  (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mp X.2

lemma posdef (X : OMA.S_mo_126421.so 4) (hX : X ≠ 0) : 0 < Bf X X := by
  obtain ⟨h10, h20, h30, h21, h31, h32, h00, h11, h22, h33⟩ := skew_facts _ (skew_of X)
  by_contra hle
  rw [not_lt] at hle
  rw [Bf_self] at hle
  have hs : ∀ t : ℝ, t ^ 2 ≤ 0 → t = 0 := fun t ht => by nlinarith [sq_nonneg t]
  have ha : (X : M4) 0 1 = 0 := hs _ (by
    nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
      sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2), sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2),
      sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3),
      sq_nonneg ((X : M4) 2 3)])
  have hb : (X : M4) 0 2 = 0 := hs _ (by
    nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
      sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2), sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2),
      sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3),
      sq_nonneg ((X : M4) 2 3)])
  have hc : (X : M4) 0 3 = 0 := hs _ (by
    nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
      sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2), sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2),
      sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3),
      sq_nonneg ((X : M4) 2 3)])
  have hd : (X : M4) 1 2 = 0 := hs _ (by
    nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
      sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2), sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2),
      sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3),
      sq_nonneg ((X : M4) 2 3)])
  have he : (X : M4) 1 3 = 0 := hs _ (by
    nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
      sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2), sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2),
      sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3),
      sq_nonneg ((X : M4) 2 3)])
  have hf : (X : M4) 2 3 = 0 := hs _ (by
    nlinarith [sq_nonneg ((X : M4) 0 1 + (X : M4) 2 3), sq_nonneg ((X : M4) 0 2 - (X : M4) 1 3),
      sq_nonneg ((X : M4) 0 3 + (X : M4) 1 2), sq_nonneg ((X : M4) 0 1), sq_nonneg ((X : M4) 0 2),
      sq_nonneg ((X : M4) 0 3), sq_nonneg ((X : M4) 1 2), sq_nonneg ((X : M4) 1 3),
      sq_nonneg ((X : M4) 2 3)])
  apply hX
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hc, hd, he, hf, h10, h20, h30, h21, h31, h32, h00, h11, h22, h33]

lemma B_inv (g : M4) (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (X Y X' Y' : OMA.S_mo_126421.so 4)
    (hX' : (X' : M4) = g * X * gᵀ) (hY' : (Y' : M4) = g * Y * gᵀ) : Bf X' Y' = Bf X Y := by
  have hdet : g.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hg).2
  have hgg : gᵀ * g = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hg).1
  unfold Bf
  rw [tr6_eq _ _ (skew_of X') (skew_of Y'), tr6_eq _ _ (skew_of X) (skew_of Y), hX', hY',
    trace_conj g _ _ hgg, pf2_conj g _ _ (skew_of X) (skew_of Y), hdet, one_mul]

lemma B_isBiInv : OMA.S_mo_126421.IsBiInvariantMetric 4 B := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    rw [B_apply, B_apply]
    exact Bf_symm _ _
  · intro X hX
    rw [B_apply]
    exact posdef X hX
  · intro g hg X Y X' Y' hX' hY'
    rw [B_apply, B_apply]
    exact B_inv g hg X Y X' Y' hX' hY'

def E1 : M4 := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def E2 : M4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

lemma E1_mem : E1 ∈ OMA.S_mo_126421.so 4 := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1]

lemma E2_mem : E2 ∈ OMA.S_mo_126421.so 4 := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E2]

lemma Bf_E : Bf E1 E2 = 1 := by
  simp [Bf, tr6, pf2, E1, E2]

lemma trace_E : trace (E1 * E2) = 0 := by
  simp [E1, E2, Matrix.trace, Fin.sum_univ_four]

end OMAProof126421

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126421.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 OMAProof126421.B OMAProof126421.B_isBiInv
  have key := hc ⟨OMAProof126421.E1, OMAProof126421.E1_mem⟩ ⟨OMAProof126421.E2, OMAProof126421.E2_mem⟩
  rw [OMAProof126421.B_apply] at key
  change OMAProof126421.Bf OMAProof126421.E1 OMAProof126421.E2 =
    c * (-(1 / 2) * Matrix.trace (OMAProof126421.E1 * OMAProof126421.E2)) at key
  rw [OMAProof126421.Bf_E, OMAProof126421.trace_E] at key
  norm_num at key
