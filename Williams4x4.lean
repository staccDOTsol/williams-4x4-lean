/-
  Williams4x4.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact algebraic
  certificates for Example ex:four-by-four of arXiv:2612.45226 (Dec 28, 2026):
  the sharp triple of primitive 4x4 integer matrices A, A1, A2 that are
  pairwise shift equivalent over Z+ (with integral elementary SSE witnesses
  R_i S_i = A_i, S_i R_i = A_{i+1}, det R_i = 3) and separated by the mod-9
  Jordan-block invariant s_3(h) = i (cosets {1,8}, {2,7}, {4,5} mod 9).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace Williams4x4

/-! ## Section 1: Exact 4x4 integer matrix arithmetic -/

abbrev Mat4 := Fin 4 → Fin 4 → Int

def matOfList (rows : List (List Int)) : Mat4 :=
  fun i j => ((rows.getD i.val []).getD j.val 0)

def matMul (M N : Mat4) : Mat4 :=
  fun i j =>
    M i ⟨0, by omega⟩ * N ⟨0, by omega⟩ j +
    M i ⟨1, by omega⟩ * N ⟨1, by omega⟩ j +
    M i ⟨2, by omega⟩ * N ⟨2, by omega⟩ j +
    M i ⟨3, by omega⟩ * N ⟨3, by omega⟩ j

def matEq (M N : Mat4) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      M i j == N i j

theorem matEq_iff (M N : Mat4) : matEq M N = true ↔ ∀ i j, M i j = N i j := by
  unfold matEq
  constructor
  · intro h i j
    have hi := List.all_eq_true.mp h i (by simp [List.mem_finRange])
    have hj := List.all_eq_true.mp hi j (by simp [List.mem_finRange])
    exact beq_iff_eq.mp hj
  · intro h
    apply List.all_eq_true.mpr; intro i _
    apply List.all_eq_true.mpr; intro j _
    exact beq_iff_eq.mpr (h i j)

def matPos (M : Mat4) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      decide (0 < M i j)

def matTrace (M : Mat4) : Int :=
  M ⟨0, by omega⟩ ⟨0, by omega⟩ + M ⟨1, by omega⟩ ⟨1, by omega⟩ +
  M ⟨2, by omega⟩ ⟨2, by omega⟩ + M ⟨3, by omega⟩ ⟨3, by omega⟩

def matPow (M : Mat4) : Nat → Mat4
  | 0 => fun i j => if i = j then 1 else 0
  | k + 1 => matMul (matPow M k) M

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det4 (M : Mat4) : Int :=
  let c0 : Fin 4 := ⟨0, by omega⟩
  let c1 : Fin 4 := ⟨1, by omega⟩
  let c2 : Fin 4 := ⟨2, by omega⟩
  let c3 : Fin 4 := ⟨3, by omega⟩
  M c0 c0 * det3 (M c1 c1) (M c1 c2) (M c1 c3) (M c2 c1) (M c2 c2) (M c2 c3) (M c3 c1) (M c3 c2) (M c3 c3) -
  M c0 c1 * det3 (M c1 c0) (M c1 c2) (M c1 c3) (M c2 c0) (M c2 c2) (M c2 c3) (M c3 c0) (M c3 c2) (M c3 c3) +
  M c0 c2 * det3 (M c1 c0) (M c1 c1) (M c1 c3) (M c2 c0) (M c2 c1) (M c2 c3) (M c3 c0) (M c3 c1) (M c3 c3) -
  M c0 c3 * det3 (M c1 c0) (M c1 c1) (M c1 c2) (M c2 c0) (M c2 c1) (M c2 c2) (M c3 c0) (M c3 c1) (M c3 c2)

/-! ## Section 2: The sharp 4x4 triple `A, A1, A2` and their integral SSE witnesses -/

def A0 : Mat4 := matOfList [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [18, 0, 0, 0]]
def A1 : Mat4 := matOfList [[1, 2, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [ 9, 0, 0, 0]]
def A2 : Mat4 := matOfList [[1, 1, 0, 0], [0, 1, 2, 0], [0, 0, 1, 1], [ 9, 0, 0, 0]]

def D0 : Mat4 := matOfList [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
def D1 : Mat4 := matOfList [[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
def D2 : Mat4 := matOfList [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

def R0 : Mat4 := matOfList [[ 1, -1,  0,  0], [0,  2, -1,  0], [0, 0,  2, -1], [-9, 0, 0, 3]]
def S0 : Mat4 := matOfList [[10,  6,  3,  1], [9,  5,  3,  1], [18, 9,  5,  2], [36, 18, 9, 3]]
def R1 : Mat4 := matOfList [[ 2, -1,  0,  0], [0,  1, -1,  0], [0, 0,  2, -1], [-9, 0, 0, 3]]
def S1 : Mat4 := matOfList [[ 5,  6,  3,  1], [9, 10,  6,  2], [9, 9,  5,  2], [18, 18, 9, 3]]

/-- Primitivity certificate: `A0^6`, `A1^6`, and `A2^6` are strictly positive entrywise. -/
theorem triple_primitive :
    matPos (matPow A0 6) = true ∧
    matPos (matPow A1 6) = true ∧
    matPos (matPow A2 6) = true := by
  decide

/-- Exact diagonal similarity: `D_i * A0 = A_i * D_i` for `i = 0, 1, 2`. -/
theorem diagonal_similarity :
    matEq (matMul D0 A0) (matMul A0 D0) = true ∧
    matEq (matMul D1 A0) (matMul A1 D1) = true ∧
    matEq (matMul D2 A0) (matMul A2 D2) = true := by
  decide

/-- Exact integral elementary SSE over `Z`:
    `R0 * S0 = A0`, `S0 * R0 = A1`, `R1 * S1 = A1`, `S1 * R1 = A2`, and `det R0 = det R1 = 3`. -/
theorem integral_sse_witnesses :
    matEq (matMul R0 S0) A0 = true ∧
    matEq (matMul S0 R0) A1 = true ∧
    matEq (matMul R1 S1) A1 = true ∧
    matEq (matMul S1 R1) A2 = true ∧
    det4 R0 = 3 ∧
    det4 R1 = 3 ∧
    det4 S0 = -6 ∧
    det4 S1 = -6 := by
  decide

/-- Exact short periodic-point traces: `tr(A_i^k) = 3` for all `i ∈ {0, 1, 2}` and `k ∈ {1, 2, 3}`
    (3 fixed points, zero orbits of least period 2 or 3). -/
theorem traces_period_123 :
    (matTrace (matPow A0 1) = 3 ∧ matTrace (matPow A0 2) = 3 ∧ matTrace (matPow A0 3) = 3) ∧
    (matTrace (matPow A1 1) = 3 ∧ matTrace (matPow A1 2) = 3 ∧ matTrace (matPow A1 3) = 3) ∧
    (matTrace (matPow A2 1) = 3 ∧ matTrace (matPow A2 2) = 3 ∧ matTrace (matPow A2 3) = 3) := by
  decide

/-- Characteristic polynomial `p(x) = x * (x - 1)^3 - 18`:
    `p(2) = -16 < 0 < 6 = p(3)` (so the Perron root `lambda` satisfies `2 < lambda < 3`),
    and `det4 A_i = -18`. -/
def charPoly (x : Int) : Int := x * (x - 1) ^ 3 - 18

theorem charPoly_perron_bracket_and_det :
    charPoly 2 = -16 ∧
    charPoly 3 = 6 ∧
    charPoly 2 < 0 ∧
    0 < charPoly 3 ∧
    det4 A0 = -18 ∧
    det4 A1 = -18 ∧
    det4 A2 = -18 := by
  decide

/-! ## Section 3: Mod-9 Jordan-block centralizer and distinct `s_3` cosets -/

/-- Exact mod-9 commutation theorem: ANY `4x4` integer matrix `X` satisfying
    `A0 * X ≡ X * A0 (mod 9)` has vanishing lower-left `1x3` block, strictly upper-triangular
    leading `3x3` block, and constant diagonal `X_{0,0} ≡ X_{1,1} ≡ X_{2,2} (mod 9)`. -/
theorem comm_A0_mod9_structure (X : Mat4)
    (hcomm : ∀ i j : Fin 4, matMul A0 X i j % 9 = matMul X A0 i j % 9) :
    let c0 : Fin 4 := ⟨0, by omega⟩
    let c1 : Fin 4 := ⟨1, by omega⟩
    let c2 : Fin 4 := ⟨2, by omega⟩
    let c3 : Fin 4 := ⟨3, by omega⟩
    X c3 c0 % 9 = 0 ∧ X c3 c1 % 9 = 0 ∧ X c3 c2 % 9 = 0 ∧
    X c1 c0 % 9 = 0 ∧ X c2 c0 % 9 = 0 ∧ X c2 c1 % 9 = 0 ∧
    X c0 c0 % 9 = X c1 c1 % 9 ∧ X c1 c1 % 9 = X c2 c2 % 9 := by
  let c0 : Fin 4 := ⟨0, by omega⟩
  let c1 : Fin 4 := ⟨1, by omega⟩
  let c2 : Fin 4 := ⟨2, by omega⟩
  let c3 : Fin 4 := ⟨3, by omega⟩
  have h18_zero : ∀ z : Int, (18 * z) % 9 = 0 := fun z => by
    have : 18 * z = 9 * (2 * z) := by omega
    rw [this]; exact Int.mul_emod_right 9 (2 * z)
  have h18_add_r : ∀ a b : Int, (a + b * 18) % 9 = a % 9 := fun a b => by
    rw [Int.add_emod, Int.mul_comm b 18, h18_zero b, Int.add_zero, Int.emod_emod]
  have h30' : X c3 c0 % 9 = 0 := by
    have h := hcomm c3 c0
    simp only [matMul, A0, matOfList, c0, c3, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.mul_zero, Int.mul_one, Int.add_zero] at h
    rw [h18_zero, h18_add_r] at h
    exact h.symm
  have h31' : X c3 c1 % 9 = 0 := by
    have h := hcomm c3 c1
    simp only [matMul, A0, matOfList, c1, c3, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.mul_zero, Int.mul_one, Int.add_zero] at h
    rw [h18_zero] at h
    dsimp only [c3, c0] at h30'
    dsimp only [c3, c1]
    omega
  have h32' : X c3 c2 % 9 = 0 := by
    have h := hcomm c3 c2
    simp only [matMul, A0, matOfList, c2, c3, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    rw [h18_zero] at h
    dsimp only [c3, c1] at h31'
    dsimp only [c3, c2]
    omega
  have h20' : X c2 c0 % 9 = 0 := by
    have h := hcomm c2 c1
    simp only [matMul, A0, matOfList, c1, c2, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    dsimp only [c3, c1] at h31'
    dsimp only [c2, c0]
    omega
  have h21' : X c2 c1 % 9 = 0 := by
    have h := hcomm c2 c2
    simp only [matMul, A0, matOfList, c2, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    dsimp only [c3, c2] at h32'
    dsimp only [c2, c1]
    omega
  have h10' : X c1 c0 % 9 = 0 := by
    have h := hcomm c1 c1
    simp only [matMul, A0, matOfList, c1, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    dsimp only [c2, c1] at h21'
    dsimp only [c1, c0]
    omega
  have h01d : X c0 c0 % 9 = X c1 c1 % 9 := by
    have h := hcomm c0 c1
    simp only [matMul, A0, matOfList, c0, c1, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero] at h
    dsimp only [c0, c1]
    omega
  have h12d : X c1 c1 % 9 = X c2 c2 % 9 := by
    have h := hcomm c1 c2
    simp only [matMul, A0, matOfList, c1, c2, List.getD_cons_zero, List.getD_cons_succ,
      Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    dsimp only [c1, c2]
    omega
  exact ⟨h30', h31', h32', h10', h20', h21', h01d, h12d⟩

/-- Exact cubic-residue separation mod 9:
    for every `a ∈ Z/9Z`, `a^3 % 9 ∈ {0, 1, 8}`, so the three cosets
    `{2^0 * a^3}`, `{2^1 * a^3}`, `{2^2 * a^3}` for invertible `a` (`gcd(a, 3) = 1`)
    are pairwise DISJOINT (`{1, 8}`, `{2, 7}`, `{4, 5}`)! -/
theorem mod9_cube_cosets_disjoint :
    (List.finRange 9).all (fun a =>
      (List.finRange 9).all (fun b =>
        let a3 := (a.val ^ 3) % 9
        let b3 := (b.val ^ 3) % 9
        (a.val % 3 == 0) || (b.val % 3 == 0) ||
        (((1 * a3) % 9 != (2 * b3) % 9) &&
         ((1 * a3) % 9 != (4 * b3) % 9) &&
         ((2 * a3) % 9 != (4 * b3) % 9)))) = true := by
  decide

end Williams4x4
