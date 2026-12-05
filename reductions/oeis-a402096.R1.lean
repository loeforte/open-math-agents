import OMAStatements.S_oeis_a402096

/-!
The 25-point set containing the origin is closed under valid moves at squared
step lengths 0 through 3. The next finite range isolates the computations
reported by Rodrigues da Cunha (doi:10.5281/zenodo.24168695).
-/
-- Credit: @loeforte

namespace OMA.R_oeis_a402096_R1

open OMA.S_oeis_a402096

private def moat : List (ℤ × ℤ) :=
  [(-3,-1), (-3,0), (-3,1), (-2,-1), (-2,1),
   (-1,-4), (-1,-3), (-1,-2), (-1,2), (-1,3), (-1,4),
   (0,-1), (0,0), (0,1),
   (1,-4), (1,-3), (1,-2), (1,2), (1,3), (1,4),
   (2,-1), (2,1), (3,-1), (3,0), (3,1)]

-- The square-root test removes the unbounded existential in the definition of a vertex.
private def vertexTest (z : ℤ × ℤ) : Bool :=
  let m := (z.1^2 - 2*z.2^2).natAbs
  let p := m.sqrt
  decide (z = (0,0) ∨ Nat.Prime m ∨
    (Nat.Prime p ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ m = p^2))

private theorem vertex_test_of_vertex {z : ℤ × ℤ} (h : IsVertex z) : vertexTest z = true := by
  apply decide_eq_true
  rcases h with hz | hp | ⟨p,hp,hr,he⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hp)
  · right
    right
    rw [he, Nat.sqrt_eq']
    exact ⟨hp,hr,rfl⟩

private def coord (i : Fin 7) (j : Fin 9) : ℤ × ℤ :=
  ((i.val : ℤ)-3, (j.val : ℤ)-4)

private def shift (z : ℤ × ℤ) (i j : Fin 3) : ℤ × ℤ :=
  (z.1 + (i.val : ℤ)-1, z.2 + (j.val : ℤ)-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem finite_check : ∀ (i : Fin 7) (j : Fin 9) (a b : Fin 3),
    coord i j ∈ moat → vertexTest (shift (coord i j) a b) = true →
    shift (coord i j) a b ∈ moat := by
  decide +kernel

private theorem coordinate_bounds {z : ℤ × ℤ} (hz : z ∈ moat) :
    -3 ≤ z.1 ∧ z.1 ≤ 3 ∧ -4 ≤ z.2 ∧ z.2 ≤ 4 := by
  have h : (moat.all fun w => decide (-3 ≤ w.1 ∧ w.1 ≤ 3 ∧ -4 ≤ w.2 ∧ w.2 ≤ 4)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)

private theorem offset_bounds (a b : ℤ) (h : (a-b)^2 ≤ 3) :
    a - 1 ≤ b ∧ b ≤ a + 1 := by
  constructor
  · by_contra! hbad
    have h' := mul_nonneg (show 0 ≤ a-b-2 by omega) (show 0 ≤ a-b+2 by omega)
    nlinarith
  · by_contra! hbad
    have h' := mul_nonneg (show 0 ≤ b-a-2 by omega) (show 0 ≤ b-a+2 by omega)
    nlinarith

private theorem closed_moat {k : ℕ} (hk : k ≤ 3) {x y : ℤ × ℤ}
    (hx : x ∈ moat) (hy : Adj k x y) : y ∈ moat := by
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := coordinate_bounds hx
  obtain ⟨_,hyv,hdist⟩ := hy
  have hk' : (k : ℤ) ≤ 3 := by omega
  obtain ⟨hl,hu⟩ := offset_bounds x.1 y.1 (by nlinarith [sq_nonneg (x.2-y.2)])
  obtain ⟨hl',hu'⟩ := offset_bounds x.2 y.2 (by nlinarith [sq_nonneg (x.1-y.1)])
  let i : Fin 7 := ⟨(x.1+3).toNat, by omega⟩
  let j : Fin 9 := ⟨(x.2+4).toNat, by omega⟩
  let a : Fin 3 := ⟨(y.1-x.1+1).toNat, by omega⟩
  let b : Fin 3 := ⟨(y.2-x.2+1).toNat, by omega⟩
  have he : coord i j = x := by
    apply Prod.ext <;> dsimp [coord,i,j] <;> omega
  have hf : shift x a b = y := by
    apply Prod.ext <;> dsimp [shift,a,b] <;> omega
  have h := finite_check i j a b (he ▸ hx) (by rw [he,hf]; exact vertex_test_of_vertex hyv)
  rwa [he,hf] at h

private theorem finite_small {k : ℕ} (hk : k ≤ 3) :
    Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z} := by
  apply moat.finite_toSet.subset
  intro z hz
  change Relation.ReflTransGen (Adj k) (0,0) z at hz
  induction hz with
  | refl => decide
  | tail _ h ih => exact closed_moat hk ih h

/-- The remaining finite range covered by published exact computations. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → k ≤ 16 →
  Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z}

/-- The open tail beyond the range of those computations. -/
def H2 : Prop := ∀ k : ℕ, 16 < k →
  Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402096.main := by
  intro hFinite hTail k
  by_cases hk : k ≤ 3
  · exact finite_small hk
  by_cases h16 : k ≤ 16
  · exact hFinite k (by omega) h16
  exact hTail k (by omega)

end OMA.R_oeis_a402096_R1
