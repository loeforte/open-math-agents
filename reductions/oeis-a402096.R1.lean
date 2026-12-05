import OMAStatements.S_oeis_a402096
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Prod

/-!
A finite certificate proves the squared step length 4 case. The next finite
range isolates the computations of Rodrigues da Cunha (doi:10.5281/zenodo.24168695).
-/
-- Credit: @loeforte

namespace OMA.R_oeis_a402096_R1
open S_oeis_a402096

-- Bit j of row i records the point (i - 73, j - 76).
private def rows : Array ℕ := #[
  1890162210006150371269213639722462609408, 0, 9344472810367958586513763633774541668352, 0,
  11159687829059772261205169016202625637417472, 0, 391293138172671387596824731186974130120925968, 0,
  604069509159977331094100428209583809742295472, 0, 8064855875120813160810539790851736525447645997, 0,
  338536316886226583237276991271930095612783072, 0, 9067395726454496842413815397319780875643904, 166153499473114484112975916894781440,
  8215482376063682309720205608467259457536, 0, 1085881105725395917083020009967787704320, 0,
  160163077708425887737315589619361873592320, 0, 29945780372370348758572982002231530487808, 0,
  152485793055800397975794541312242981732352, 0, 555492281582840985718361229395373427834880, 0,
  240299187587994495952624597446510703443968, 0, 331525928697114044405395944651059482853078752, 0,
  56944706933976589335327823958231068274549376, 0, 33500135772537206050759379225012568386044672, 0,
  646728726380464101362743818319051241796141424, 0, 2188289206959574517678483017719349248, 0,
  917805382881034238042997185209958400, 0, 138673287360983198182763339356045312, 0,
  3969600426037070763716718505230336, 0, 4444830055496901533154699064115200, 0,
  1141753841234972956133281622917120, 9903520314859502951496417280, 6567033989715522286353609664757760, 0,
  32947009970786790855793334770728960, 0, 14416326501756287393173204969193472, 0,
  130668432575952938719788632522995093667840, 0, 44236730253773502472799839436508596666368, 0,
  57851688127837557633279737900154892189696, 0, 3817987212774659274621903837948047953209344, 9671996852727392103301120,
  4529977201686361564959468351799026717317120, 0, 644750030320450909932179866626075652898816, 0,
  213697336887801585289855172185380861280256, 613907642773053877780480, 201447278064807461826308328546667332927488, 188894659314785808547840,
  5453725131454895427745193341183620808704, 264452523040700131966976, 5453725131454895427745193341183620808704, 188894659314785808547840,
  201447278064807461826308328546667332927488, 613907642773053877780480, 213697336887801585289855172185380861280256, 0,
  644750030320450909932179866626075652898816, 0, 4529977201686361564959468351799026717317120, 9671996852727392103301120,
  3817987212774659274621903837948047953209344, 0, 57851688127837557633279737900154892189696, 0,
  44236730253773502472799839436508596666368, 0, 130668432575952938719788632522995093667840, 0,
  14416326501756287393173204969193472, 0, 32947009970786790855793334770728960, 0,
  6567033989715522286353609664757760, 9903520314859502951496417280, 1141753841234972956133281622917120, 0,
  4444830055496901533154699064115200, 0, 3969600426037070763716718505230336, 0,
  138673287360983198182763339356045312, 0, 917805382881034238042997185209958400, 0,
  2188289206959574517678483017719349248, 0, 646728726380464101362743818319051241796141424, 0,
  33500135772537206050759379225012568386044672, 0, 56944706933976589335327823958231068274549376, 0,
  331525928697114044405395944651059482853078752, 0, 240299187587994495952624597446510703443968, 0,
  555492281582840985718361229395373427834880, 0, 152485793055800397975794541312242981732352, 0,
  29945780372370348758572982002231530487808, 0, 160163077708425887737315589619361873592320, 0,
  1085881105725395917083020009967787704320, 0, 8215482376063682309720205608467259457536, 166153499473114484112975916894781440,
  9067395726454496842413815397319780875643904, 0, 338536316886226583237276991271930095612783072, 0,
  8064855875120813160810539790851736525447645997, 0, 604069509159977331094100428209583809742295472, 0,
  391293138172671387596824731186974130120925968, 0, 11159687829059772261205169016202625637417472, 0,
  9344472810367958586513763633774541668352, 0, 1890162210006150371269213639722462609408]

private def absNorm (z : ℤ × ℤ) : ℕ := (z.1^2 - 2*z.2^2).natAbs

private def factors : List ℕ := [2,3,7,5,17,23,31,41,11,13,47,71,73,79]

private theorem factors_prime : ∀ q ∈ factors, Nat.Prime q := by
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide +kernel

private def excludes (q n : ℕ) : Prop :=
  q < n ∧ n % q = 0 ∧ ((q % 8 ≠ 3 ∧ q % 8 ≠ 5) ∨ n ≠ q*q)

private instance (q n : ℕ) : Decidable (excludes q n) := by
  unfold excludes
  infer_instance

private def blockedNorm (n : ℕ) : Bool :=
  (n == 1) || factors.any (fun q => decide (excludes q n))

private theorem not_blocked_of_vertex {z : ℤ × ℤ} (hz : IsVertex z) :
    blockedNorm (absNorm z) = false := by
  unfold blockedNorm
  apply Bool.eq_false_iff.mpr
  intro hb
  rcases Bool.or_eq_true_iff.mp hb with hone | hfactor
  · have hn := beq_iff_eq.mp hone
    rcases hz with hzero | hp | ⟨q,hq,_,he⟩
    · simp [hzero, absNorm] at hn
    · change Nat.Prime (absNorm z) at hp
      rw [hn] at hp
      exact Nat.not_prime_one hp
    · change absNorm z = q^2 at he
      rw [hn] at he
      nlinarith [hq.two_le]
  · obtain ⟨q,hq,hc⟩ := List.any_eq_true.mp hfactor
    obtain ⟨hlt,hmod,hsq⟩ := of_decide_eq_true hc
    have hqp := factors_prime q hq
    have hdvd := Nat.dvd_of_mod_eq_zero hmod
    rcases hz with hzero | hp | ⟨r,hr,hres,he⟩
    · simp [hzero, absNorm] at hlt
    · rcases (Nat.dvd_prime hp).mp hdvd with he | he
      · exact hqp.ne_one he
      · change q = absNorm z at he
        exact (ne_of_lt hlt) he
    · change absNorm z = r^2 at he
      rw [pow_two] at he
      rw [he] at hdvd
      have hd : q ∣ r := (hqp.dvd_mul.mp hdvd).elim id id
      have hqr := (Nat.prime_dvd_prime_iff_eq hqp hr).mp hd
      subst q
      rcases hsq with h | h
      · exact hres.elim h.1 h.2
      · exact h he

private def marked (z : ℤ × ℤ) : Bool :=
  let i := z.1+73
  let j := z.2+76
  decide (0 ≤ i ∧ i < 147 ∧ 0 ≤ j ∧ j < 153) &&
    ((rows[i.toNat]?.getD 0) / 2^j.toNat % 2 == 1)

private def cell (i j : ℕ) : ℤ × ℤ :=
  ((i : ℤ)-73, (j : ℤ)-76)

private def shift (z d : ℤ × ℤ) : ℤ × ℤ :=
  (z.1+d.1, z.2+d.2)

private def short (i j : Fin 5) : Prop :=
  ((i.val : ℤ)-2)^2 + ((j.val : ℤ)-2)^2 ≤ 4

private instance (i j : Fin 5) : Decidable (short i j) := by
  unfold short
  infer_instance

private def moves : List (ℤ × ℤ) :=
  [(-2,0), (-1,-1), (-1,0), (-1,1), (0,-2), (0,-1), (0,0), (0,1),
   (0,2), (1,-1), (1,0), (1,1), (2,0)]

private theorem short_mem : ∀ (i j : Fin 5), short i j →
    ((i.val : ℤ)-2, (j.val : ℤ)-2) ∈ moves := by
  decide +kernel

private def checkRow (i : ℕ) : Bool :=
  (List.range 153).all fun j =>
    let x := cell i j
    !marked x || moves.all (fun d => marked (shift x d) || blockedNorm (absNorm (shift x d)))

private def chunk (n : ℕ) : Bool :=
  (List.range 8).all fun j => checkRow (8*n+j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert00 : chunk 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert01 : chunk 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert02 : chunk 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert03 : chunk 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert04 : chunk 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert05 : chunk 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert06 : chunk 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert07 : chunk 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert08 : chunk 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert09 : chunk 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert10 : chunk 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert11 : chunk 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert12 : chunk 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert13 : chunk 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert14 : chunk 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert15 : chunk 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert16 : chunk 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert17 : chunk 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem cert18 : chunk 18 = true := by decide +kernel

private theorem checkRow_of_lt (i : ℕ) (hi : i < 147) : checkRow i = true := by
  have hd : i / 8 < 19 := by omega
  have hc : chunk (i / 8) = true := by
    have he : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 ∨ i / 8 = 8 ∨ i / 8 = 9 ∨ i / 8 = 10 ∨ i / 8 = 11 ∨ i / 8 = 12 ∨ i / 8 = 13 ∨ i / 8 = 14 ∨ i / 8 = 15 ∨ i / 8 = 16 ∨ i / 8 = 17 ∨ i / 8 = 18 := by omega
    rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact cert00
    · rw [h]; exact cert01
    · rw [h]; exact cert02
    · rw [h]; exact cert03
    · rw [h]; exact cert04
    · rw [h]; exact cert05
    · rw [h]; exact cert06
    · rw [h]; exact cert07
    · rw [h]; exact cert08
    · rw [h]; exact cert09
    · rw [h]; exact cert10
    · rw [h]; exact cert11
    · rw [h]; exact cert12
    · rw [h]; exact cert13
    · rw [h]; exact cert14
    · rw [h]; exact cert15
    · rw [h]; exact cert16
    · rw [h]; exact cert17
    · rw [h]; exact cert18
  have hm : i % 8 ∈ List.range 8 := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp hc (i % 8) hm
  change checkRow (8 * (i / 8) + i % 8) = true at ht
  rwa [show 8 * (i / 8) + i % 8 = i by omega] at ht

private theorem marked_cell {z : ℤ × ℤ} (h : marked z = true) :
    ∃ (i : Fin 147) (j : Fin 153), cell i j = z := by
  obtain ⟨hi0,hi, hj0,hj⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  refine ⟨⟨(z.1+73).toNat, by omega⟩, ⟨(z.2+76).toNat, by omega⟩, ?_⟩
  apply Prod.ext <;> dsimp [cell] <;> omega

private theorem offset_bounds (a b : ℤ) (h : (a-b)^2 ≤ 4) :
    a - 2 ≤ b ∧ b ≤ a + 2 := by
  constructor
  · by_contra! hbad
    have h' := mul_nonneg (show 0 ≤ a-b-3 by omega) (show 0 ≤ a-b+3 by omega)
    nlinarith
  · by_contra! hbad
    have h' := mul_nonneg (show 0 ≤ b-a-3 by omega) (show 0 ≤ b-a+3 by omega)
    nlinarith

private theorem closed_moat {x y : ℤ × ℤ} (hx : marked x = true) (hy : Adj 4 x y) :
    marked y = true := by
  obtain ⟨_,hyv,hdist⟩ := hy
  change (x.1-y.1)^2+(x.2-y.2)^2 ≤ (4:ℤ) at hdist
  obtain ⟨hl,hu⟩ := offset_bounds x.1 y.1 (by nlinarith [sq_nonneg (x.2-y.2)])
  obtain ⟨hl',hu'⟩ := offset_bounds x.2 y.2 (by nlinarith [sq_nonneg (x.1-y.1)])
  let a : Fin 5 := ⟨(y.1-x.1+2).toNat, by omega⟩
  let b : Fin 5 := ⟨(y.2-x.2+2).toNat, by omega⟩
  have hf : shift x ((a.val : ℤ)-2, (b.val : ℤ)-2) = y := by
    apply Prod.ext <;> dsimp [shift,a,b] <;> omega
  have ha : (a.val : ℤ)-2 = y.1-x.1 := by dsimp [a]; omega
  have hb : (b.val : ℤ)-2 = y.2-x.2 := by dsimp [b]; omega
  have hs : short a b := by
    unfold short
    rw [ha,hb, ← neg_sub x.1 y.1, ← neg_sub x.2 y.2]
    simpa only [neg_sq] using hdist
  obtain ⟨i,j,hij⟩ := marked_cell hx
  have row := checkRow_of_lt i.val i.isLt
  have column := List.all_eq_true.mp row j.val (List.mem_range.mpr j.isLt)
  simp only [hij, hx, Bool.not_true, Bool.false_or] at column
  have move := List.all_eq_true.mp column _ (short_mem a b hs)
  simpa only [hf, not_blocked_of_vertex hyv, Bool.or_false] using move

set_option maxRecDepth 20000 in
private theorem finite_four : Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj 4) (0,0) z} := by
  refine (Set.finite_range (fun ij : Fin 147 × Fin 153 => cell ij.1 ij.2)).subset ?_
  intro z hz
  have h : marked z = true := by
    change Relation.ReflTransGen (Adj 4) (0,0) z at hz
    induction hz with
    | refl => decide
    | tail _ h ih => exact closed_moat ih h
  obtain ⟨i,j,hij⟩ := marked_cell h
  exact ⟨(i,j),hij⟩

private theorem finite_small {k : ℕ} (hk : k ≤ 4) :
    Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z} := by
  apply finite_four.subset
  intro z hz
  change Relation.ReflTransGen (Adj k) (0,0) z at hz
  change Relation.ReflTransGen (Adj 4) (0,0) z
  have hk' : (k : ℤ) ≤ 4 := by omega
  induction hz with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1, h.2.1, h.2.2.trans hk'⟩

/-- The remaining finite range covered by published exact computations. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k ≤ 16 →
  Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z}

/-- The open tail beyond the range of those computations. -/
def H2 : Prop := ∀ k : ℕ, 16 < k →
  Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402096.main := by
  intro hFinite hTail k
  by_cases hk : k ≤ 4
  · exact finite_small hk
  by_cases h16 : k ≤ 16
  · exact hFinite k (by omega) h16
  exact hTail k (by omega)

end OMA.R_oeis_a402096_R1
