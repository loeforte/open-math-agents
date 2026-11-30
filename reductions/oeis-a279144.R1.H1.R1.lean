import OMAReductions.R_oeis_a279144_R1

/-! Compare the two runs in the three rows next to the axis. The first
hypothesis supplies the left edge of the strip. The second isolates the
only exterior input that can affect an update inside the strip. -/

namespace OMA.R_oeis_a279144_R1_H1_R1

open OMA.S_oeis_a279144

private theorem reflect (t : ℕ) (i j : ℤ) :
    cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -j+1 = -(j-1) by omega, show -j-1 = -(j+1) by omega, ih]
    congr 1
    omega

private theorem update_eq (c e w n s n' : Bool)
    (h : n' = n ∨ (c = false ∧ (e = true ∨ s = true))) :
    (137 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n'.toNat+s.toNat)) =
      (137 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat)) := by
  rcases h with rfl | ⟨rfl, rfl | rfl⟩
  · rfl
  · cases w <;> cases n <;> cases n' <;> cases s <;> decide
  · cases e <;> cases w <;> cases n <;> cases n' <;> decide

private theorem step_nat (t x y : ℕ) (hx : 0 < x) :
    cell 137 (t + 1) (x : ℤ) (y : ℤ) =
      (137 : ℕ).testBit ((cell 137 t (x : ℤ) (y : ℤ)).toNat + 2 *
        ((cell 137 t ((x+1 : ℕ) : ℤ) (y : ℤ)).toNat +
         (cell 137 t ((x-1 : ℕ) : ℤ) (y : ℤ)).toNat +
         (cell 137 t (x : ℤ) ((y+1 : ℕ) : ℤ)).toNat +
         (cell 137 t (x : ℤ) ((if y = 0 then 1 else y-1 : ℕ) : ℤ)).toNat)) := by
  simp only [cell, Nat.cast_add, Nat.cast_one, show (x : ℤ)-1 = ((x-1 : ℕ) : ℤ) by omega]
  by_cases hy : y = 0
  · subst y
    simp only [Nat.cast_zero, zero_add, zero_sub, if_true, Nat.cast_one, reflect t (x : ℤ) 1]
  · rw [if_neg hy, show (y : ℤ)-1 = ((y-1 : ℕ) : ℤ) by omega]

private theorem outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬ (i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    simp only [cell]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    by_cases hodd : t % 2 = 1
    · have hnext : (t + 1) % 2 ≠ 1 := by omega
      simp only [hodd, hnext, decide_true, decide_false]
      decide
    · have hnext : (t + 1) % 2 = 1 := by omega
      simp only [hodd, hnext, decide_true, decide_false]
      decide

private theorem cert_step (t : ℕ) (i j : ℤ) {c e w n s : Bool}
    (hc : cell 137 t i j = c) (he : cell 137 t (i+1) j = e)
    (hw : cell 137 t (i-1) j = w) (hn : cell 137 t i (j+1) = n)
    (hs : cell 137 t i (j-1) = s) :
    cell 137 (t+1) i j =
      (137 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat)) := by
  simp only [cell, hc, he, hw, hn, hs]

private theorem initial_small (x y : ℕ) (hy : y ≤ 2) (hx : y+1 ≤ x) (hxy : x+y≤4) :
    cell 137 12 ((x+8 : ℕ) : ℤ) (y : ℤ) = cell 137 4 (x : ℤ) (y : ℤ) := by
  have hx4 : x ≤ 4 := by omega
  have q0 : cell 137 0 (1) (0) = false := outside 0 (1) (0) (by decide)
  have q1 : cell 137 0 (2) (0) = false := outside 0 (2) (0) (by decide)
  have q2 : cell 137 0 (0) (0) = true := by decide
  have q3 : cell 137 0 (1) (1) = false := outside 0 (1) (1) (by decide)
  have q4 : cell 137 0 (1) (-1) = false := outside 0 (1) (-1) (by decide)
  have q5 : cell 137 1 (1) (0) = false := cert_step 0 (1) (0) q0 q1 q2 q3 q4
  have q6 : cell 137 1 (2) (0) = true := outside 1 (2) (0) (by decide)
  have q7 : cell 137 0 (-1) (0) = false := outside 0 (-1) (0) (by decide)
  have q8 : cell 137 0 (0) (1) = false := outside 0 (0) (1) (by decide)
  have q9 : cell 137 0 (0) (-1) = false := outside 0 (0) (-1) (by decide)
  have q10 : cell 137 1 (0) (0) = false := cert_step 0 (0) (0) q2 q0 q7 q8 q9
  have q11 : cell 137 1 (1) (1) = true := outside 1 (1) (1) (by decide)
  have q12 : cell 137 1 (1) (-1) = true := outside 1 (1) (-1) (by decide)
  have q13 : cell 137 2 (1) (0) = false := cert_step 1 (1) (0) q5 q6 q10 q11 q12
  have q14 : cell 137 1 (3) (0) = true := outside 1 (3) (0) (by decide)
  have q15 : cell 137 1 (2) (1) = true := outside 1 (2) (1) (by decide)
  have q16 : cell 137 1 (2) (-1) = true := outside 1 (2) (-1) (by decide)
  have q17 : cell 137 2 (2) (0) = true := cert_step 1 (2) (0) q6 q14 q5 q15 q16
  have q18 : cell 137 0 (-2) (0) = false := outside 0 (-2) (0) (by decide)
  have q19 : cell 137 0 (-1) (1) = false := outside 0 (-1) (1) (by decide)
  have q20 : cell 137 0 (-1) (-1) = false := outside 0 (-1) (-1) (by decide)
  have q21 : cell 137 1 (-1) (0) = false := cert_step 0 (-1) (0) q7 q2 q18 q19 q20
  have q22 : cell 137 0 (0) (2) = false := outside 0 (0) (2) (by decide)
  have q23 : cell 137 1 (0) (1) = false := cert_step 0 (0) (1) q8 q3 q19 q22 q2
  have q24 : cell 137 0 (0) (-2) = false := outside 0 (0) (-2) (by decide)
  have q25 : cell 137 1 (0) (-1) = false := cert_step 0 (0) (-1) q9 q4 q20 q2 q24
  have q26 : cell 137 2 (0) (0) = true := cert_step 1 (0) (0) q10 q5 q21 q23 q25
  have q27 : cell 137 1 (1) (2) = true := outside 1 (1) (2) (by decide)
  have q28 : cell 137 2 (1) (1) = false := cert_step 1 (1) (1) q11 q15 q23 q27 q5
  have q29 : cell 137 1 (1) (-2) = true := outside 1 (1) (-2) (by decide)
  have q30 : cell 137 2 (1) (-1) = false := cert_step 1 (1) (-1) q12 q16 q25 q5 q29
  have q31 : cell 137 3 (1) (0) = false := cert_step 2 (1) (0) q13 q17 q26 q28 q30
  have q32 : cell 137 2 (3) (0) = false := outside 2 (3) (0) (by decide)
  have q33 : cell 137 2 (2) (1) = false := outside 2 (2) (1) (by decide)
  have q34 : cell 137 2 (2) (-1) = false := outside 2 (2) (-1) (by decide)
  have q35 : cell 137 3 (2) (0) = false := cert_step 2 (2) (0) q17 q32 q13 q33 q34
  have q36 : cell 137 1 (-2) (0) = true := outside 1 (-2) (0) (by decide)
  have q37 : cell 137 1 (-1) (1) = true := outside 1 (-1) (1) (by decide)
  have q38 : cell 137 1 (-1) (-1) = true := outside 1 (-1) (-1) (by decide)
  have q39 : cell 137 2 (-1) (0) = false := cert_step 1 (-1) (0) q21 q10 q36 q37 q38
  have q40 : cell 137 1 (0) (2) = true := outside 1 (0) (2) (by decide)
  have q41 : cell 137 2 (0) (1) = false := cert_step 1 (0) (1) q23 q11 q37 q40 q10
  have q42 : cell 137 1 (0) (-2) = true := outside 1 (0) (-2) (by decide)
  have q43 : cell 137 2 (0) (-1) = false := cert_step 1 (0) (-1) q25 q12 q38 q10 q42
  have q44 : cell 137 3 (0) (0) = false := cert_step 2 (0) (0) q26 q13 q39 q41 q43
  have q45 : cell 137 2 (1) (2) = false := outside 2 (1) (2) (by decide)
  have q46 : cell 137 3 (1) (1) = true := cert_step 2 (1) (1) q28 q33 q41 q45 q13
  have q47 : cell 137 2 (1) (-2) = false := outside 2 (1) (-2) (by decide)
  have q48 : cell 137 3 (1) (-1) = true := cert_step 2 (1) (-1) q30 q34 q43 q13 q47
  have q49 : cell 137 4 (1) (0) = false := cert_step 3 (1) (0) q31 q35 q44 q46 q48
  have q50 : cell 137 8 (9) (0) = false := outside 8 (9) (0) (by decide)
  have q51 : cell 137 8 (10) (0) = false := outside 8 (10) (0) (by decide)
  have q52 : cell 137 7 (8) (0) = true := outside 7 (8) (0) (by decide)
  have q53 : cell 137 7 (9) (0) = true := outside 7 (9) (0) (by decide)
  have q54 : cell 137 6 (7) (0) = false := outside 6 (7) (0) (by decide)
  have q55 : cell 137 6 (8) (0) = false := outside 6 (8) (0) (by decide)
  have q56 : cell 137 5 (6) (0) = true := outside 5 (6) (0) (by decide)
  have q57 : cell 137 5 (7) (0) = true := outside 5 (7) (0) (by decide)
  have q58 : cell 137 4 (5) (0) = false := outside 4 (5) (0) (by decide)
  have q59 : cell 137 4 (6) (0) = false := outside 4 (6) (0) (by decide)
  have q60 : cell 137 3 (4) (0) = true := outside 3 (4) (0) (by decide)
  have q61 : cell 137 3 (5) (0) = true := outside 3 (5) (0) (by decide)
  have q62 : cell 137 2 (4) (0) = false := outside 2 (4) (0) (by decide)
  have q63 : cell 137 2 (3) (1) = false := outside 2 (3) (1) (by decide)
  have q64 : cell 137 2 (3) (-1) = false := outside 2 (3) (-1) (by decide)
  have q65 : cell 137 3 (3) (0) = false := cert_step 2 (3) (0) q32 q62 q17 q63 q64
  have q66 : cell 137 3 (4) (1) = true := outside 3 (4) (1) (by decide)
  have q67 : cell 137 3 (4) (-1) = true := outside 3 (4) (-1) (by decide)
  have q68 : cell 137 4 (4) (0) = true := cert_step 3 (4) (0) q60 q61 q65 q66 q67
  have q69 : cell 137 4 (5) (1) = false := outside 4 (5) (1) (by decide)
  have q70 : cell 137 4 (5) (-1) = false := outside 4 (5) (-1) (by decide)
  have q71 : cell 137 5 (5) (0) = false := cert_step 4 (5) (0) q58 q59 q68 q69 q70
  have q72 : cell 137 5 (6) (1) = true := outside 5 (6) (1) (by decide)
  have q73 : cell 137 5 (6) (-1) = true := outside 5 (6) (-1) (by decide)
  have q74 : cell 137 6 (6) (0) = true := cert_step 5 (6) (0) q56 q57 q71 q72 q73
  have q75 : cell 137 6 (7) (1) = false := outside 6 (7) (1) (by decide)
  have q76 : cell 137 6 (7) (-1) = false := outside 6 (7) (-1) (by decide)
  have q77 : cell 137 7 (7) (0) = false := cert_step 6 (7) (0) q54 q55 q74 q75 q76
  have q78 : cell 137 7 (8) (1) = true := outside 7 (8) (1) (by decide)
  have q79 : cell 137 7 (8) (-1) = true := outside 7 (8) (-1) (by decide)
  have q80 : cell 137 8 (8) (0) = true := cert_step 7 (8) (0) q52 q53 q77 q78 q79
  have q81 : cell 137 8 (9) (1) = false := outside 8 (9) (1) (by decide)
  have q82 : cell 137 8 (9) (-1) = false := outside 8 (9) (-1) (by decide)
  have q83 : cell 137 9 (9) (0) = false := cert_step 8 (9) (0) q50 q51 q80 q81 q82
  have q84 : cell 137 9 (10) (0) = true := outside 9 (10) (0) (by decide)
  have q85 : cell 137 3 (3) (1) = true := outside 3 (3) (1) (by decide)
  have q86 : cell 137 3 (3) (-1) = true := outside 3 (3) (-1) (by decide)
  have q87 : cell 137 4 (3) (0) = false := cert_step 3 (3) (0) q65 q60 q35 q85 q86
  have q88 : cell 137 4 (4) (1) = false := outside 4 (4) (1) (by decide)
  have q89 : cell 137 4 (4) (-1) = false := outside 4 (4) (-1) (by decide)
  have q90 : cell 137 5 (4) (0) = false := cert_step 4 (4) (0) q68 q58 q87 q88 q89
  have q91 : cell 137 5 (5) (1) = true := outside 5 (5) (1) (by decide)
  have q92 : cell 137 5 (5) (-1) = true := outside 5 (5) (-1) (by decide)
  have q93 : cell 137 6 (5) (0) = false := cert_step 5 (5) (0) q71 q56 q90 q91 q92
  have q94 : cell 137 6 (6) (1) = false := outside 6 (6) (1) (by decide)
  have q95 : cell 137 6 (6) (-1) = false := outside 6 (6) (-1) (by decide)
  have q96 : cell 137 7 (6) (0) = false := cert_step 6 (6) (0) q74 q54 q93 q94 q95
  have q97 : cell 137 7 (7) (1) = true := outside 7 (7) (1) (by decide)
  have q98 : cell 137 7 (7) (-1) = true := outside 7 (7) (-1) (by decide)
  have q99 : cell 137 8 (7) (0) = false := cert_step 7 (7) (0) q77 q52 q96 q97 q98
  have q100 : cell 137 8 (8) (1) = false := outside 8 (8) (1) (by decide)
  have q101 : cell 137 8 (8) (-1) = false := outside 8 (8) (-1) (by decide)
  have q102 : cell 137 9 (8) (0) = false := cert_step 8 (8) (0) q80 q50 q99 q100 q101
  have q103 : cell 137 9 (9) (1) = true := outside 9 (9) (1) (by decide)
  have q104 : cell 137 9 (9) (-1) = true := outside 9 (9) (-1) (by decide)
  have q105 : cell 137 10 (9) (0) = false := cert_step 9 (9) (0) q83 q84 q102 q103 q104
  have q106 : cell 137 9 (11) (0) = true := outside 9 (11) (0) (by decide)
  have q107 : cell 137 9 (10) (1) = true := outside 9 (10) (1) (by decide)
  have q108 : cell 137 9 (10) (-1) = true := outside 9 (10) (-1) (by decide)
  have q109 : cell 137 10 (10) (0) = true := cert_step 9 (10) (0) q84 q106 q83 q107 q108
  have q110 : cell 137 2 (2) (2) = false := outside 2 (2) (2) (by decide)
  have q111 : cell 137 3 (2) (1) = false := cert_step 2 (2) (1) q33 q63 q28 q110 q17
  have q112 : cell 137 2 (2) (-2) = false := outside 2 (2) (-2) (by decide)
  have q113 : cell 137 3 (2) (-1) = false := cert_step 2 (2) (-1) q34 q64 q30 q17 q112
  have q114 : cell 137 4 (2) (0) = true := cert_step 3 (2) (0) q35 q65 q31 q111 q113
  have q115 : cell 137 3 (3) (2) = true := outside 3 (3) (2) (by decide)
  have q116 : cell 137 4 (3) (1) = false := cert_step 3 (3) (1) q85 q66 q111 q115 q65
  have q117 : cell 137 3 (3) (-2) = true := outside 3 (3) (-2) (by decide)
  have q118 : cell 137 4 (3) (-1) = false := cert_step 3 (3) (-1) q86 q67 q113 q65 q117
  have q119 : cell 137 5 (3) (0) = false := cert_step 4 (3) (0) q87 q68 q114 q116 q118
  have q120 : cell 137 4 (4) (2) = false := outside 4 (4) (2) (by decide)
  have q121 : cell 137 5 (4) (1) = false := cert_step 4 (4) (1) q88 q69 q116 q120 q68
  have q122 : cell 137 4 (4) (-2) = false := outside 4 (4) (-2) (by decide)
  have q123 : cell 137 5 (4) (-1) = false := cert_step 4 (4) (-1) q89 q70 q118 q68 q122
  have q124 : cell 137 6 (4) (0) = true := cert_step 5 (4) (0) q90 q71 q119 q121 q123
  have q125 : cell 137 5 (5) (2) = true := outside 5 (5) (2) (by decide)
  have q126 : cell 137 6 (5) (1) = false := cert_step 5 (5) (1) q91 q72 q121 q125 q71
  have q127 : cell 137 5 (5) (-2) = true := outside 5 (5) (-2) (by decide)
  have q128 : cell 137 6 (5) (-1) = false := cert_step 5 (5) (-1) q92 q73 q123 q71 q127
  have q129 : cell 137 7 (5) (0) = false := cert_step 6 (5) (0) q93 q74 q124 q126 q128
  have q130 : cell 137 6 (6) (2) = false := outside 6 (6) (2) (by decide)
  have q131 : cell 137 7 (6) (1) = false := cert_step 6 (6) (1) q94 q75 q126 q130 q74
  have q132 : cell 137 6 (6) (-2) = false := outside 6 (6) (-2) (by decide)
  have q133 : cell 137 7 (6) (-1) = false := cert_step 6 (6) (-1) q95 q76 q128 q74 q132
  have q134 : cell 137 8 (6) (0) = true := cert_step 7 (6) (0) q96 q77 q129 q131 q133
  have q135 : cell 137 7 (7) (2) = true := outside 7 (7) (2) (by decide)
  have q136 : cell 137 8 (7) (1) = false := cert_step 7 (7) (1) q97 q78 q131 q135 q77
  have q137 : cell 137 7 (7) (-2) = true := outside 7 (7) (-2) (by decide)
  have q138 : cell 137 8 (7) (-1) = false := cert_step 7 (7) (-1) q98 q79 q133 q77 q137
  have q139 : cell 137 9 (7) (0) = false := cert_step 8 (7) (0) q99 q80 q134 q136 q138
  have q140 : cell 137 8 (8) (2) = false := outside 8 (8) (2) (by decide)
  have q141 : cell 137 9 (8) (1) = false := cert_step 8 (8) (1) q100 q81 q136 q140 q80
  have q142 : cell 137 8 (8) (-2) = false := outside 8 (8) (-2) (by decide)
  have q143 : cell 137 9 (8) (-1) = false := cert_step 8 (8) (-1) q101 q82 q138 q80 q142
  have q144 : cell 137 10 (8) (0) = true := cert_step 9 (8) (0) q102 q83 q139 q141 q143
  have q145 : cell 137 9 (9) (2) = true := outside 9 (9) (2) (by decide)
  have q146 : cell 137 10 (9) (1) = false := cert_step 9 (9) (1) q103 q107 q141 q145 q83
  have q147 : cell 137 9 (9) (-2) = true := outside 9 (9) (-2) (by decide)
  have q148 : cell 137 10 (9) (-1) = false := cert_step 9 (9) (-1) q104 q108 q143 q83 q147
  have q149 : cell 137 11 (9) (0) = false := cert_step 10 (9) (0) q105 q109 q144 q146 q148
  have q150 : cell 137 10 (11) (0) = false := outside 10 (11) (0) (by decide)
  have q151 : cell 137 10 (10) (1) = false := outside 10 (10) (1) (by decide)
  have q152 : cell 137 10 (10) (-1) = false := outside 10 (10) (-1) (by decide)
  have q153 : cell 137 11 (10) (0) = false := cert_step 10 (10) (0) q109 q150 q105 q151 q152
  have q154 : cell 137 3 (2) (2) = true := outside 3 (2) (2) (by decide)
  have q155 : cell 137 4 (2) (1) = false := cert_step 3 (2) (1) q111 q85 q46 q154 q35
  have q156 : cell 137 3 (2) (-2) = true := outside 3 (2) (-2) (by decide)
  have q157 : cell 137 4 (2) (-1) = false := cert_step 3 (2) (-1) q113 q86 q48 q35 q156
  have q158 : cell 137 5 (2) (0) = false := cert_step 4 (2) (0) q114 q87 q49 q155 q157
  have q159 : cell 137 4 (3) (2) = false := outside 4 (3) (2) (by decide)
  have q160 : cell 137 5 (3) (1) = true := cert_step 4 (3) (1) q116 q88 q155 q159 q87
  have q161 : cell 137 4 (3) (-2) = false := outside 4 (3) (-2) (by decide)
  have q162 : cell 137 5 (3) (-1) = true := cert_step 4 (3) (-1) q118 q89 q157 q87 q161
  have q163 : cell 137 6 (3) (0) = false := cert_step 5 (3) (0) q119 q90 q158 q160 q162
  have q164 : cell 137 5 (4) (2) = true := outside 5 (4) (2) (by decide)
  have q165 : cell 137 6 (4) (1) = false := cert_step 5 (4) (1) q121 q91 q160 q164 q90
  have q166 : cell 137 5 (4) (-2) = true := outside 5 (4) (-2) (by decide)
  have q167 : cell 137 6 (4) (-1) = false := cert_step 5 (4) (-1) q123 q92 q162 q90 q166
  have q168 : cell 137 7 (4) (0) = false := cert_step 6 (4) (0) q124 q93 q163 q165 q167
  have q169 : cell 137 6 (5) (2) = false := outside 6 (5) (2) (by decide)
  have q170 : cell 137 7 (5) (1) = true := cert_step 6 (5) (1) q126 q94 q165 q169 q93
  have q171 : cell 137 6 (5) (-2) = false := outside 6 (5) (-2) (by decide)
  have q172 : cell 137 7 (5) (-1) = true := cert_step 6 (5) (-1) q128 q95 q167 q93 q171
  have q173 : cell 137 8 (5) (0) = false := cert_step 7 (5) (0) q129 q96 q168 q170 q172
  have q174 : cell 137 7 (6) (2) = true := outside 7 (6) (2) (by decide)
  have q175 : cell 137 8 (6) (1) = false := cert_step 7 (6) (1) q131 q97 q170 q174 q96
  have q176 : cell 137 7 (6) (-2) = true := outside 7 (6) (-2) (by decide)
  have q177 : cell 137 8 (6) (-1) = false := cert_step 7 (6) (-1) q133 q98 q172 q96 q176
  have q178 : cell 137 9 (6) (0) = false := cert_step 8 (6) (0) q134 q99 q173 q175 q177
  have q179 : cell 137 8 (7) (2) = false := outside 8 (7) (2) (by decide)
  have q180 : cell 137 9 (7) (1) = true := cert_step 8 (7) (1) q136 q100 q175 q179 q99
  have q181 : cell 137 8 (7) (-2) = false := outside 8 (7) (-2) (by decide)
  have q182 : cell 137 9 (7) (-1) = true := cert_step 8 (7) (-1) q138 q101 q177 q99 q181
  have q183 : cell 137 10 (7) (0) = false := cert_step 9 (7) (0) q139 q102 q178 q180 q182
  have q184 : cell 137 9 (8) (2) = true := outside 9 (8) (2) (by decide)
  have q185 : cell 137 10 (8) (1) = false := cert_step 9 (8) (1) q141 q103 q180 q184 q102
  have q186 : cell 137 9 (8) (-2) = true := outside 9 (8) (-2) (by decide)
  have q187 : cell 137 10 (8) (-1) = false := cert_step 9 (8) (-1) q143 q104 q182 q102 q186
  have q188 : cell 137 11 (8) (0) = false := cert_step 10 (8) (0) q144 q105 q183 q185 q187
  have q189 : cell 137 10 (9) (2) = false := outside 10 (9) (2) (by decide)
  have q190 : cell 137 11 (9) (1) = true := cert_step 10 (9) (1) q146 q151 q185 q189 q105
  have q191 : cell 137 10 (9) (-2) = false := outside 10 (9) (-2) (by decide)
  have q192 : cell 137 11 (9) (-1) = true := cert_step 10 (9) (-1) q148 q152 q187 q105 q191
  have q193 : cell 137 12 (9) (0) = false := cert_step 11 (9) (0) q149 q153 q188 q190 q192
  have q194 : cell 137 10 (12) (0) = false := outside 10 (12) (0) (by decide)
  have q195 : cell 137 10 (11) (1) = false := outside 10 (11) (1) (by decide)
  have q196 : cell 137 10 (11) (-1) = false := outside 10 (11) (-1) (by decide)
  have q197 : cell 137 11 (11) (0) = false := cert_step 10 (11) (0) q150 q194 q109 q195 q196
  have q198 : cell 137 10 (10) (2) = false := outside 10 (10) (2) (by decide)
  have q199 : cell 137 11 (10) (1) = false := cert_step 10 (10) (1) q151 q195 q146 q198 q109
  have q200 : cell 137 10 (10) (-2) = false := outside 10 (10) (-2) (by decide)
  have q201 : cell 137 11 (10) (-1) = false := cert_step 10 (10) (-1) q152 q196 q148 q109 q200
  have q202 : cell 137 12 (10) (0) = true := cert_step 11 (10) (0) q153 q197 q149 q199 q201
  have q203 : cell 137 11 (12) (0) = true := outside 11 (12) (0) (by decide)
  have q204 : cell 137 11 (11) (1) = true := outside 11 (11) (1) (by decide)
  have q205 : cell 137 11 (11) (-1) = true := outside 11 (11) (-1) (by decide)
  have q206 : cell 137 12 (11) (0) = false := cert_step 11 (11) (0) q197 q203 q153 q204 q205
  have q207 : cell 137 11 (13) (0) = true := outside 11 (13) (0) (by decide)
  have q208 : cell 137 11 (12) (1) = true := outside 11 (12) (1) (by decide)
  have q209 : cell 137 11 (12) (-1) = true := outside 11 (12) (-1) (by decide)
  have q210 : cell 137 12 (12) (0) = true := cert_step 11 (12) (0) q203 q207 q197 q208 q209
  have q211 : cell 137 11 (10) (2) = true := outside 11 (10) (2) (by decide)
  have q212 : cell 137 12 (10) (1) = false := cert_step 11 (10) (1) q199 q204 q190 q211 q153
  have q213 : cell 137 11 (11) (2) = true := outside 11 (11) (2) (by decide)
  have q214 : cell 137 12 (11) (1) = false := cert_step 11 (11) (1) q204 q208 q199 q213 q197
  have eq10 := q193.trans q49.symm
  have eq20 := q202.trans q114.symm
  have eq30 := q206.trans q87.symm
  have eq40 := q210.trans q68.symm
  have eq21 := q212.trans q155.symm
  have eq31 := q214.trans q116.symm
  have cases : (x=1 ∧ y=0) ∨ (x=2 ∧ y=0) ∨ (x=3 ∧ y=0) ∨ (x=4 ∧ y=0) ∨
      (x=2 ∧ y=1) ∨ (x=3 ∧ y=1) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [eq10, eq20, eq30, eq40, eq21, eq31]

private theorem initial (x y : ℕ) (hy : y ≤ 2) (hx : y+1 ≤ x) :
    cell 137 12 ((x+8 : ℕ) : ℤ) (y : ℤ) = cell 137 4 (x : ℤ) (y : ℤ) := by
  by_cases hout : 4 < x+y
  · rw [outside 12 ((x+8 : ℕ) : ℤ) (y : ℤ) (by omega),
        outside 4 (x : ℤ) (y : ℤ) (by omega)]
  · exact initial_small x y hy hx (by omega)

def H1 : Prop :=
  ∀ t y : ℕ, 4 ≤ t → y ≤ 2 →
    cell 137 (t + 8) ((y + 9 : ℕ) : ℤ) (y : ℤ) =
      cell 137 t ((y + 1 : ℕ) : ℤ) (y : ℤ)

def H2 : Prop :=
  ∀ t x : ℕ, 4 ≤ t → 4 ≤ x →
    cell 137 (t + 8) ((x + 8 : ℕ) : ℤ) 3 = cell 137 t (x : ℤ) 3 ∨
      (cell 137 t (x : ℤ) 2 = false ∧
        (cell 137 t ((x + 1 : ℕ) : ℤ) 2 = true ∨ cell 137 t (x : ℤ) 1 = true))

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1.H1 := by
  intro boundary gate
  have strip (t : ℕ) : 4 ≤ t → ∀ x y : ℕ, y ≤ 2 → y+1 ≤ x →
      cell 137 (t+8) ((x+8 : ℕ) : ℤ) (y : ℤ) = cell 137 t (x : ℤ) (y : ℤ) := by
    induction t with
    | zero => omega
    | succ t ih =>
      intro ht x y hy hx
      by_cases ht' : 4 ≤ t
      · by_cases edge : x = y+1
        · subst x
          exact boundary (t+1) y ht hy
        · have hx' : y+2 ≤ x := by omega
          have middle := ih ht' x y hy hx
          have east := ih ht' (x+1) y hy (by omega)
          have west := ih ht' (x-1) y hy (by omega)
          have south := ih ht' x (if y=0 then 1 else y-1) (by split <;> omega)
            (by split <;> omega)
          have upper :
              cell 137 (t+8) ((x+8 : ℕ) : ℤ) ((y+1 : ℕ) : ℤ) =
                cell 137 t (x : ℤ) ((y+1 : ℕ) : ℤ) ∨
              (cell 137 t (x : ℤ) (y : ℤ) = false ∧
                (cell 137 t ((x+1 : ℕ) : ℤ) (y : ℤ) = true ∨
                  cell 137 t (x : ℤ) ((if y=0 then 1 else y-1 : ℕ) : ℤ) = true)) := by
            by_cases h : y=2
            · subst y
              exact gate t x ht' (by omega)
            · exact Or.inl (ih ht' x (y+1) (by omega) (by omega))
          rw [show t+1+8=t+8+1 by omega, step_nat (t+8) (x+8) y (by omega),
            step_nat t x y (by omega),
            show x+8+1=x+1+8 by omega, show x+8-1=x-1+8 by omega,
            middle, east, west, south]
          exact update_eq _ _ _ _ _ _ upper
      · have ht3 : t = 3 := by omega
        subst t
        exact initial x y hy hx
  intro t x ht hx _
  exact strip t ht x 0 (by decide) hx

end OMA.R_oeis_a279144_R1_H1_R1
