import OMAStatements.S_oeis_a347943

-- Credit: @loeforte
/-!
# A347943 via a short window of partition differences

Write q for the distinct partition function. For a representation n = q x + q b
with x < b and x maximal, a competing pair i < j has i < x. Its right
index is j = b + d with d below 6 ⌊√b⌋ + 16. Thus we can
test for competing left indices using the differences at b, counting each
index once even when some small partition numbers coincide.

A weighted count of marked parts proves the doubling bound used here.
The two remaining tests for each b are finite and involve only q.
-/

namespace OMA.R_oeis_a347943_R2

open OMA.S_oeis_a347943 (a q)

/-- A drop from b matches a short forward increment only when both offsets vanish. -/
def H1 : Prop :=
  ∀ b i d : ℕ, 29696 < 2 * q b → i ≤ b → d < (6 * b.sqrt + 16) →
    q b - q i = q (b + d) - q b → i = b ∧ d = 0

/-- At most two earlier indices give matching drops from any x below b.
The offset zero is crucial for the repeated initial values of q. -/
def H2 : Prop :=
  ∀ b x : ℕ, x < b → 29696 < q x + q b →
    ((Finset.range x).filter (fun i =>
      q x - q i ∈ (Finset.range (6 * b.sqrt + 16)).image (fun d => q (b + d) - q b))).card ≤ 2

open Nat.Partition

/-- Raise the largest part by a positive amount. The new largest part identifies the move. -/
private theorem raiseMax {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (p : ↥(distincts n)) :
    ∃ r : ↥(distincts (n+d)), ∃ m : ℕ, ∃ t : Multiset ℕ,
      p.val.parts = m ::ₘ t ∧ r.val.parts = (m+d) ::ₘ t ∧ ∀ z ∈ t, z ≤ m := by
  have hnz : p.val.parts ≠ 0 := by
    intro he
    have hz := p.val.parts_sum
    rw [he, Multiset.sum_zero] at hz
    omega
  obtain ⟨m, hm, hmax⟩ := Multiset.exists_max_image (fun x : ℕ => x) hnz
  let t := p.val.parts.erase m
  have hp : p.val.parts = m ::ₘ t := (Multiset.cons_erase hm).symm
  have bound : ∀ z ∈ t, z ≤ m := fun z hz => hmax z (Multiset.mem_of_mem_erase hz)
  have ht : t.Nodup := by
    have nodup : p.val.parts.Nodup := (Finset.mem_filter.mp p.property).2
    rw [hp] at nodup
    exact (Multiset.nodup_cons.mp nodup).2
  let r : Nat.Partition (n+d) :=
    { parts := (m+d) ::ₘ t
      parts_pos := by
        intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · omega
        · exact p.val.parts_pos (Multiset.mem_of_mem_erase hz)
      parts_sum := by
        have h := p.val.parts_sum
        rw [hp, Multiset.sum_cons] at h
        rw [Multiset.sum_cons]
        omega }
  have hr : r ∈ distincts (n+d) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Multiset.nodup_cons.mpr
      ⟨fun h => by have := bound _ h; omega, ht⟩⟩
  exact ⟨⟨r, hr⟩, m, t, hp, rfl, bound⟩

private theorem liftMax {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∃ f : ↥(distincts n) → ↥(distincts (n+d)), Function.Injective f ∧
      ∀ p j, j ≤ d → j ∈ (f p).val.parts → j ∈ p.val.parts := by
  classical
  choose f hf using raiseMax hn hd
  refine ⟨f, ?_, ?_⟩
  · intro p r h
    obtain ⟨m, s, hp, hfp, hs⟩ := hf p
    obtain ⟨k, t, hr, hfr, ht⟩ := hf r
    rw [h, hfr] at hfp
    have he : m = k := by
      have h₁ : k+d ∈ (m+d) ::ₘ s := by rw [← hfp]; exact Multiset.mem_cons_self _ _
      have h₂ : m+d ∈ (k+d) ::ₘ t := by rw [hfp]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp h₁ with e | a
      · omega
      rcases Multiset.mem_cons.mp h₂ with e | b
      · omega
      have := hs _ a
      have := ht _ b
      omega
    subst k
    have et : t = s := (Multiset.cons_inj_right _).mp hfp
    exact Subtype.ext (Nat.Partition.ext (by rw [hp, hr, et]))
  · intro p j hj h
    obtain ⟨m,t,hp,hr,_⟩ := hf p
    have hm := p.val.parts_pos (show m ∈ p.val.parts by rw [hp]; exact Multiset.mem_cons_self _ _)
    rw [hr] at h
    rw [hp]
    rcases Multiset.mem_cons.mp h with e | ht
    · omega
    · exact Multiset.mem_cons_of_mem ht

private theorem qMono : Monotone q := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · subst n
    decide
  obtain ⟨f, hinj, _⟩ := liftMax (Nat.pos_of_ne_zero hn) (by decide : 0 < 1)
  exact Finset.card_le_card_of_injective hinj

/-- For every possible mark j, either it is already present, or we can add
it after raising the largest part by D-j. The latter partitions are
recovered by deleting j and undoing the raise. -/
private theorem mark {n D j : ℕ} (hn : 0 < n) (hj : 0 < j) (hD : 2*j ≤ D) :
    q n ≤ ((distincts n).filter (fun p => j ∈ p.parts)).card +
      ((distincts (n+D)).filter (fun p => j ∈ p.parts)).card := by
  obtain ⟨f, hf, keep⟩ := liftMax hn (show 0 < D-j by omega)
  let A := (distincts n).filter (fun p => j ∉ p.parts)
  let B := (distincts (n+D)).filter (fun p => j ∈ p.parts)
  let src : ↥A → ↥(distincts n) := fun p => ⟨p.val, (Finset.mem_filter.mp p.property).1⟩
  have ins : ∀ p : ↥A, ∃ r : ↥B, r.val.parts = j ::ₘ (f (src p)).val.parts := by
    intro p
    let u := f (src p)
    have hmiss : j ∉ u.val.parts :=
      fun h => (Finset.mem_filter.mp p.property).2 (keep (src p) j (by omega) h)
    let v : Nat.Partition (n+D) :=
      { parts := j ::ₘ u.val.parts
        parts_pos := by
          intro z hz
          rcases Multiset.mem_cons.mp hz with rfl | hz
          · exact hj
          · exact u.val.parts_pos hz
        parts_sum := by rw [Multiset.sum_cons, u.val.parts_sum]; omega }
    have hv : v ∈ distincts (n+D) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Multiset.nodup_cons.mpr ⟨hmiss, (Finset.mem_filter.mp u.property).2⟩⟩
    exact ⟨⟨v, Finset.mem_filter.mpr ⟨hv, Multiset.mem_cons_self _ _⟩⟩, rfl⟩
  choose g hg using ins
  have hcard : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injective (f := g)
    intro p r h
    have e := hg p
    rw [h, hg r] at e
    have er : src r = src p :=
      hf (Subtype.ext (Nat.Partition.ext ((Multiset.cons_inj_right j).mp e)))
    exact Subtype.ext (congrArg (fun z : ↥(distincts n) => z.val) er.symm)
  exact (Finset.card_filter_add_card_filter_not
    (p := fun p : Nat.Partition n => j ∈ p.parts) (s := distincts n)).symm.le.trans
      (Nat.add_le_add_left hcard _)

/-- The total weight of distinct marks in a partition cannot exceed its size. -/
private theorem budget (n : ℕ) (I : Finset ℕ) :
    (∑ j ∈ I, ((distincts n).filter (fun p => j ∈ p.parts)).card * j) ≤ q n * n := by
  have expand : ∀ j : ℕ, ((distincts n).filter (fun p => j ∈ p.parts)).card * j =
      ∑ p ∈ distincts n, if j ∈ p.parts then j else 0 := by
    intro j
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _p ∈ distincts n, n := by
      apply Finset.sum_le_sum
      intro p hp
      have nd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
      rw [← Finset.sum_filter]
      calc
        _ ≤ ∑ j ∈ p.parts.toFinset, j := by
          apply Finset.sum_le_sum_of_subset
          intro j hj
          exact Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
        _ = n := by
          change p.parts.toFinset.sum id = n
          rw [← Finset.sum_val, Multiset.toFinset_val, nd.dedup, p.parts_sum]
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]; rfl

/-- A covering inequality from summing all the marks with their weights. -/
theorem weighted_growth (n t : ℕ) (hn : 0 < n) :
    q n * (∑ j ∈ Finset.range (t+1), j) ≤ q n * n + q (n+2*t) * (n+2*t) := by
  let I := Finset.range (t+1)
  rw [Finset.mul_sum]
  apply le_trans _ (Nat.add_le_add (budget n I) (budget (n+2*t) I))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Nat.add_mul]
  by_cases hjz : j = 0
  · simp [hjz]
  have := Finset.mem_range.mp hj
  exact Nat.mul_le_mul_right _ (mark hn (by omega) (by omega))

/-- A pointwise square-root scale bound, without any asymptotic estimates. -/
theorem doubling (b : ℕ) (pos : 0 < b) :
    2 * q b < q (b + (6 * b.sqrt + 16)) := by
  have hpos : 0 < q b :=
    lt_of_lt_of_le (by decide : 0 < q 0) (qMono (Nat.zero_le b))
  let t := 3 * b.sqrt + 8
  have hot : 3*b + 4*t < ∑ j ∈ Finset.range (t+1), j := by
    have hsum := Finset.sum_range_id_mul_two (t+1)
    rw [Nat.add_sub_cancel] at hsum
    dsimp [t] at hsum ⊢
    nlinarith [Nat.sqrt_le_add b]
  rw [show 6 * b.sqrt + 16 = 2*t by dsimp [t]; omega]
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_left hot hpos
  apply (not_le_of_gt hlt)
  calc
    _ ≤ q b * b + q (b+2*t) * (b+2*t) := weighted_growth b t pos
    _ ≤ q b * b + 2*q b * (b+2*t) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    _ = _ := by ring

/-- No index at or beyond the far end of this window can contribute. -/
private theorem window {b j : ℕ} (hb : 29696 < 2 * q b)
    (hj : q j ≤ 2 * q b) : j < b + (6 * b.sqrt + 16) := by
  by_contra! h
  have pos : 0 < b := by
    by_contra! h
    have e : b = 0 := by omega
    rw [e] at hb
    exact (by decide : ¬29696 < 2 * q 0) hb
  exact (doubling b pos).not_ge ((qMono h).trans hj)

/-- The zero increment case of H1 rules out repetition of a large value. -/
private theorem uniqueLarge (h₁ : H1) {i j : ℕ}
    (hi : 29696 < 2 * q i) (h : q i = q j) : i = j := by
  have aux : ∀ u v : ℕ, 29696 < 2 * q v → u ≤ v → q u = q v → u = v := by
    intro u v hv huv he
    exact (h₁ v u 0 hv huv (by omega) (by simp [he])).1
  rcases le_total i j with hij | hji
  · exact aux i j (by omega) hij h
  · exact (aux j i hi hji h.symm).symm

private theorem diagonal (h₁ : H1) {b i j : ℕ}
    (hb : 29696 < 2 * q b) (hij : i ≤ j) (hs : q i + q j = 2 * q b) :
    i = b ∧ j = b := by
  have hq := qMono hij
  by_cases he : q b = q i
  · exact ⟨(uniqueLarge h₁ hb he).symm,
      (uniqueLarge h₁ hb (show q b = q j by omega)).symm⟩
  have hi : i ≤ b := by
    by_contra! h
    have := qMono h.le
    omega
  have hj : b ≤ j := by
    by_contra! h
    have := qMono h.le
    omega
  have hw := window (j := j) hb (by omega)
  have heq : b + (j - b) = j := by omega
  obtain ⟨u, v⟩ := h₁ b i (j-b) hb hi (by omega) (by rw [heq]; omega)
  exact ⟨u, by omega⟩

/-- For strict pairs, projection on the first coordinate is injective.
Choose the largest such coordinate x. Every earlier one matches a short
forward increment from the corresponding second coordinate b. -/
private theorem strict_bound (h₁ : H1) (h₂ : H2) (n : ℕ)
    (hn : 29696 < n) (S : Set (ℕ × ℕ))
    (hs : ∀ p ∈ S, p.1 < p.2 ∧ q p.1 + q p.2 = n) (hf : S.Finite) :
    S.ncard ≤ 3 := by
  have inj : Set.InjOn Prod.fst S := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' (e : i = k)
    subst k
    obtain ⟨(hij : i < j), (he : q i + q j = n)⟩ := hs _ h
    have he' : q i + q l = n := (hs _ h').2
    have := qMono hij.le
    have ej : j = l := uniqueLarge h₁ (by omega) (by omega)
    rw [ej]
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨⟨x,b⟩, hx, hmax⟩ := Set.exists_max_image S Prod.fst hf h
  obtain ⟨(hxb : x < b), (he : q x + q b = n)⟩ := hs _ hx
  have := qMono hxb.le
  have hb : 29696 < 2 * q b := by omega
  let T := (Finset.range x).filter (fun i =>
    q x - q i ∈ (Finset.range (6 * b.sqrt + 16)).image (fun d => q (b + d) - q b))
  have hT : T.card ≤ 2 := h₂ b x hxb (by omega)
  have sub : Prod.fst '' S ⊆ insert x (T : Set ℕ) := by
    rintro i ⟨⟨u,j⟩, hmem, rfl⟩
    change u ∈ insert x (T : Set ℕ)
    have hux : u ≤ x := hmax _ hmem
    rcases hux.eq_or_lt with heq | hlt
    · exact Set.mem_insert_iff.mpr (.inl heq)
    have eq : q u + q j = n := (hs _ hmem).2
    have hu := qMono hlt.le
    have hj : b ≤ j := by
      by_contra! hbj
      have := qMono hbj.le
      have ebj : b = j := uniqueLarge h₁ hb (by omega)
      omega
    have hw := window (j := j) hb (by omega)
    apply Set.mem_insert_iff.mpr
    right
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
    refine Finset.mem_image.mpr ⟨j-b, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show b + (j-b) = j by omega]
    omega
  rw [← inj.ncard_image]
  calc
    _ ≤ (insert x (T : Set ℕ)).ncard := Set.ncard_le_ncard sub (T.finite_toSet.insert x)
    _ ≤ (T : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ 3 := by rw [Set.ncard_coe_finset]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347943.main := by
  intro h₁ h₂ n hn
  let R : Set (ℕ × ℕ) := {p | q p.1 + q p.2 = n}
  change R.ncard ∈ ({0, 1, 2, 4, 6} : Finset ℕ)
  by_cases diag : ∃ b, 2 * q b = n
  · obtain ⟨b, hb⟩ := diag
    have hr : R = {(b,b)} := by
      ext ⟨i,j⟩
      change q i + q j = n ↔ (i,j) ∈ ({(b,b)} : Set (ℕ × ℕ))
      rw [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro he
        rcases le_total i j with hij | hji
        · exact diagonal h₁ (by omega) hij (by omega)
        · exact (diagonal h₁ (b := b) (by omega) hji (by omega)).symm
      · rintro ⟨rfl,rfl⟩
        omega
    rw [hr, Set.ncard_singleton]
    decide
  let S : Set (ℕ × ℕ) := {p | p.1 < p.2 ∧ q p.1 + q p.2 = n}
  have swap : R = S ∪ Prod.swap '' S := by
    ext ⟨i,j⟩
    constructor
    · intro (he : q i + q j = n)
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl ⟨h, he⟩
      · subst j
        exact (diag ⟨i, by omega⟩).elim
      · exact Or.inr ⟨(j,i), ⟨h, (Nat.add_comm _ _).trans he⟩, rfl⟩
    · rintro (h | ⟨⟨u,v⟩, h, he⟩)
      · exact h.2
      · change (v,u) = (i,j) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact (Nat.add_comm _ _).trans h.2
  have hd : Disjoint S (Prod.swap '' S) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨⟨i,j⟩, h', rfl⟩
    exact (Nat.lt_asymm h'.1 h.1)
  have hf : S.Finite := by
    by_cases h : S.Nonempty
    · obtain ⟨⟨i,j⟩, (hij : i < j), (he : q i + q j = n)⟩ := h
      have := qMono hij.le
      have hj : 29696 < 2 * q j := by omega
      apply ((Set.finite_Iio (j + (6 * j.sqrt + 16))).prod (Set.finite_Iio (j + (6 * j.sqrt + 16)))).subset
      rintro ⟨x,y⟩ ⟨_, (hxy : q x + q y = n)⟩
      exact ⟨window (j := x) hj (by omega), window (j := y) hj (by omega)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  have hs := strict_bound h₁ h₂ n hn S (fun _ h => h) hf
  rw [swap, Set.ncard_union_eq hd hf (hf.image _),
    Set.ncard_image_of_injective S Prod.swap_injective]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end OMA.R_oeis_a347943_R2
