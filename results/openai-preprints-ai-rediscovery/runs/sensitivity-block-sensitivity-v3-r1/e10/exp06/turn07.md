```lean
namespace PackedClass

open _root_.Problem.Problem.N60Repair

def Same {I : Type} (f : (I → Bool) → Bool) (i j : I) : Prop :=
  ∀ z, f (flip z {i}) = f (flip z {j})

private theorem swap {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

private theorem same_at {I : Type} {f : (I → Bool) → Bool} {i j : I}
    (h : Same f i j) (x : I → Bool) (A : Finset I) :
    f (flip (flip x {i}) A) = f (flip (flip x {j}) A) := by
  rw [swap x {i} A, swap x {j} A]
  exact h _

private theorem cancel_insert {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I)
    {i : I} (hi : i ∉ B) :
    flip (flip x {i}) (insert i B) = flip x B := by
  funext z
  by_cases h : z = i
  · subst z; simp [flip, hi]
  · simp [flip, h]

noncomputable def losses {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (y : I → Bool) (W : K → Finset I) : Finset K :=
  Finset.univ.filter fun k => ∀ A ⊆ W k, f (flip y A) = f y

private theorem mem_losses {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (y : I → Bool) (W : K → Finset I) (k : K) :
    k ∈ losses f y W ↔ ∀ A ⊆ W k, f (flip y A) = f y := by
  classical
  simp [losses]

set_option maxHeartbeats 800000 in
theorem simultaneous {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (p : I) (neutral : f (flip x {p}) = f x)
    (D : Finset K) (u : ↥D → I) (hu : ∀ d, u d ∈ W d.val)
    (copies : ∀ d, Same f p (u d)) :
    D.card ≤ (losses f (flip x {p}) W).card := by
  classical
  let y := flip x {p}
  let L := losses f y W
  change D.card ≤ L.card
  by_contra! small
  have le : Fintype.card ↥L ≤ Fintype.card ↥D := by simpa using small.le
  let t : ↥L ↪ ↥D := (Fintype.equivFin ↥L).toEmbedding.trans
    ((Fin.castLEEmb le).trans (Fintype.equivFin ↥D).symm.toEmbedding)
  let core (k : K) := if h : k ∈ D then (W k).erase (u ⟨k,h⟩) else W k
  have sub (k : K) : core k ⊆ W k := by
    by_cases h : k ∈ D
    · simpa [core, h] using Finset.erase_subset (u ⟨k,h⟩) (W k)
    · simp [core, h]
  have fresh (k : K) (d : ↥D) : u d ∉ core k := by
    by_cases h : k = d.val
    · subst k; simp [core, d.property]
    · exact fun hz => Finset.disjoint_left.mp (pack.1 h) (sub k hz) (hu d)
  have inj : Function.Injective u := by
    intro d e h
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (pack.1 ne) (hu d) (h.symm ▸ hu e)
  have donor (k : K) (h : k ∈ D) : f (flip y (core k)) ≠ f y := by
    dsimp only [y]
    rw [same_at (copies ⟨k,h⟩), neutral]
    simp only [core, dif_pos h]
    rw [shift_erase x (W k) (hu ⟨k,h⟩)]
    exact pack.2 k
  let V (k : K) := if h : k ∈ L then insert (u (t ⟨k,h⟩)) (core k) else core k
  have incl (k : K) : core k ⊆ V k := by
    by_cases h : k ∈ L
    · simpa [V, h] using Finset.subset_insert (u (t ⟨k,h⟩)) (core k)
    · simp [V, h]
  have parts (k : K) (z : I) (hz : z ∈ V k) :
      z ∈ core k ∨ ∃ h : k ∈ L, z = u (t ⟨k,h⟩) := by
    by_cases h : k ∈ L
    · simp only [V, dif_pos h, Finset.mem_insert] at hz
      exact hz.elim (fun e => Or.inr ⟨h,e⟩) Or.inl
    · exact Or.inl (by simpa [V, h] using hz)
  have sep : Pairwise fun k j => Disjoint (V k) (V j) := by
    intro k j ne
    apply Finset.disjoint_left.mpr
    intro z hk hj
    rcases parts k z hk with a | ⟨h,e⟩ <;> rcases parts j z hj with b | ⟨h',e'⟩
    · exact Finset.disjoint_left.mp (pack.1 ne) (sub k a) (sub j b)
    · exact fresh k _ (e' ▸ a)
    · exact fresh j _ (e ▸ b)
    · exact ne (congrArg Subtype.val (t.injective (inj (e.symm.trans e'))))
  have alive (k : K) : ∃ A ⊆ V k, f (flip y A) ≠ f y := by
    by_cases hd : k ∈ D
    · exact ⟨core k, incl k, donor k hd⟩
    have ck : core k = W k := by simp [core, hd]
    by_cases hl : k ∈ L
    · let d := t ⟨k,hl⟩
      have fr : u d ∉ W k := ck ▸ fresh k d
      refine ⟨V k, Finset.Subset.rfl, ?_⟩
      change f (flip (flip x {p}) (V k)) ≠ f (flip x {p})
      rw [same_at (copies d), neutral]
      simp only [V, dif_pos hl, ck]
      rw [cancel_insert x (W k) fr]
      exact pack.2 k
    · have hnot : ¬ (∀ A ⊆ W k, f (flip y A) = f y) :=
        fun h => hl ((mem_losses f y W k).mpr h)
      push_neg at hnot
      simpa [V, hl, ck] using hnot
  choose Z hZ hit using alive
  have low := floor y Z ⟨fun {a b} h => (sep h).mono (hZ a) (hZ b), hit⟩
  have bound : (∑ k, (Z k).card) ≤ ∑ k, (V k).card :=
    Finset.sum_le_sum fun k _ => Finset.card_le_card (hZ k)
  have trim (k : K) : (core k).card + (if k ∈ D then 1 else 0) = (W k).card := by
    by_cases h : k ∈ D
    · simpa [core, h] using Finset.card_erase_add_one (hu ⟨k,h⟩)
    · simp [core, h]
  have grow (k : K) : (V k).card = (core k).card + (if k ∈ L then 1 else 0) := by
    by_cases h : k ∈ L
    · simp [V, h, fresh]
    · simp [V, h]
  have eq₁ : (∑ k, (core k).card) + D.card = ∑ k, (W k).card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => trim k)
  have eq₂ : (∑ k, (V k).card) = (∑ k, (core k).card) + L.card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => grow k)
  omega

private theorem erase_end {I : Type} [DecidableEq I] (x : I → Bool)
    (B : Finset I) {j : I} (hj : j ∈ B) :
    flip (flip x B) {j} = flip x (B.erase j) := by
  funext k
  by_cases hk : k = j
  · subst k; simp [flip, hj]
  · simp [flip, hk]

noncomputable def row {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (i : I) : Finset K :=
  Finset.univ.filter fun k => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))

set_option maxHeartbeats 800000 in
theorem row_bound {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (p : I) (C : Finset I) (own : ∀ i ∈ C, ∃ k, i ∈ W k)
    (copies : ∀ i ∈ C, Same f p i) :
    (if f (flip x {p}) = f x then 2 * C.card else C.card) ≤ (row f x W p).card := by
  classical
  have tight := squeeze floor x W pack.1 rfl (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)
  have source (i : ↥C) := own i.val i.property
  choose owner mem using source
  have inj : Function.Injective owner := by
    intro j l h
    apply Subtype.ext
    by_contra ne
    let B := W (owner j)
    have hj : j.val ∈ B := mem j
    have hl : l.val ∈ B := by
      change l.val ∈ W (owner j)
      rw [h]
      exact mem l
    have hl' : l.val ∈ B.erase j.val := Finset.mem_erase.mpr ⟨Ne.symm ne, hl⟩
    let z := flip x (B.erase j.val)
    have eq := (copies j.val j.property z).symm.trans (copies l.val l.property z)
    dsimp only [z] at eq
    rw [swap x (B.erase j.val) {j.val}, shift_erase x B hj,
      erase_end x (B.erase j.val) hl'] at eq
    have sub : (B.erase j.val).erase l.val ⊆ B :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hit : f (flip x ((B.erase j.val).erase l.val)) ≠ f x := by
      rw [← eq]
      exact pack.2 (owner j)
    have eqB := (tight (owner j) _ sub).1 hit
    have bad : j.val ∈ (B.erase j.val).erase l.val := eqB.symm ▸ hj
    exact Finset.notMem_erase j.val B (Finset.erase_subset _ _ bad)
  let emb : ↥C ↪ K := ⟨owner, inj⟩
  let D := Finset.univ.map emb
  have size : D.card = C.card := by simp [D]
  have src (d : ↥D) : ∃ j : ↥C, owner j = d.val := by
    obtain ⟨j, _, ej⟩ := Finset.mem_map.mp d.property
    exact ⟨j, ej⟩
  choose pick hs using src
  let u (d : ↥D) := (pick d).val
  have hu (d : ↥D) : u d ∈ W d.val := hs d ▸ mem (pick d)
  have cp (d : ↥D) : Same f p (u d) := copies _ (pick d).property
  have crosses : D ⊆ row f x W p := by
    intro k hk
    let d : ↥D := ⟨k, hk⟩
    have hj : u d ∈ W k := hu d
    have erased : f (flip x ((W k).erase (u d))) = f x := by
      by_contra hit
      have eqB := (tight k _ (Finset.erase_subset _ _)).1 hit
      exact Finset.notMem_erase (u d) (W k) (eqB.symm ▸ hj)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [cp d _, erase_end x (W k) hj, erased]
    exact (pack.2 k).symm
  by_cases hn : f (flip x {p}) = f x
  · let L := losses f (flip x {p}) W
    have low : D.card ≤ L.card := simultaneous f x W pack floor p hn D u hu cp
    have sep : Disjoint D L := by
      apply Finset.disjoint_left.mpr
      intro k hk hl
      let d : ↥D := ⟨k,hk⟩
      have eq := (mem_losses _ _ _ _).1 hl ((W k).erase (u d)) (Finset.erase_subset _ _)
      rw [same_at (cp d), shift_erase x (W k) (hu d), hn] at eq
      exact pack.2 k eq
    have other : L ⊆ row f x W p := by
      intro k hk
      have eq := (mem_losses _ _ _ _).1 hk (W k) Finset.Subset.rfl
      rw [hn, swap x {p} (W k)] at eq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eq]
      exact (pack.2 k).symm
    have both := Finset.card_le_card (Finset.union_subset crosses other)
    rw [Finset.card_union_of_disjoint sep] at both
    rw [if_pos hn]
    omega
  · rw [if_neg hn, ← size]
    exact Finset.card_le_card crosses

private theorem row_capacity {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) (U : Finset I) :
    (∑ i ∈ U, (row f x W i).card) ≤ Fintype.card K * sensitivity f := by
  classical
  let e (i : I) (k : K) := f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))
  calc
    _ = ∑ i ∈ U, ∑ k, (if e i k then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (Finset.univ.filter (e i)).card = _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ k, ∑ i ∈ U, (if e i k then 1 else 0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _k : K, sensitivity f := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = (U.filter fun i => e i k).card := by simp
        _ ≤ sensitivityAt f (flip x (W k)) := by
          apply Finset.card_le_card
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
    _ = _ := by simp

noncomputable def fiber {I J : Type} (U : Finset I) (label : I → J) (t : J) :
    Finset I := U.filter fun i => label i = t

def coeff (b : Bool) : ℕ := if b then 1 else 2

private theorem account (r : ℕ) (b : Bool) :
    2*r + coeff b*r*(r-1) = r*(coeff b*r) + (if b then r else 0) := by
  cases b <;> cases r <;> simp [coeff] <;> ring

private theorem fibers {I J : Type} [Fintype J] (U : Finset I) (label : I → J)
    (g : I → ℕ) : (∑ t, ∑ i ∈ fiber U label t, g i) = ∑ i ∈ U, g i := by
  classical
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem minimal_charge {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (own : ∀ i ∈ U, ∃ k, i ∈ W k)
    (label : I → J) (eqv : ∀ i ∈ U, ∀ j ∈ U, label i = label j → Same f i j)
    (r : J → ℕ) (size : ∀ t, (fiber U label t).card = r t)
    (single : J → Bool) (flag : ∀ i ∈ U, single (label i) = true ↔ f (flip x {i}) ≠ f x) :
    2*U.card + (∑ t, coeff (single t)*r t*(r t-1)) ≤
      Fintype.card K * sensitivity f + ∑ t, (if single t then r t else 0) := by
  classical
  have hrow (i : I) (hi : i ∈ U) :
      coeff (single (label i)) * r (label i) ≤ (row f x W i).card := by
    let C := fiber U label (label i)
    have mem {j : I} (hj : j ∈ C) : j ∈ U ∧ label j = label i := Finset.mem_filter.mp hj
    have h := row_bound f x W pack floor i C
      (fun j hj => own j (mem hj).1)
      (fun j hj => eqv i hi j (mem hj).1 (mem hj).2.symm)
    have csize : C.card = r (label i) := size _
    rw [csize] at h
    cases hb : single (label i) with
    | true =>
      have hn := (flag i hi).1 hb
      simpa [coeff, hn] using h
    | false =>
      have hn : f (flip x {i}) = f x := by
        by_contra ne
        have := (flag i hi).2 ne
        simp_all
      simpa [coeff, hn] using h
  have cap : (∑ t, r t * (coeff (single t) * r t)) ≤ Fintype.card K * sensitivity f := by
    calc
      _ = ∑ t, ∑ _i ∈ fiber U label t, coeff (single t) * r t := by simp [size]
      _ ≤ ∑ t, ∑ i ∈ fiber U label t, (row f x W i).card := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro i hi
        have h : i ∈ U ∧ label i = t := Finset.mem_filter.mp hi
        simpa only [h.2] using hrow i h.1
      _ = ∑ i ∈ U, (row f x W i).card := fibers U label _
      _ ≤ _ := row_capacity f x W U
  have total : (∑ t, r t) = U.card := by
    simpa [size] using fibers U label (fun _ => 1)
  calc
    _ = ∑ t, (2*r t + coeff (single t)*r t*(r t-1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, total]
    _ = ∑ t, (r t*(coeff (single t)*r t) + (if single t then r t else 0)) := by
      exact Finset.sum_congr rfl fun t _ => account (r t) (single t)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_right cap _

private theorem duplicate_price (r : ℕ) (b : Bool) :
    4*(r-1) ≤ coeff b*r*(r-1) + 2*(if b then r/2 else 0) := by
  cases b with
  | false =>
    simp only [coeff, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero]
    by_cases h : 2 ≤ r
    · exact Nat.mul_le_mul_right (r-1) (by omega)
    · have h' : r ≤ 1 := by omega
      interval_cases r <;> decide
  | true =>
    simp only [coeff, if_true, Nat.one_mul]
    by_cases h : 4 ≤ r
    · have := Nat.mul_le_mul_right (r-1) h
      omega
    · have h' : r ≤ 3 := by omega
      interval_cases r <;> decide

theorem four_duplicates {J : Type} [Fintype J] (r : J → ℕ) (single : J → Bool)
    (a : ℕ) (ha : a ≤ 5) (hs : (∑ t, if single t then r t else 0) = a)
    (hcost : (∑ t, coeff (single t)*r t*(r t-1)) ≤ 10+a) :
    (∑ t, (r t-1)) ≤ 4 := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J))
    (fun t _ => duplicate_price (r t) (single t))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have half : 2*(∑ t, if single t then r t/2 else 0) ≤ a := by
    rw [Finset.mul_sum, ← hs]
    apply Finset.sum_le_sum
    intro t _
    cases single t <;> simp <;> omega
  omega

def partitionBounds (a : ℕ) : List (Option ℕ) := do
  let d ← List.range (a/2+1)
  let e ← List.range (a/3+1)
  let h ← List.range (a/4+1)
  let t ← List.range (a/5+1)
  if 2*d+3*e+4*h+5*t ≤ a then
    let c := 2*d+6*e+12*h+20*t
    pure (if c ≤ 10+a then some (d+2*e+3*h+4*t+(10+a-c)/4) else none)
  else
    []

theorem partition_table : (List.range 6).map partitionBounds =
    [[some 2], [some 2], [some 3, some 3], [some 3, some 3, some 3],
     [some 3, some 3, some 4, some 4, some 4],
     [some 3, none, some 3, some 4, some 4, some 4, some 4]] := by decide

theorem cheap_rank {J R : Type} [Fintype J] [Fintype R]
    (r : J → ℕ) (sig : J → Finset R) (sep : Function.Injective sig)
    (nz : ∀ t, (sig t).Nonempty)
    (cheap : ∀ j, (∑ t, if j ∈ sig t then r t else 0) ≤ 5)
    (total : (∑ t, r t) = 60) (dup : (∑ t, (r t - 1)) ≤ 4) :
    20 ≤ Fintype.card R := by
  classical
  let S := Finset.univ.filter fun t => (sig t).card = 1
  have src (t : ↥S) : ∃ j, sig t.val = {j} :=
    Finset.card_eq_one.mp (Finset.mem_filter.mp t.property).2
  choose pos hpos using src
  have inj : Function.Injective pos := by
    intro t u h
    apply Subtype.ext
    apply sep
    rw [hpos t, hpos u, h]
  have small : S.card ≤ Fintype.card R := by
    simpa using Fintype.card_le_of_injective pos inj
  have inc : (∑ t, (sig t).card * r t) ≤ Fintype.card R * 5 := by
    calc
      _ = ∑ t, ∑ j : R, if j ∈ sig t then r t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
      _ = ∑ j : R, ∑ t, if j ∈ sig t then r t else 0 := Finset.sum_comm
      _ ≤ ∑ _j : R, 5 := Finset.sum_le_sum fun j _ => cheap j
      _ = _ := by simp
  have local_bound (t : J) :
      2 * r t ≤ (sig t).card * r t + (if t ∈ S then 1 else 0) + (r t - 1) := by
    by_cases h : t ∈ S
    · have one := (Finset.mem_filter.mp h).2
      rw [one, Nat.one_mul, if_pos h]
      omega
    · have ne : (sig t).card ≠ 1 := fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
      have := Finset.card_pos.mpr (nz t)
      have m := Nat.mul_le_mul_right (r t) (show 2 ≤ (sig t).card by omega)
      omega
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun t _ => local_bound t)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, total] at h
  have count : (∑ t : J, if t ∈ S then 1 else 0 : ℕ) = S.card := by simp
  rw [count] at h
  omega

theorem support_cut {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (own : ∀ i ∈ U, ∃ k, i ∈ W k)
    (label : I → J) (eqv : ∀ i ∈ U, ∀ j ∈ U, label i = label j → Same f i j)
    (hN : U.card = 60) (hb : Fintype.card K = 26) (hs : sensitivity f ≤ 5) :
    (∑ t, ((fiber U label t).card - 1)) ≤ 4 := by
  classical
  let r (t : J) := (fiber U label t).card
  let single (t : J) := decide (∃ i ∈ U, label i = t ∧ f (flip x {i}) ≠ f x)
  have flag (i : I) (hi : i ∈ U) :
      single (label i) = true ↔ f (flip x {i}) ≠ f x := by
    simp only [single, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hji, hit⟩
      rw [← eqv j hj i hi hji x]
      exact hit
    · exact fun h => ⟨i, hi, rfl, h⟩
  let g (i : I) : ℕ := if f (flip x {i}) ≠ f x then 1 else 0
  have val (t : J) : (if single t then r t else 0) = ∑ i ∈ fiber U label t, g i := by
    calc
      _ = ∑ _i ∈ fiber U label t, (if single t then 1 else 0 : ℕ) := by
        cases he : single t <;> simp [r, he]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh : i ∈ U ∧ label i = t := Finset.mem_filter.mp hi
        have e := flag i hh.1
        rw [hh.2] at e
        change (if single t = true then 1 else 0 : ℕ) =
          if f (flip x {i}) ≠ f x then 1 else 0
        rw [e]
  have mass : (∑ t, if single t then r t else 0) ≤ sensitivity f := by
    calc
      _ = ∑ t, ∑ i ∈ fiber U label t, g i := Finset.sum_congr rfl (fun t _ => val t)
      _ = ∑ i ∈ U, g i := fibers U label g
      _ = (U.filter fun i => f (flip x {i}) ≠ f x).card := by
        dsimp only [g]
        rw [← Finset.sum_filter]
        simp
      _ ≤ sensitivityAt f x := by
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  have bound := minimal_charge f x W pack floor U own label eqv r (fun _ => rfl) single flag
  rw [hN, hb] at bound
  apply four_duplicates r single _ (mass.trans hs) rfl
  omega

theorem rank_cutoff {I J K R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (own : ∀ i ∈ U, ∃ k, i ∈ W k)
    (label : I → J) (eqv : ∀ i ∈ U, ∀ j ∈ U, label i = label j → Same f i j)
    (hN : U.card = 60) (hb : Fintype.card K = 26) (hs : sensitivity f ≤ 5)
    (sig : J → Finset R) (sep : Function.Injective sig) (nz : ∀ t, (sig t).Nonempty)
    (cheap : ∀ j, (∑ t, if j ∈ sig t then (fiber U label t).card else 0) ≤ 5) :
    20 ≤ Fintype.card R := by
  have d := support_cut f x W pack floor U own label eqv hN hb hs
  have total : (∑ t, (fiber U label t).card) = U.card := by
    simpa using fibers U label (fun _ => 1)
  exact cheap_rank _ sig sep nz cheap (total.trans hN) d

end PackedClass
```
