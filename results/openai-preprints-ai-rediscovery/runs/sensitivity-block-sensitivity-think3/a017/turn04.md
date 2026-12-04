```lean
namespace TripleReturn

open scoped Classical

noncomputable def guards {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) (i : I) : Finset K := by
  classical
  exact Finset.univ.filter fun k =>
    i ∉ W k ∧ f (flip (flip x (W k)) {i}) = f x

private theorem guard_iff {I K : Type} [Fintype K]
    {f : (I → Bool) → Bool} {x : I → Bool} {W : K → Finset I} {i : I} {k : K} :
    k ∈ guards f x W i ↔ i ∉ W k ∧ f (flip (flip x (W k)) {i}) = f x := by
  classical
  simp [guards]

noncomputable def slide {I K : Type} (W : K → Finset I) (d b : K) (i : I) :
    K → Finset I := by
  classical
  exact fun k => if k = d then (W d).erase i else if k = b then insert i (W b) else W k

def Degrees {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) : Prop :=
  ∀ k i, i ∈ W k →
    ((W k).card = 2 → 2 ≤ (guards f x W i).card) ∧
    ((W k).card = 3 → (guards f x W i).card ≤ 1)

def Regular {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) : Prop :=
  ∀ y (V : K → Finset I), f y = f x →
    (Pairwise fun k l => Disjoint (V k) (V l)) →
    (∀ k, f (flip y (V k)) ≠ f x) →
    (∃ π : Equiv.Perm K, ∀ k, (V k).card = (W (π k)).card) →
    Degrees f y V

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases a : k ∈ A <;> by_cases b : k ∈ B <;> simp [flip, a, b]

private theorem unique_of_one {K : Type} {S : Finset K} {a b : K}
    (c : S.card ≤ 1) (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  classical
  by_contra ne
  have sub : ({a,b} : Finset K) ⊆ S := by
    intro k hk
    rcases Finset.mem_insert.mp hk with e | e
    · exact e ▸ ha
    · simpa only [Finset.mem_singleton.mp e] using hb
  have two := Finset.card_le_card sub
  simp [ne] at two
  omega

private theorem slide_degrees {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (sep : Pairwise fun k l => Disjoint (W k) (W l))
    (hit : ∀ k, f (flip x (W k)) ≠ f x) (reg : Regular f x W)
    (d b : K) (hd : (W d).card = 3) (hb : (W b).card = 2)
    (i : I) (hi : i ∈ W d) (neutral : f (flip x {i}) = f x)
    (guard : b ∈ guards f x W i) :
    Degrees f (flip x {i}) (slide W d b i) := by
  classical
  let V := slide W d b i
  have db : d ≠ b := by rintro rfl; omega
  have out {k : K} (h : k ≠ d) : i ∉ W k :=
    fun mem => Finset.disjoint_left.mp (sep h) mem hi
  have vd : V d = (W d).erase i := by simp [V, slide]
  have vb : V b = insert i (W b) := by simp [V, slide, db.symm]
  have vr (k : K) (h : k ≠ d) (g : k ≠ b) : V k = W k := by simp [V, slide, h, g]
  have sub {k : K} (h : k ≠ b) : V k ⊆ W k := by
    by_cases g : k = d
    · subst k; rw [vd]; exact Finset.erase_subset _ _
    · rw [vr k g h]
  have absent {k : K} (h : k ≠ b) : i ∉ V k := by
    by_cases g : k = d
    · subst k; simp [vd]
    · rw [vr k g h]; exact out g
  have apart {k l : K} (ne : k ≠ l) (hl : l ≠ b) : Disjoint (V k) (V l) := by
    by_cases hk : k = b
    · subst k
      rw [vb]
      apply Finset.disjoint_left.mpr
      intro z hz mem
      rcases Finset.mem_insert.mp hz with e | old
      · exact absent hl (e ▸ mem)
      · exact Finset.disjoint_left.mp (sep ne) old (sub hl mem)
    · exact (sep ne).mono (sub hk) (sub hl)
  have dis : Pairwise fun k l => Disjoint (V k) (V l) := by
    intro k l ne
    by_cases h : l = b
    · subst l; exact (apart ne.symm ne).symm
    · exact apart ne h
  have old := reg x W rfl sep hit ⟨Equiv.refl _, fun _ => rfl⟩
  have one := (old d i hi).2 hd
  have alive (k : K) : f (flip (flip x {i}) (V k)) ≠ f x := by
    by_cases kd : k = d
    · subst k
      rw [vd, _root_.Problem.Problem.N60Repair.shift_erase x (W d) hi]
      exact hit d
    by_cases kb : k = b
    · subst k
      have e : flip (flip x {i}) (insert i (W b)) = flip x (W b) := by
        funext z
        by_cases zi : z = i
        · subst z; simp [flip, out db.symm]
        · simp [flip, zi]
      rw [vb, e]
      exact hit b
    · rw [vr k kd kb, commute x {i} (W k)]
      intro same
      exact kb (unique_of_one one (guard_iff.mpr ⟨out kd, same⟩) guard)
  apply reg _ V neutral dis alive
  refine ⟨Equiv.swap d b, fun k => ?_⟩
  by_cases kd : k = d
  · subst k
    have e := Finset.card_erase_add_one hi
    rw [Equiv.swap_apply_left, vd]
    omega
  by_cases kb : k = b
  · subst k
    simp [vb, out db.symm, hd, hb]
  · rw [Equiv.swap_apply_of_ne_of_ne kd kb, vr k kd kb]

/-- If all three coordinates of a triple are guarded by the same pair, no
coordinate of the pair is guarded by the triple. After any of the three
transfers, the reverse pair guards exactly one coordinate of the new triple. -/
theorem full_triple_reverses_alone {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (sep : Pairwise fun k l => Disjoint (W k) (W l))
    (hit : ∀ k, f (flip x (W k)) ≠ f x) (reg : Regular f x W)
    (cap : ∀ y, f y = f x → sensitivityAt f y ≤ 2)
    (d b : K) (hd : (W d).card = 3) (hb : (W b).card = 2)
    (neutral : ∀ i ∈ W d, f (flip x {i}) = f x)
    (minimal : ∀ i ∈ W d, f (flip x ((W d).erase i)) = f x)
    (full : ∀ i ∈ W d, b ∈ guards f x W i) :
    (∀ j ∈ W b, d ∉ guards f x W j) ∧
    ∀ i ∈ W d, ((slide W d b i b).filter fun j =>
      d ∈ guards f (flip x {i}) (slide W d b i) j) = {i} := by
  classical
  have db : d ≠ b := by rintro rfl; omega
  have vd (i : I) : slide W d b i d = (W d).erase i := by simp [slide]
  have vb (i : I) : slide W d b i b = insert i (W b) := by simp [slide, db.symm]
  have endpoint (i : I) (hi : i ∈ W d) :
      flip (flip x {i}) (slide W d b i d) = flip x (W d) := by
    rw [vd, _root_.Problem.Problem.N60Repair.shift_erase x (W d) hi]
  have persists (i : I) (hi : i ∈ W d) (j : I) (hj : j ∈ W b) :
      d ∈ guards f (flip x {i}) (slide W d b i) j ↔ d ∈ guards f x W j := by
    have off : j ∉ W d := fun mem => Finset.disjoint_left.mp (sep db.symm) hj mem
    have off' : j ∉ slide W d b i d := by
      rw [vd]
      exact fun mem => off (Finset.mem_of_mem_erase mem)
    simp only [guard_iff, endpoint i hi, neutral i hi, off, off', true_and]
  have noReturn (j : I) (hj : j ∈ W b) : d ∉ guards f x W j := by
    intro returnEdge
    let G := guards f x W j
    have old := reg x W rfl sep hit ⟨Equiv.refl _, fun _ => rfl⟩
    have two : 2 ≤ G.card := (old b j hj).1 hb
    obtain ⟨l,hl,ld⟩ : ∃ l ∈ G, l ≠ d := by
      by_contra! h
      have sub : G ⊆ {d} := fun k hk => Finset.mem_singleton.mpr (h k hk)
      have small := Finset.card_le_card sub
      simp only [Finset.card_singleton] at small
      omega
    have lost := guard_iff.mp (show l ∈ guards f x W j from hl)
    have lb : l ≠ b := by rintro rfl; exact lost.1 hj
    let z := flip (flip x (W l)) {j}
    have hz : f z = f x := lost.2
    have sub : W d ⊆ Finset.univ.filter (fun i => f (flip z {i}) ≠ f z) := by
      intro i hi
      have next := slide_degrees f x W sep hit reg d b hd hb i hi (neutral i hi) (full i hi)
      have off := (guard_iff.mp (full i hi)).1
      have three : (slide W d b i b).card = 3 := by simp [vb, off, hb]
      have mem : j ∈ slide W d b i b := by rw [vb]; exact Finset.mem_insert_of_mem hj
      have only := (next b j mem).2 three
      have survives : l ∉ guards f (flip x {i}) (slide W d b i) j :=
        fun g => ld (unique_of_one only g ((persists i hi j hj).2 returnEdge))
      have vr : slide W d b i l = W l := by simp [slide, ld, lb]
      have square : flip z {i} = flip (flip (flip x {i}) (W l)) {j} := by
        dsimp only [z]
        rw [commute (flip x (W l)) {j} {i}, commute x (W l) {i}]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro same
      apply survives
      apply guard_iff.mpr
      rw [vr, ← square, neutral i hi]
      exact ⟨lost.1, same.trans hz⟩
    have bound : (W d).card ≤ sensitivityAt f z := Finset.card_le_card sub
    have small := cap z hz
    omega
  refine ⟨noReturn, ?_⟩
  intro i hi
  ext j
  rw [Finset.mem_filter, Finset.mem_singleton, vb]
  constructor
  · rintro ⟨mem, g⟩
    rcases Finset.mem_insert.mp mem with e | old
    · exact e
    · exact (noReturn j old ((persists i hi j old).1 g)).elim
  · rintro rfl
    refine ⟨Finset.mem_insert_self _ _, guard_iff.mpr ?_⟩
    have erase : flip (flip x (W d)) {i} = flip x ((W d).erase i) := by
      funext k
      by_cases e : k = i
      · subst k; simp [flip, hi]
      · simp [flip, e]
    constructor
    · rw [vd]; exact Finset.notMem_erase _ _
    · rw [endpoint i hi, erase, minimal i hi, neutral i hi]

/-- Count the reversible moves across a finite ensemble. The three triple
types have guard multiplicities `3`, `2+1`, and `1+1+1`. The histogram
hypotheses count moves, not triples: a full triple gives three forward
moves, whereas a `2+1` triple gives only one multiplicity-one move. -/
theorem nine_pairs_of_reversal {X E : Type} [Fintype X] [Nonempty X] [Fintype E]
    (src : E → X) (mult : E → ℕ) (rev : E ≃ E)
    (reverses : ∀ e, mult e = 3 → mult (rev e) = 1)
    (a b c pairs : X → ℕ)
    (rows : ∀ z, a z + b z + c z + pairs z = 13)
    (distinctGuards : ∀ z, a z + 2 * b z + 3 * c z ≤ pairs z)
    (full : ∀ z, (Finset.univ.filter (fun e => src e = z ∧ mult e = 3)).card = 3 * a z)
    (single : ∀ z, (Finset.univ.filter (fun e => src e = z ∧ mult e = 1)).card =
      b z + 3 * c z) :
    ∃ z, 9 ≤ pairs z := by
  classical
  let S (n : ℕ) := Finset.univ.filter fun e => mult e = n
  let F (z : X) (n : ℕ) := Finset.univ.filter fun e => src e = z ∧ mult e = n
  have census (n : ℕ) : (∑ z, (F z n).card) = (S n).card := by
    have row (z : X) : (F z n).card =
        ∑ e : E, if src e = z then (if mult e = n then 1 else 0 : ℕ) else 0 := by
      calc
        _ = ∑ e : E, if src e = z ∧ mult e = n then 1 else 0 := by
          rw [← Finset.sum_filter]
          simp [F]
        _ = _ := Finset.sum_congr rfl (fun e _ => by by_cases h : src e = z <;> simp [h])
    simp_rw [row]
    rw [Finset.sum_comm]
    calc
      _ = ∑ e : E, if mult e = n then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        simp
      _ = _ := by rw [← Finset.sum_filter]; simp [S]
  have sub : (S 3).image rev ⊆ S 1 := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reverses e (Finset.mem_filter.mp he).2⟩
  have count : (S 3).card ≤ (S 1).card := by
    calc
      _ = ((S 3).image rev).card := (Finset.card_image_of_injOn rev.injective.injOn).symm
      _ ≤ _ := Finset.card_le_card sub
  by_contra! small
  have lt (z : X) : (F z 1).card < (F z 3).card := by
    change (Finset.univ.filter (fun e => src e = z ∧ mult e = 1)).card <
      (Finset.univ.filter (fun e => src e = z ∧ mult e = 3)).card
    rw [single, full]
    have := rows z
    have := distinctGuards z
    have := small z
    omega
  obtain ⟨z⟩ := ‹Nonempty X›
  have bad : (∑ u, (F u 1).card) < ∑ u, (F u 3).card :=
    Finset.sum_lt_sum (fun u _ => (lt u).le) ⟨z, Finset.mem_univ _, lt z⟩
  rw [census, census] at bad
  omega

end TripleReturn
```
