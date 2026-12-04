```lean
namespace SingletonChart

abbrev R := Fin 13

def score (n : ℕ) : ℕ := n + min n 3

noncomputable def losses {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (W : R → Finset I) (i : I) : Finset R := by
  classical
  exact Finset.univ.filter fun k =>
    i ∉ W k ∧ f (flip (flip x {i}) (W k)) = f x

private def price (n : ℕ) : ℕ := if n = 1 then 28 else if n = 2 then 11 else 7
private def due (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 28 else if n = 3 then 11 else 7

private theorem underpaid {I : Type} [Fintype I] (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (a : R) (ha : (W a).card = 1) (hr : ∀ j, j ≠ a → 2 ≤ (W j).card)
    (G : I → Finset R)
    (cap : ∀ k, (Finset.univ.filter fun i => k ∈ G i).card + (W k).card ≤ 6) :
    ∃ d i, i ∈ W d ∧ (∑ k ∈ G i, price (W k).card) < due (W d).card := by
  classical
  let E (k : R) := Finset.univ.filter fun i => k ∈ G i
  let paid (i : I) := ∑ k ∈ G i, price (W k).card
  by_contra! h
  have lower : (∑ j, (W j).card * due (W j).card) ≤ ∑ i, paid i := by
    calc
      _ = ∑ j, ∑ _i ∈ W j, due (W j).card := by simp
      _ ≤ ∑ j, ∑ i ∈ W j, paid i :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi => h j i hi
      _ = ∑ i ∈ Finset.univ.biUnion W, paid i :=
        (Finset.sum_biUnion (fun j _ k _ hjk => sep hjk)).symm
      _ ≤ ∑ i, paid i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have column : (∑ i, paid i) = ∑ k, (E k).card * price (W k).card := by
    have row (i : I) : paid i = ∑ k : R, if k ∈ G i then price (W k).card else 0 := by
      rw [← Finset.sum_filter]
      simp [paid]
    simp_rw [row]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
    simp [E]
  have account (j : R) :
      (E j).card * price (W j).card + 12 ≤
        (W j).card * due (W j).card + (if j = a then 152 else 0) := by
    have c : (E j).card + (W j).card ≤ 6 := cap j
    by_cases e : j = a
    · subst j
      rw [ha] at c
      simp [price, due, ha]
      omega
    · have r := hr j e
      have n1 : (W j).card ≠ 1 := by omega
      by_cases n2 : (W j).card = 2
      · rw [n2] at c
        simp [price, due, e, n2]
        omega
      by_cases n3 : (W j).card = 3
      · rw [n3] at c
        simp [price, due, e, n3]
        omega
      simp [price, due, e, n1, n2, n3]
      omega
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun j _ => account j
  have bad : (∑ k, (E k).card * price (W k).card) + 156 ≤
      (∑ k, (W k).card * due (W k).card) + 152 := by
    simpa [Finset.sum_add_distrib, R] using total
  omega

private theorem descent {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (opt : ∀ y (V : R → Finset I), f y = f x →
      (Pairwise fun j k => Disjoint (V j) (V k)) →
      (∀ k, f (flip y (V k)) ≠ f x) →
      (∑ k, score (W k).card) ≤ ∑ k, score (V k).card)
    (d : R) (i : I) (hi : i ∈ W d) (neutral : f (flip x {i}) = f x)
    (thin : (losses f x W i).card ≤ 1)
    (wide : ∀ k ∈ losses f x W i, 3 ≤ (W k).card) :
    (if (W d).card = 3 then 2 else 1) ≤ (losses f x W i).card := by
  classical
  let G := losses f x W i
  let V (k : R) := if k = d then (W d).erase i
    else if k ∈ G then insert i (W k) else W k
  have dn : d ∉ G := by simp [G, losses, hi]
  have out {k : R} (hk : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (sep hk) h hi
  have back (k : R) {z : I} (hz : z ∈ V k) (e : z ≠ i) : z ∈ W k := by
    by_cases h : k = d
    · subst k
      exact Finset.mem_of_mem_erase (by simpa [V] using hz : z ∈ (W d).erase i)
    by_cases g : k ∈ G <;> simpa [V, h, g, e] using hz
  have tagged (k : R) (hk : i ∈ V k) : k ∈ G := by
    by_cases h : k = d
    · subst k; simp [V] at hk
    by_contra ng
    exact out h (by simpa [V, h, ng] using hk)
  have splitV : Pairwise fun k l => Disjoint (V k) (V l) := by
    intro k l ne
    apply Finset.disjoint_left.mpr
    intro z hk hl
    by_cases e : z = i
    · subst z
      have sub : ({k,l} : Finset R) ⊆ G := by
        intro j hj
        rcases Finset.mem_insert.mp hj with ej | hj
        · rw [ej]
          exact tagged k hk
        · rw [Finset.mem_singleton.mp hj]
          exact tagged l hl
      have two := Finset.card_le_card sub
      have one : G.card ≤ 1 := thin
      simp [ne] at two
      omega
    · exact Finset.disjoint_left.mp (sep ne) (back k hk e) (back l hl e)
  have hits (k : R) : f (flip (flip x {i}) (V k)) ≠ f x := by
    by_cases h : k = d
    · subst k
      have eq : flip (flip x {i}) ((W d).erase i) = flip x (W d) := by
        funext z
        by_cases e : z = i
        · subst z; simp [flip, hi]
        · simp [flip, e]
      simpa [V, eq] using hit d
    by_cases g : k ∈ G
    · have eq : flip (flip x {i}) (insert i (W k)) = flip x (W k) := by
        funext z
        by_cases e : z = i
        · subst z; simp [flip, out h]
        · simp [flip, e]
      simpa [V, h, g, eq] using hit k
    · intro same
      apply g
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, out h, by simpa [V, h, g] using same⟩
  have per (k : R) :
      score (V k).card + (if k = d then (if (W d).card = 3 then 2 else 1) else 0) ≤
        score (W k).card + (if k ∈ G then 1 else 0) := by
    by_cases h : k = d
    · subst k
      have er := Finset.card_erase_add_one hi
      simp only [V, if_pos rfl, if_neg dn, Nat.add_zero, score, min_def]
      split_ifs <;> omega
    by_cases g : k ∈ G
    · have w := wide k g
      simp [V, h, g, out h, score, min_def] <;> split_ifs <;> omega
    · simp [V, h, g]
  have ones : (∑ k : R, if k ∈ G then 1 else 0 : ℕ) = G.card := by
    rw [← Finset.sum_filter]
    simp
  have tot := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun k _ => per k
  have b : (∑ k, score (V k).card) + (if (W d).card = 3 then 2 else 1) ≤
      (∑ k, score (W k).card) + G.card := by
    simpa [Finset.sum_add_distrib, ones] using tot
  have o := opt _ V neutral splitV hits
  change _ ≤ G.card
  omega

theorem cheap_pair_shift {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (tight : ∀ k B, B ⊆ W k → B ≠ W k → f (flip x B) = f x)
    (cap : ∀ k, sensitivityAt f (flip x (W k)) ≤ 6)
    (opt : ∀ y (V : R → Finset I), f y = f x →
      (Pairwise fun j k => Disjoint (V j) (V k)) →
      (∀ k, f (flip y (V k)) ≠ f x) →
      (∑ k, score (W k).card) ≤ ∑ k, score (V k).card)
    (a : R) (ha : (W a).card = 1) (hr : ∀ j, j ≠ a → 2 ≤ (W j).card) :
    ∃ d i, (W d).card = 2 ∧ i ∈ W d ∧ f (flip x {i}) = f x ∧
      a ∉ losses f x W i ∧ (losses f x W i).card ≤ 3 := by
  classical
  let G := losses f x W
  have caps (k : R) :
      (Finset.univ.filter fun i => k ∈ G i).card + (W k).card ≤ 6 := by
    let E := Finset.univ.filter fun i => k ∈ G i
    have ext {i : I} (he : i ∈ E) :
        i ∉ W k ∧ f (flip (flip x {i}) (W k)) = f x :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
    have dis : Disjoint E (W k) :=
      Finset.disjoint_left.mpr fun _ he hw => (ext he).1 hw
    have sub : E ∪ W k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with he | hw
      · have eq : flip (flip x (W k)) {i} = flip (flip x {i}) (W k) := by
          funext z
          by_cases h : z ∈ W k <;> by_cases e : z = i <;> simp [flip, *]
        rw [eq, (ext he).2]
        exact (hit k).symm
      · have eq : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext z
          by_cases e : z = i
          · subst z; simp [flip, hw]
          · simp [flip, e]
        have ne : (W k).erase i ≠ W k := fun e => Finset.notMem_erase i _ (e.symm ▸ hw)
        rw [eq, tight k _ (Finset.erase_subset _ _) ne]
        exact (hit k).symm
    calc
      _ = (E ∪ W k).card := (Finset.card_union_of_disjoint dis).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ 6 := cap k
  obtain ⟨d,i,hi,low⟩ := underpaid W sep a ha hr G caps
  have nd : d ≠ a := by
    rintro rfl
    simp [due, ha] at low
  have sz := hr d nd
  have n1 : (W d).card ≠ 1 := by omega
  have neutral : f (flip x {i}) = f x := by
    apply tight d _ (Finset.singleton_subset_iff.mpr hi)
    intro eq
    exact n1 (by rw [← eq]; simp)
  have count : (G i).card * 7 ≤ ∑ k ∈ G i, price (W k).card := by
    calc
      _ = ∑ _k ∈ G i, 7 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by unfold price; split_ifs <;> decide
  have single (k : R) (hk : k ∈ G i) : price (W k).card ≤ ∑ l ∈ G i, price (W l).card :=
    Finset.single_le_sum (fun l _ => Nat.zero_le (price (W l).card)) hk
  by_cases n2 : (W d).card = 2
  · simp [due, n2] at low
    refine ⟨d,i,n2,hi,neutral,?_,?_⟩
    · intro h
      have s := single a h
      rw [show price (W a).card = 28 by simp [price, ha]] at s
      omega
    · change (G i).card ≤ 3
      omega
  · have small : (∑ k ∈ G i, price (W k).card) < 11 := by
      by_cases n3 : (W d).card = 3 <;> simp [due, n1, n2, n3] at low <;> omega
    have wide (k : R) (hk : k ∈ G i) : 3 ≤ (W k).card := by
      have s := single k hk
      by_cases e : k = a
      · subst k
        rw [show price (W a).card = 28 by simp [price, ha]] at s
        omega
      have r := hr k e
      by_contra! bad
      have eq : (W k).card = 2 := by omega
      rw [show price (W k).card = 11 by simp [price, eq]] at s
      omega
    have thin : (G i).card ≤ 1 := by omega
    have b := descent f x W sep hit opt d i hi neutral thin wide
    change (if (W d).card = 3 then 2 else 1) ≤ (G i).card at b
    by_cases n3 : (W d).card = 3
    · rw [if_pos n3] at b
      omega
    · rw [if_neg n3] at b
      rw [show due (W d).card = 7 by simp [due, n1, n2, n3]] at low
      omega

theorem one_singleton_large_corner {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (tight : ∀ k B, B ⊆ W k → B ≠ W k → f (flip x B) = f x)
    (cap : ∀ k, sensitivityAt f (flip x (W k)) ≤ 6)
    (opt : ∀ y (V : R → Finset I), f y = f x →
      (Pairwise fun j k => Disjoint (V j) (V k)) →
      (∀ k, f (flip y (V k)) ≠ f x) →
      (∑ k, score (W k).card) ≤ ∑ k, score (V k).card)
    (a : R) (ha : (W a).card = 1) (hr : ∀ j, j ≠ a → 2 ≤ (W j).card) :
    ∃ i : I, f (flip x {i}) = f x ∧ 2 ≤ sensitivityAt f (flip x {i}) ∧
      11 ≤ blockSensitivityAt f (flip x {i}) := by
  classical
  obtain ⟨d,i,hd,hi,neutral,keep,thin⟩ :=
    cheap_pair_shift f x W sep hit tight cap opt a ha hr
  let y := flip x {i}
  let G := losses f x W i
  have fy : f y = f x := neutral
  have da : d ≠ a := by rintro rfl; omega
  have out {k : R} (hk : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (sep hk) h hi
  have cut : flip y ((W d).erase i) = flip x (W d) :=
    _root_.Problem.Problem.N60Repair.shift_erase x (W d) hi
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp ha
  have ec : ((W d).erase i).card = 1 := by
    have e := Finset.card_erase_add_one hi
    omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ec
  have uv : u ≠ v := by
    intro e
    have ua : u ∈ W a := by simp [hu]
    have ve : v ∈ (W d).erase i := by simp [hv]
    exact Finset.disjoint_left.mp (sep da.symm) ua (e ▸ Finset.mem_of_mem_erase ve)
  have atU : f (flip y {u}) ≠ f y := by
    rw [← hu, fy]
    intro same
    exact keep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, out da.symm, same⟩)
  have atV : f (flip y {v}) ≠ f y := by
    rw [← hv, cut, fy]
    exact hit d
  refine ⟨i,neutral,?_,?_⟩
  · change 2 ≤ sensitivityAt f y
    have sub : ({u,v} : Finset I) ⊆
        Finset.univ.filter (fun j => f (flip y {j}) ≠ f y) := by
      intro j hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact atU
      · obtain rfl := Finset.mem_singleton.mp hj
        exact atV
    simpa [uv, sensitivityAt] using Finset.card_le_card sub
  · change 11 ≤ blockSensitivityAt f y
    obtain ⟨t,ht⟩ : ∃ t : R, (G.erase t).card ≤ 2 := by
      by_cases emp : G = ∅
      · exact ⟨0, by simp [emp]⟩
      · obtain ⟨t,mem⟩ := Finset.nonempty_iff_ne_empty.mpr emp
        have er := Finset.card_erase_add_one mem
        have gc : G.card ≤ 3 := thin
        exact ⟨t, by omega⟩
    let H : Finset R := Finset.univ \ G.erase t
    have size : 11 ≤ H.card := by
      have eq : H.card = 13 - (G.erase t).card := by
        dsimp only [H]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp [R]
      omega
    let V (k : R) := if k = d then (W d).erase i
      else if k = t then insert i (W k) else W k
    have back {k : R} {z : I} (hz : z ∈ V k) (e : z ≠ i) : z ∈ W k := by
      by_cases h : k = d
      · subst k
        exact Finset.mem_of_mem_erase (by simpa [V] using hz : z ∈ (W d).erase i)
      by_cases g : k = t
      · have mem : z ∈ insert i (W k) := by
          simpa only [V, if_neg h, if_pos g] using hz
        exact (Finset.mem_insert.mp mem).resolve_left e
      · simpa only [V, if_neg h, if_neg g] using hz
    have tagged {k : R} (hk : i ∈ V k) : k = t := by
      by_cases h : k = d
      · subst k; simp [V] at hk
      by_contra ng
      exact out h (by simpa [V, h, ng] using hk)
    have dis : Pairwise fun k l => Disjoint (V k) (V l) := by
      intro k l ne
      apply Finset.disjoint_left.mpr
      intro z hk hl
      by_cases e : z = i
      · subst z
        exact ne ((tagged hk).trans (tagged hl).symm)
      · exact Finset.disjoint_left.mp (sep ne) (back hk e) (back hl e)
    have alive (k : R) (hk : k ∈ H) : f (flip y (V k)) ≠ f y := by
      rw [fy]
      by_cases h : k = d
      · subst k; simpa [V, cut] using hit d
      by_cases g : k = t
      · have ins : flip y (insert i (W k)) = flip x (W k) := by
          funext z
          by_cases e : z = i
          · subst z; simp [y, flip, out h]
          · simp [y, flip, e]
        simpa only [V, if_neg h, if_pos g, ins] using hit k
      · intro same
        have mem : k ∈ G := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, out h, by simpa [V, h, g] using same⟩
        exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨g, mem⟩)
    have nonempty (k : R) (hk : k ∈ H) : (V k).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro emp
      apply alive k hk
      have iden : flip y (∅ : Finset I) = y := by funext z; simp [flip]
      rw [emp, iden]
    have inj : Set.InjOn V (↑H : Set R) := by
      intro k hk l hl eq
      by_contra ne
      obtain ⟨z,hz⟩ := nonempty k hk
      exact Finset.disjoint_left.mp (dis ne) hz (eq ▸ hz)
    let blocks := H.image V
    have good : (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip y B) ≠ f y) := by
      constructor
      · intro A hA B hB ne
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hB
        exact dis (fun eq => ne (congrArg V eq))
      · intro B hB
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hB
        exact ⟨nonempty k hk, alive k hk⟩
    calc
      11 ≤ H.card := size
      _ = blocks.card := (Finset.card_image_of_injOn inj).symm
      _ ≤ blockSensitivityAt f y := by
        unfold blockSensitivityAt
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ blocks))
        simp only [if_pos good, le_refl]

end SingletonChart
```
