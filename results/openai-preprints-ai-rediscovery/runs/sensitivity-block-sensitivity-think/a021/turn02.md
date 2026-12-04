```lean
namespace SingletonEscape

abbrev R := Fin 13

def moveCost (d : ℕ) : ℕ := 14 * d + if 3 ≤ d then 1 else 0

private def price (d : ℕ) : ℕ :=
  if d = 1 then 28 else if d = 2 then 11 else 7

private def demand (d : ℕ) : ℕ :=
  if d = 1 then 0 else if d = 2 then 28 else if d = 3 then 11 else 7

private noncomputable def receivers {I : Type} (G : R → Finset I) (i : I) : Finset R := by
  classical
  exact Finset.univ.filter fun k => i ∈ G k

private noncomputable def load {I : Type} (W G : R → Finset I) (i : I) : ℕ :=
  ∑ k ∈ receivers G i, price (W k).card

private theorem underpaid {I : Type} [Fintype I] (W G : R → Finset I)
    (disj : Pairwise fun a b => Disjoint (W a) (W b))
    (pos : ∀ k, 0 < (W k).card)
    (cap : ∀ k, (W k).card + (G k).card ≤ 6)
    (z : R) (hz : (W z).card = 1) (onlyOne : ∀ k, (W k).card = 1 → k = z) :
    ∃ d i, i ∈ W d ∧ load W G i < demand (W d).card := by
  classical
  by_contra! paid
  have upper :
      (∑ j, ∑ i ∈ W j, load W G i) ≤ ∑ k, (G k).card * price (W k).card := by
    calc
      (∑ j, ∑ i ∈ W j, load W G i) =
          ∑ i ∈ Finset.univ.biUnion W, load W G i :=
        (Finset.sum_biUnion (by intro a ha b hb hab; exact disj hab)).symm
      _ ≤ ∑ i, load W G i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ = ∑ k, (G k).card * price (W k).card := by
        simp only [load, receivers, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        have e : Finset.univ.filter (fun i => i ∈ G k) = G k := by ext; simp
        rw [← Finset.sum_filter, e] <;> simp [nsmul_eq_mul]
  have lower :
      (∑ j, (W j).card * demand (W j).card) ≤ ∑ j, ∑ i ∈ W j, load W G i := by
    apply Finset.sum_le_sum
    intro j _
    calc
      (W j).card * demand (W j).card = ∑ _i ∈ W j, demand (W j).card := by
        simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => paid j i hi
  have deficit (k : R) :
      (G k).card * price (W k).card + 12 ≤
        (W k).card * demand (W k).card + (if k = z then 152 else 0) := by
    have hc := cap k
    have hp := pos k
    by_cases e : k = z
    · subst k
      simp only [hz] at hc ⊢
      norm_num [price, demand] <;> omega
    · have h1 : (W k).card ≠ 1 := fun h => e (onlyOne k h)
      simp only [if_neg e, Nat.add_zero]
      unfold price demand
      split_ifs <;> omega
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun k _ => deficit k
  norm_num [Finset.sum_add_distrib, nsmul_eq_mul, R] at total
  omega

private theorem rows_lower {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (y : I → Bool) (V : R → Finset I) (S : Finset R)
    (sep : Pairwise fun a b => Disjoint (V a) (V b))
    (hit : ∀ k ∈ S, f (flip y (V k)) ≠ f y) :
    S.card ≤ blockSensitivityAt f y := by
  classical
  have nonempty (k) (hk : k ∈ S) : (V k).Nonempty := by
    by_contra hn
    have e := Finset.not_nonempty_iff_eq_empty.mp hn
    have fl : flip y (V k) = y := by funext j; simp [e, flip]
    exact hit k hk (congrArg f fl)
  have inj : Set.InjOn V (↑S : Set R) := by
    intro a ha b hb e
    by_contra ne
    obtain ⟨j, hj⟩ := nonempty a ha
    exact Finset.disjoint_left.mp (sep ne) hj (e ▸ hj)
  have valid :
      (∀ A ∈ S.image V, ∀ B ∈ S.image V, A ≠ B → Disjoint A B) ∧
        ∀ B ∈ S.image V, B.Nonempty ∧ f (flip y B) ≠ f y := by
    constructor
    · intro A hA B hB ne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      exact sep (fun e => ne (congrArg V e))
    · intro B hB
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨nonempty k hk, hit k hk⟩
  unfold blockSensitivityAt
  apply Finset.le_sup_of_le (Finset.mem_univ (S.image V))
  rw [if_pos valid, Finset.card_image_of_injOn inj]

theorem one_singleton_forces_eleven {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : R → Finset I)
    (hx : f x = false)
    (disj : Pairwise fun a b => Disjoint (W a) (W b))
    (hit : ∀ k, f (flip x (W k)) = true)
    (minimal : ∀ k A, A ⊆ W k → A.card < (W k).card → f (flip x A) = false)
    (z : R) (hz : (W z).card = 1) (onlyOne : ∀ k, (W k).card = 1 → k = z)
    (cap : ∀ v, f v = true → sensitivityAt f v ≤ 6)
    (opt : ∀ (y : I → Bool) (V : R → Finset I), f y = false →
      (Pairwise fun a b => Disjoint (V a) (V b)) →
      (∀ k, f (flip y (V k)) = true) →
      (∑ k, moveCost (W k).card) ≤ ∑ k, moveCost (V k).card) :
    ∃ i : I, f (flip x {i}) = false ∧ 2 ≤ sensitivityAt f (flip x {i}) ∧
      11 ≤ blockSensitivityAt f (flip x {i}) := by
  classical
  let G (k : R) := Finset.univ.filter fun i : I =>
    i ∉ W k ∧ f (flip (flip x {i}) (W k)) = false
  have pos (k : R) : 0 < (W k).card := by
    by_contra! hn
    have e : W k = ∅ := Finset.card_eq_zero.mp (by omega)
    have fl : flip x (W k) = x := by funext a; simp [flip, e]
    simpa [fl, hx] using hit k
  have budget (k : R) : (W k).card + (G k).card ≤ 6 := by
    have dg : Disjoint (W k) (G k) := Finset.disjoint_left.mpr
      fun _ h h' => (Finset.mem_filter.mp h').2.1 h
    have sub : W k ∪ G k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with h | h
      · have fl : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext a
          by_cases e : a = i
          · subst a; simp [flip, h]
          · simp [flip, e]
        have c := Finset.card_erase_add_one h
        rw [fl, minimal k _ (Finset.erase_subset _ _) (by omega), hit k]
        decide
      · have fl : flip (flip x (W k)) {i} = flip (flip x {i}) (W k) := by
          funext a
          by_cases e : a = i
          · subst a
            by_cases b : i ∈ W k <;> simp [flip, b]
          · simp [flip, e]
        rw [fl, (Finset.mem_filter.mp h).2.2, hit k]
        decide
    calc
      _ = (W k ∪ G k).card := (Finset.card_union_of_disjoint dg).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ 6 := cap _ (hit k)
  obtain ⟨d, i, hi, cheap⟩ := underpaid W G disj pos budget z hz onlyOne
  let y := flip x {i}
  let L := receivers G i
  have memL (k : R) : k ∈ L ↔ i ∉ W k ∧ f (flip y (W k)) = false := by
    simp [L, receivers, G, y]
  have dw : 2 ≤ (W d).card := by
    have p := pos d
    by_contra! h
    have h1 : (W d).card = 1 := by omega
    simp [h1, demand] at cheap
  have y0 : f y = false := minimal d {i} (Finset.singleton_subset_iff.mpr hi) (by simpa)
  have outside {k : R} (ne : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (disj ne) h hi
  have safe (k : R) (ne : k ≠ d) (h : k ∉ L) : f (flip y (W k)) = true := by
    cases e : f (flip y (W k)) with
    | false => exact False.elim (h ((memL k).2 ⟨outside ne, e⟩))
    | true => rfl
  have donor : f (flip y ((W d).erase i)) = true := by
    have fl : flip y ((W d).erase i) = flip x (W d) := by
      funext a
      by_cases e : a = i
      · subst a; simp [y, flip, hi]
      · simp [y, flip, e]
    rw [fl, hit d]
  let V (l k : R) : Finset I :=
    if k = d then (W d).erase i else if k = l then insert i (W k) else W k
  have sep (l : R) : Pairwise fun a b => Disjoint (V l a) (V l b) := by
    have orig (k : R) (a : I) (ha : a ∈ V l k) (hn : a ≠ i) : a ∈ W k := by
      by_cases h : k = d
      · subst k; simpa [V, hn] using ha
      · by_cases e : k = l
        · simp only [V, if_neg h, if_pos e, Finset.mem_insert] at ha
          exact ha.resolve_left hn
        · simpa only [V, if_neg h, if_neg e] using ha
    have owner (k : R) (h : i ∈ V l k) : k = l := by
      by_contra hn
      by_cases e : k = d
      · subst k; simp [V] at h
      · exact outside e (by simpa [V, e, hn] using h)
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro u hu hv
    by_cases e : u = i
    · subst u; exact hab ((owner a hu).trans (owner b hv).symm)
    · exact Finset.disjoint_left.mp (disj hab) (orig a u hu e) (orig b u hv e)
  have works (l k : R) (hk : k = l ∨ k ∉ L) : f (flip y (V l k)) = true := by
    by_cases hd : k = d
    · subst k; simpa [V] using donor
    by_cases hl : k = l
    · have fl : flip y (insert i (W k)) = flip x (W k) := by
        funext a
        by_cases e : a = i
        · subst a; simp [y, flip, outside hd]
        · simp [y, flip, e]
      have hv : V l k = insert i (W k) := by simp only [V, if_neg hd, if_pos hl]
      rw [hv, fl, hit k]
    · simpa [V, hd, hl] using safe k hd (hk.resolve_left hl)
  have er := Finset.card_erase_add_one hi
  have smaller : moveCost ((W d).erase i).card < moveCost (W d).card := by
    unfold moveCost
    split_ifs <;> omega
  by_cases emp : L = ∅
  · have allhit := fun k => works d k (Or.inr (by simp [emp]))
    have lo := opt y (V d) y0 (sep d) allhit
    have lt : (∑ k, moveCost (V d k).card) < ∑ k, moveCost (W k).card := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases h : k = d
        · subst k; simpa [V] using smaller.le
        · simp [V, h]
      · exact ⟨d, Finset.mem_univ _, by simpa [V] using smaller⟩
    omega
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  have each (k) (h : k ∈ L) : price (W k).card ≤ load W G i :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (price (W j).card)) h
  have count : L.card * 7 ≤ load W G i := by
    calc
      _ = ∑ _k ∈ L, 7 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by unfold price; split_ifs <;> decide
  have lpos : 0 < L.card := Finset.card_pos.mpr ⟨l, hl⟩
  by_cases pair : (W d).card = 2
  · have bound : load W G i < 28 := by simpa [demand, pair] using cheap
    have zn : z ∉ L := by
      intro h
      have := each z h
      simp [hz, price] at this
      omega
    have zd : z ≠ d := by intro h; rw [h, pair] at hz; contradiction
    have zhit := safe z zd zn
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hz
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show ((W d).erase i).card = 1 by omega)
    have ba : b ≠ a := by
      intro e
      have bm : b ∈ (W d).erase i := by simp [hb]
      exact Finset.disjoint_left.mp (disj zd.symm) (Finset.mem_erase.mp bm).2 (by simp [ha, e])
    refine ⟨i, y0, ?_, ?_⟩
    · have sb : f (flip y {b}) ≠ f y := by rw [← hb, donor, y0]; decide
      have sa : f (flip y {a}) ≠ f y := by rw [← ha, zhit, y0]; decide
      calc
        2 = ({b,a} : Finset I).card := by simp [ba]
        _ ≤ sensitivityAt f y := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sb⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sa⟩
    · let S := (Finset.univ : Finset R) \ L.erase l
      have cS : S.card = 13 - (L.erase l).card := by
        simpa [S, R] using Finset.card_sdiff_of_subset (Finset.subset_univ (L.erase l))
      have cL := Finset.card_erase_add_one hl
      apply le_trans (show 11 ≤ S.card by omega)
      apply rows_lower f y (V l) S (sep l)
      intro k hk
      have ok : k = l ∨ k ∉ L := by
        by_cases e : k = l
        · exact Or.inl e
        · exact Or.inr fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨e, h⟩)
      rw [works l k ok, y0]
      decide
  · have triple : (W d).card = 3 := by
      by_contra hn
      have n1 : (W d).card ≠ 1 := by omega
      simp [demand, n1, pair, hn] at cheap
      omega
    have bound : load W G i < 11 := by simpa [demand, triple] using cheap
    have big : 3 ≤ (W l).card := by
      have c := each l hl
      have p := pos l
      unfold price at c
      split_ifs at c <;> omega
    have cardL : L.card = 1 := by omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp cardL
    have tl : l = t := by simpa [ht] using hl
    have ld : l ≠ d := fun e => (memL l).1 hl |>.1 (e ▸ hi)
    have allhit (k : R) : f (flip y (V l k)) = true := by
      apply works
      by_cases h : k = l
      · exact Or.inl h
      · exact Or.inr (by simpa [ht, ← tl] using h)
    have lo := opt y (V l) y0 (sep l) allhit
    have balance (k : R) :
        moveCost (V l k).card + (if k = d then 15 else 0) =
        moveCost (W k).card + (if k = l then 14 else 0) := by
      by_cases hd : k = d
      · subst k
        have ec : ((W d).erase i).card = 2 := by omega
        norm_num [V, moveCost, triple, ec, ld.symm]
      by_cases hk : k = l
      · subst k
        have vl : V l l = insert i (W l) := by simp [V, ld]
        have ec : (V l l).card = (W l).card + 1 := by
          rw [vl]
          exact Finset.card_insert_of_notMem (outside ld)
        simp only [ec, if_neg ld, if_pos rfl, Nat.add_zero]
        unfold moveCost
        split_ifs <;> omega
      · simp [V, hd, hk]
    have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset R)) rfl (fun k _ => balance k)
    simp only [Finset.sum_add_distrib] at eq
    simp at eq
    omega

end SingletonEscape
```
