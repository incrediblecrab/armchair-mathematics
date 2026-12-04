```lean
namespace FourPairTrap

variable {n : ℕ}

private def upBits (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

private def downBits (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  X.filter fun i => g (X.erase i) ≠ g X

def Budget (g : Finset (Fin n) → Bool) : Prop :=
  ∀ X, 2 * (upBits g X).card + 3 * (downBits g X).card ≤
    if g X = true then 9 else 6

private theorem locked_true (g : Finset (Fin n) → Bool) (hb : Budget g)
    {X D : Finset (Fin n)} (hx : g X = true) (hc : 4 ≤ D.card)
    (hu : ∀ i ∈ D, i ∉ X ∧ g (insert i X) = false) :
    ∀ a ∈ X, g (X.erase a) = true := by
  intro a ha
  have hs : D ⊆ upBits g X := by
    intro i hi
    obtain ⟨hn, hz⟩ := hu i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, by simp [hx, hz]⟩
  have hc' := Finset.card_le_card hs
  have h := hb X
  simp [hx] at h
  by_contra hn
  have hm : a ∈ downBits g X := Finset.mem_filter.mpr ⟨ha, by simpa [hx] using hn⟩
  have := Finset.card_pos.mpr ⟨a, hm⟩
  omega

private theorem locked_false (g : Finset (Fin n) → Bool) (hb : Budget g)
    {X : Finset (Fin n)} {i j : Fin n} (hx : g X = false)
    (hi : i ∈ X) (hj : j ∈ X) (hne : i ≠ j)
    (hdi : g (X.erase i) = true) (hdj : g (X.erase j) = true) :
    ∀ a ∈ X, a ≠ i → a ≠ j → g (X.erase a) = false := by
  intro a ha hai haj
  by_contra hn
  have hmi : i ∈ downBits g X := Finset.mem_filter.mpr ⟨hi, by simp [hx, hdi]⟩
  have hmj : j ∈ downBits g X := Finset.mem_filter.mpr ⟨hj, by simp [hx, hdj]⟩
  have hma : a ∈ downBits g X := Finset.mem_filter.mpr ⟨ha, by simpa [hx] using hn⟩
  have hs : ({a,i,j} : Finset (Fin n)) ⊆ downBits g X := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc : 3 ≤ (downBits g X).card := by
    simpa [hai, haj, hne] using Finset.card_le_card hs
  have h := hb X
  simp [hx] at h
  omega

def Pins (g : Finset (Fin n) → Bool) (V : Finset (Fin n))
    (facet : Finset (Fin n) → Prop) (A : Finset (Fin n)) : Prop :=
  ∀ S, facet S → g (A ∪ S) = true ∧
    ∀ j ∈ V \ S, g (insert j (A ∪ S)) = false

theorem remove_anchor (g : Finset (Fin n) → Bool) (hb : Budget g)
    (V : Finset (Fin n)) (facet : Finset (Fin n) → Prop)
    (hV : ∀ S, facet S → S ⊆ V)
    (hup : ∀ S, facet S → 4 ≤ (V \ S).card)
    (hex : ∀ S, facet S → ∀ j ∈ V \ S,
      ∃ i ∈ S, facet ((insert j S).erase i))
    (A : Finset (Fin n)) (hd : Disjoint A V) (hp : Pins g V facet A) :
    Pins g V facet ∅ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact hp
  | @insert a A ha ih =>
    have hdA : Disjoint A V := Finset.disjoint_left.mpr fun i hi =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hi)
    have hav : a ∉ V := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
    apply ih hdA
    intro S hS
    let X := insert a A ∪ S
    have has : a ∉ S := fun hs => hav (hV S hS hs)
    have hax : a ∈ X := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have her : X.erase a = A ∪ S := by
      ext z
      simp only [X, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      grind
    obtain ⟨ht, hf⟩ := hp S hS
    have hupX (i : Fin n) (hi : i ∈ V \ S) : i ∉ X ∧ g (insert i X) = false := by
      obtain ⟨hiv, his⟩ := Finset.mem_sdiff.mp hi
      refine ⟨?_, hf i hi⟩
      intro hm
      rcases Finset.mem_union.mp hm with hin | hin
      · exact Finset.disjoint_left.mp hd hin hiv
      · exact his hin
    constructor
    · rw [← her]
      exact locked_true g hb (X := X) ht (hup S hS) hupX a hax
    · intro j hj
      obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨i, his, hfacet⟩ := hex S hS j hj
      have hiv := hV S hS his
      have hij : i ≠ j := by rintro rfl; exact hjs his
      have hia : i ∉ insert a A := fun h => Finset.disjoint_left.mp hd h hiv
      have h1 : (insert j X).erase j = X := Finset.erase_insert (hupX j hj).1
      have h2 : (insert j X).erase i = insert a A ∪ (insert j S).erase i := by
        ext z
        simp only [X, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        grind
      have h3 : (insert j X).erase a = insert j (A ∪ S) := by
        have haj : a ≠ j := by rintro rfl; exact hav hjv
        ext z
        simp only [X, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        grind
      have hdj : g ((insert j X).erase j) = true := by simpa only [h1] using ht
      have hdi : g ((insert j X).erase i) = true := by
        simpa only [h2] using (hp _ hfacet).1
      have hiX : i ∈ X := Finset.mem_union_right _ his
      have hz := locked_false g hb (hupX j hj).2
        (Finset.mem_insert_of_mem hiX) (Finset.mem_insert_self j X) hij hdi hdj a
        (Finset.mem_insert_of_mem hax) (fun e => hav (e ▸ hiv)) (fun e => hav (e ▸ hjv))
      simpa only [h3] using hz

theorem branching_obstruction (g : Finset (Fin n) → Bool) (hb : Budget g)
    (V A : Finset (Fin n)) (hd : Disjoint A V)
    (legal : Finset (Fin n) → Prop) [DecidablePred legal] (h0 : legal ∅)
    (hbranch : ∀ S, S ⊆ V → legal S → S.card < 4 →
      2 * (4 - S.card) ≤ ((V \ S).filter fun j => legal (insert j S)).card)
    (hv : V.card = 8)
    (hex : ∀ S, S ⊆ V → legal S → S.card = 4 → ∀ j ∈ V \ S,
      ∃ i ∈ S, legal ((insert j S).erase i))
    (hp : Pins g V (fun S => S ⊆ V ∧ legal S ∧ S.card = 4) A) :
    g ∅ = true := by
  classical
  let F (S : Finset (Fin n)) := S ⊆ V ∧ legal S ∧ S.card = 4
  have room (S : Finset (Fin n)) (hf : F S) : 4 ≤ (V \ S).card := by
    rw [Finset.card_sdiff_of_subset hf.1, hv, hf.2.2]
  have exch (S : Finset (Fin n)) (hf : F S) (j : Fin n) (hj : j ∈ V \ S) :
      ∃ i ∈ S, F ((insert j S).erase i) := by
    obtain ⟨i, hi, hl⟩ := hex S hf.1 hf.2.1 hf.2.2 j hj
    obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hj
    refine ⟨i, hi, (Finset.erase_subset _ _).trans (Finset.insert_subset hjv hf.1), hl, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
      Finset.card_insert_of_notMem hjs, hf.2.2]
  have pin := remove_anchor g hb V F (fun _ hs => hs.1) room exch A hd hp
  have clean (S : Finset (Fin n)) (hf : F S) :
      g S = true ∧ ∀ j ∈ V \ S, g (insert j S) = false := by
    simpa only [Finset.empty_union] using pin S hf
  by_contra hnot
  have hz : g ∅ = false := by cases h : g ∅ <;> simp_all
  have walk (k : ℕ) (hk : k ≤ 3) :
      ∃ S : Finset (Fin n), S ⊆ V ∧ legal S ∧ S.card = k ∧ g S = false := by
    induction k with
    | zero => exact ⟨∅, Finset.empty_subset _, h0, Finset.card_empty, hz⟩
    | succ k ih =>
      obtain ⟨S, hsv, hl, hsz, hrej⟩ := ih (by omega)
      let T := (V \ S).filter fun j => legal (insert j S)
      have ht : 2 * (4 - S.card) ≤ T.card := hbranch S hsv hl (by omega)
      have hcap := hb S
      simp [hrej] at hcap
      have hns : ¬ T ⊆ upBits g S := by
        intro hs
        have := Finset.card_le_card hs
        omega
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hns
      obtain ⟨hjv', hleg⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hjv'
      refine ⟨insert j S, Finset.insert_subset hjv hsv, hleg, by simp [hjs, hsz], ?_⟩
      by_contra hn
      exact hj' (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hjs, by simpa only [hrej] using hn⟩)
  obtain ⟨S, hsv, hl, hsz, hrej⟩ := walk 3 (by decide)
  have he := hbranch S hsv hl (by omega)
  rw [hsz] at he
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2*(4-3 : ℕ)) he)
  obtain ⟨hjv', hleg⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hjv'
  have hf : F (insert j S) :=
    ⟨Finset.insert_subset hjv hsv, hleg, by simp [hjs, hsz]⟩
  obtain ⟨ht, hu⟩ := clean _ hf
  have hlock := locked_true g hb ht (room _ hf)
    (fun i hi => ⟨(Finset.mem_sdiff.mp hi).2, hu i hi⟩) j (Finset.mem_insert_self _ _)
  simp [Finset.erase_insert hjs, hrej] at hlock

private theorem positive_face (g : Finset (Fin n) → Bool) (hb : Budget g)
    (A S : Finset (Fin n)) (hd : ∀ i ∈ S, i ∉ A)
    (small : ∀ T ⊆ S, T.card ≤ 2 → g (A ∪ T) = true) :
    g (A ∪ S) = true := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : S.card ≤ 2
    · exact small S (fun _ h => h) hc
    by_contra hn
    have hz : g (A ∪ S) = false := by cases e : g (A ∪ S) <;> simp_all
    have sub : S ⊆ downBits g (A ∪ S) := by
      intro i hi
      have hiA := hd i hi
      have ht := ih (S.erase i) (Finset.erase_ssubset hi)
        (fun a ha => hd a (Finset.mem_of_mem_erase ha))
        (fun T hT => small T (hT.trans (Finset.erase_subset _ _)))
      have he : (A ∪ S).erase i = A ∪ S.erase i := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_union]
        grind
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi, by simp [he, ht, hz]⟩
    have := Finset.card_le_card sub
    have h := hb (A ∪ S)
    simp [hz] at h
    omega

private theorem locked_false_add (g : Finset (Fin n) → Bool) (hb : Budget g)
    {X : Finset (Fin n)} {i j : Fin n} (hx : g X = false) (hij : i ≠ j)
    (hi : i ∈ X) (hj : j ∈ X)
    (hdi : g (X.erase i) = true) (hdj : g (X.erase j) = true) (k : Fin n) :
    g (insert k X) = false := by
  by_cases hk : k ∈ X
  · simpa only [Finset.insert_eq_of_mem hk] using hx
  by_contra hn
  have hmi : i ∈ downBits g X := Finset.mem_filter.mpr ⟨hi, by simp [hdi, hx]⟩
  have hmj : j ∈ downBits g X := Finset.mem_filter.mpr ⟨hj, by simp [hdj, hx]⟩
  have hc : 1 < (downBits g X).card := Finset.one_lt_card.mpr ⟨i, hmi, j, hmj, hij⟩
  have hm : k ∈ upBits g X := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hk, by simpa only [hx] using hn⟩
  have := Finset.card_pos.mpr ⟨k, hm⟩
  have h := hb X
  simp [hx] at h
  omega

private theorem rejecting_prism (g : Finset (Fin n) → Bool) (hb : Budget g)
    (A S : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∉ A ∪ S) (hj : j ∉ A ∪ S)
    (hz : g (insert j (insert i A)) = false)
    (left : ∀ T ⊆ S, g (insert i (A ∪ T)) = true)
    (right : ∀ T ⊆ S, g (insert j (A ∪ T)) = true) :
    g (insert j (insert i (A ∪ S))) = false := by
  have walk (T : Finset (Fin n)) (hT : T ⊆ S) :
      g (insert j (insert i (A ∪ T))) = false := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.union_empty] using hz
    | @insert k T hk ih =>
      have ht : T ⊆ S := (Finset.subset_insert k T).trans hT
      let U := A ∪ T
      let Y := insert j (insert i U)
      have sub : U ⊆ A ∪ S := by
        intro a ha
        rcases Finset.mem_union.mp ha with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (ht h)
      have hiU : i ∉ U := fun h => hi (sub h)
      have hjU : j ∉ U := fun h => hj (sub h)
      have hj' : j ∉ insert i U := by simp [Ne.symm hij, hjU]
      have hei : Y.erase i = insert j U := by
        ext a
        simp only [Y, Finset.mem_erase, Finset.mem_insert]
        grind
      have hdi : g (Y.erase i) = true := by rw [hei]; exact right T ht
      have hdj : g (Y.erase j) = true := by
        change g ((insert j (insert i U)).erase j) = true
        rw [Finset.erase_insert hj']
        exact left T ht
      have he : insert j (insert i (A ∪ insert k T)) = insert k Y := by
        ext a
        simp only [Y, U, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [he]
      exact locked_false_add g hb (X := Y) (ih ht) hij
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_self _ _) hdi hdj k
  exact walk S (fun _ h => h)

private theorem push_insert (A T : Finset (Fin n)) (i : Fin n) :
    insert i (A ∪ T) = A ∪ insert i T := by
  ext a
  simp only [Finset.mem_insert, Finset.mem_union]
  tauto

/-- Only the labels at distance at most two above the anchor need be pinned.
For a matching, `legal` means containing no entire pair: adding a missing
coordinate to a full transversal creates one forbidden pair, and removing
its mate restores legality. -/
theorem pins_from_radius_two (g : Finset (Fin n) → Bool) (hb : Budget g)
    (V A : Finset (Fin n)) (hd : Disjoint A V)
    (legal facet : Finset (Fin n) → Prop)
    (down : ∀ S, legal S → ∀ T ⊆ S, legal T)
    (faces : ∀ S, facet S → S ⊆ V ∧ legal S)
    (small : ∀ T, T ⊆ V → T.card ≤ 2 → (g (A ∪ T) = true ↔ legal T))
    (edge : ∀ S, facet S → ∀ j ∈ V \ S,
      ∃ i ∈ S, ¬legal {i,j} ∧ legal ((insert j S).erase i)) :
    Pins g V facet A := by
  classical
  have yes (S : Finset (Fin n)) (hsv : S ⊆ V) (hl : legal S) : g (A ∪ S) = true :=
    positive_face g hb A S (fun _ hi ha => Finset.disjoint_left.mp hd ha (hsv hi))
      (fun T hT hc => (small T (hT.trans hsv) hc).2 (down S hl T hT))
  intro S hf
  obtain ⟨hsv, hl⟩ := faces S hf
  refine ⟨yes S hsv hl, ?_⟩
  intro j hj
  obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨i, his, hbad, hswap⟩ := edge S hf j hj
  have hij : i ≠ j := by rintro rfl; exact hjs his
  have hiA : i ∉ A := fun h => Finset.disjoint_left.mp hd h (hsv his)
  have hjA : j ∉ A := fun h => Finset.disjoint_left.mp hd h hjv
  let U := S.erase i
  have hiU : i ∉ A ∪ U := by simp [U, hiA]
  have hjU : j ∉ A ∪ U := by simp [U, hjA, hjs]
  have pairV : ({i,j} : Finset (Fin n)) ⊆ V := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hsv his
    · exact hjv
  have seed : g (insert j (insert i A)) = false := by
    have e : insert j (insert i A) = A ∪ {i,j} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    rw [e]
    cases he : g (A ∪ {i,j}) with
    | false => rfl
    | true => exact (hbad ((small _ pairV (by simp [hij])).1 he)).elim
  have left (T : Finset (Fin n)) (ht : T ⊆ U) : g (insert i (A ∪ T)) = true := by
    rw [push_insert]
    have hsub : insert i T ⊆ S := Finset.insert_subset his (ht.trans (Finset.erase_subset _ _))
    exact yes _ (hsub.trans hsv) (down S hl _ hsub)
  have right (T : Finset (Fin n)) (ht : T ⊆ U) : g (insert j (A ∪ T)) = true := by
    rw [push_insert]
    have hsub : insert j T ⊆ (insert j S).erase i := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_insert_self _ _⟩
      · obtain ⟨hzi, hzs⟩ := Finset.mem_erase.mp (ht h)
        exact Finset.mem_erase.mpr ⟨hzi, Finset.mem_insert_of_mem hzs⟩
    have hV : (insert j S).erase i ⊆ V :=
      (Finset.erase_subset _ _).trans (Finset.insert_subset hjv hsv)
    exact yes _ (hsub.trans hV) (down _ hswap _ hsub)
  have he : insert i (A ∪ U) = A ∪ S := calc
    _ = A ∪ insert i U := push_insert _ _ _
    _ = A ∪ S := congrArg (fun T => A ∪ T) (Finset.insert_erase his)
  rw [← he]
  exact rejecting_prism g hb A U hij hiU hjU seed left right

end FourPairTrap
```
