```lean
namespace DeletionShadow

variable {I : Type} [DecidableEq I]

def goodAdd [Fintype I] (f : Finset I → Bool) (Z : Finset I) :=
  Finset.univ.filter fun i => i ∉ Z ∧ f (insert i Z) = true

def goodDel (f : Finset I → Bool) (Z : Finset I) :=
  Z.filter fun i => f (Z.erase i) = true

def badDel (f : Finset I → Bool) (Z : Finset I) :=
  Z.filter fun i => f (Z.erase i) = false

private def Square (f : Finset I → Bool) : Prop :=
  ∀ X i j, f (insert i X) = true → f (insert j X) = true →
    f (insert j (insert i X)) = true

private def Exit (f : Finset I → Bool) : Prop :=
  ∀ Z j k t, f Z = false → j ∈ Z → f (Z.erase j) = true →
    k ∉ Z → t ∉ Z → k ≠ t → f (insert k Z) = true → f (insert t Z) = false

private theorem two {S : Finset I} {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) : 2 ≤ S.card := by
  have sub : ({i,j} : Finset I) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hi
    · simpa only [Finset.mem_singleton.mp hz] using hj
  simpa [ne] using Finset.card_le_card sub

private theorem rules [Fintype I] (f : Finset I → Bool) (s : ℕ) (hs : 3 ≤ s)
    (budget : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s) :
    Square f ∧ Exit f := by
  constructor
  · intro X i j hi hj
    by_cases ij : i = j
    · subst j; simpa using hi
    by_cases im : i ∈ X
    · simpa only [Finset.insert_eq_of_mem im] using hj
    by_cases jm : j ∈ X
    · have h : j ∈ insert i X := Finset.mem_insert_of_mem jm
      simpa only [Finset.insert_eq_of_mem h] using hi
    let Z := insert j (insert i X)
    change f Z = true
    by_contra hn
    have hz : f Z = false := by simpa using hn
    have ej : Z.erase j = insert i X := by simp [Z, Ne.symm ij, jm]
    have ei : Z.erase i = insert j X := by
      dsimp [Z]
      rw [Finset.insert_comm j i X]
      simp [ij, im]
    have vi : i ∈ goodDel f Z := Finset.mem_filter.mpr
      ⟨by simp [Z], by simpa only [ei] using hj⟩
    have vj : j ∈ goodDel f Z := Finset.mem_filter.mpr
      ⟨by simp [Z], by simpa only [ej] using hi⟩
    have h := Nat.mul_le_mul_left (s-1) (two vi vj ij)
    have cap := budget Z hz
    omega
  · intro Z j k t hz jm hj km tm kt hk
    by_cases ht : f (insert t Z) = true
    · have vk : k ∈ goodAdd f Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, km, hk⟩
      have vt : t ∈ goodAdd f Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, tm, ht⟩
      have vj : j ∈ goodDel f Z := Finset.mem_filter.mpr ⟨jm, hj⟩
      have hd : 1 ≤ (goodDel f Z).card := Finset.card_pos.mpr ⟨j,vj⟩
      have h := Nat.mul_le_mul_left (s-1) hd
      have a := two vk vt kt
      have cap := budget Z hz
      exfalso
      omega
    · simpa using ht

private theorem slide (X V : Finset I) (j : I) :
    X ∪ insert j V = insert j (X ∪ V) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

private theorem fill {f : Finset I → Bool} (sq : Square f) (X V : Finset I)
    (hx : f X = true) (h : ∀ k ∈ V, f (insert k X) = true) : f (X ∪ V) = true := by
  induction V using Finset.induction_on generalizing X with
  | empty => simpa using hx
  | @insert j V hj ih =>
    have base := h j (Finset.mem_insert_self _ _)
    have go := ih (insert j X) base (fun t ht =>
      sq X j t base (h t (Finset.mem_insert_of_mem ht)))
    have eq : insert j X ∪ V = insert j (X ∪ V) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    simpa only [slide, eq] using go

-- On the lower sheet, exactly one bad singleton cannot be repaired by adding
-- any of the good singletons: the upper sheet already supplies an accepting exit.
private theorem unique_exposed {f : Finset I → Bool} (sq : Square f) (exit : Exit f)
    (S U : Finset I) (dis : Disjoint S U)
    (top : ∀ V ⊆ U, f (S ∪ V) = true) (i j : I) (hi : i ∈ S) (hj : j ∈ U)
    (base : f (S.erase i) = true) (bad : f (insert j (S.erase i)) = false)
    (other : ∀ t ∈ U, t ≠ j → f (insert t (S.erase i)) = true) :
    f ((S ∪ U).erase i) = false := by
  let X := S.erase i
  have restore : insert i X = S := Finset.insert_erase hi
  have iU : i ∉ U := fun h => Finset.disjoint_left.mp dis hi h
  have jS : j ∉ S := fun h => Finset.disjoint_left.mp dis h hj
  have ij : i ≠ j := by rintro rfl; exact jS hi
  have jX : j ∉ X := fun h => jS (Finset.mem_erase.mp h).2
  have iX : i ∉ X := Finset.notMem_erase _ _
  have stripe : ∀ V : Finset I, V ⊆ U → j ∉ V → f (insert j (X ∪ V)) = false := by
    intro V
    induction V using Finset.induction_on with
    | empty => intro _ _; simpa [X] using bad
    | @insert t V ht ih =>
      intro sub notJ
      have tu := sub (Finset.mem_insert_self _ _)
      have tv : V ⊆ U := by intro z hz; exact sub (Finset.mem_insert_of_mem hz)
      have jv : j ∉ V := fun h => notJ (Finset.mem_insert_of_mem h)
      have tj : t ≠ j := by rintro rfl; exact notJ (Finset.mem_insert_self _ _)
      have tS : t ∉ S := fun h => Finset.disjoint_left.mp dis h tu
      have tX : t ∉ X := fun h => tS (Finset.mem_erase.mp h).2
      have it : i ≠ t := by rintro rfl; exact tS hi
      have iv : i ∉ V := fun h => iU (tv h)
      let Z := insert j (X ∪ V)
      have jabs : j ∉ X ∪ V := by simp [jX, jv]
      have ez : Z.erase j = X ∪ V := by simp [Z, jabs]
      have ei : insert i Z = S ∪ insert j V := by
        calc
          insert i Z = insert i X ∪ insert j V := by
            ext z
            simp only [Z, Finset.mem_union, Finset.mem_insert]
            tauto
          _ = _ := by rw [restore]
      have low := fill sq X V base (fun k hk => other k (tv hk) (by
        rintro rfl; exact jv hk))
      have high := top (insert j V) (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | h
        · exact hj
        · exact tv h)
      have go := exit Z j i t (ih tv jv) (Finset.mem_insert_self _ _)
        (by simpa only [ez] using low) (by simp [Z, ij, iX, iv])
        (by simp [Z, tj, tX, ht]) it (by simpa only [ei] using high)
      rw [slide, Finset.insert_comm j t]
      exact go
  have eq : (S ∪ U).erase i = insert j (X ∪ U.erase j) := by
    ext k
    by_cases ki : k = i
    · subst k; simp [X, ij, iU]
    by_cases kj : k = j
    · subst k; simp [hj, Ne.symm ij]
    · simp [X, ki, kj]
  rw [eq]
  exact stripe (U.erase j) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)

/-- The integer harmonic budget: after the `b`-th term all further increments vanish. -/
def allowance (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => allowance b n + b / (n+1)

private def leaf (K : I → Finset I) (V : Finset I) (j : I) :=
  K j \ (V.erase j).biUnion K

private theorem erosion (K : I → Finset I) (b : ℕ) (U : Finset I)
    (cap : ∀ V ⊆ U, (∑ j ∈ V, (leaf K V j).card) ≤ b) :
    (U.biUnion K).card ≤ allowance b U.card := by
  suffices main : ∀ n : ℕ, ∀ V : Finset I, V.card = n →
      (∀ T ⊆ V, (∑ j ∈ T, (leaf K T j).card) ≤ b) →
      (V.biUnion K).card ≤ allowance b n from main _ U rfl cap
  intro n
  induction n with
  | zero =>
    intro V hc _
    have hv := Finset.card_eq_zero.mp hc
    subst V
    simp [allowance]
  | succ n ih =>
    intro V hc bound
    have small : ∃ j ∈ V, (leaf K V j).card ≤ b / (n+1) := by
      by_contra! hn
      have prod : V.card * (b / (n+1) + 1) ≤ b := by
        calc
          V.card * (b / (n+1) + 1) = ∑ _j ∈ V, (b / (n+1) + 1) := by simp
          _ ≤ ∑ j ∈ V, (leaf K V j).card := Finset.sum_le_sum fun j hj => hn j hj
          _ ≤ b := bound V Finset.Subset.rfl
      rw [hc, Nat.mul_add, Nat.mul_one] at prod
      have hm := Nat.mod_lt b (Nat.succ_pos n)
      have he := Nat.mod_add_div b (n+1)
      omega
    obtain ⟨j,hj,hsmall⟩ := small
    let T := V.erase j
    have sub : T ⊆ V := Finset.erase_subset _ _
    have ct : T.card = n := by simp [T, Finset.card_erase_of_mem hj, hc]
    have old := ih T ct (fun Z hz => bound Z (fun ⦃k⦄ hk => sub (hz hk)))
    have eq : V.biUnion K = T.biUnion K ∪ leaf K V j := by
      ext i
      constructor
      · intro hi
        by_cases hit : i ∈ T.biUnion K
        · exact Finset.mem_union_left _ hit
        obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp hi
        have kj : k = j := by
          by_contra ne
          exact hit (Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨ne,hk⟩, hik⟩)
        subst k
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hik,hit⟩)
      · intro hi
        rcases Finset.mem_union.mp hi with h | h
        · obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_biUnion.mpr ⟨k,sub hk,hik⟩
        · exact Finset.mem_biUnion.mpr ⟨j,hj,(Finset.mem_sdiff.mp h).1⟩
    calc
      (V.biUnion K).card ≤ (T.biUnion K).card + (leaf K V j).card := by
        rw [eq]
        exact Finset.card_union_le _ _
      _ ≤ allowance b (n+1) := Nat.add_le_add old hsmall

/-- Above an accepting origin `S`, let `U` consist of individually free additions.
Count a fixed-on coordinate just once if deleting it rejects *anywhere* on the
entire `U`-cube. The bound depends on the accepting deletion budget `b`, not
linearly on the dimension of that cube. -/
theorem deletion_shadow_bound [Fintype I] (f : Finset I → Bool) (s b : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true → (badDel f Z).card ≤ b)
    (S U : Finset I) (dis : Disjoint S U) (hS : f S = true)
    (free : ∀ j ∈ U, f (insert j S) = true) :
    (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false).card ≤
      b + allowance b U.card := by
  classical
  obtain ⟨sq,ex⟩ := rules f s hs reject
  let K (j : I) := S.filter fun i =>
    f (S.erase i) = true ∧ f (insert j (S.erase i)) = false
  have top (V : Finset I) (hv : V ⊆ U) : f (S ∪ V) = true :=
    fill sq S V hS (fun k hk => free k (hv hk))
  have cap (V : Finset I) (sub : V ⊆ U) : (∑ j ∈ V, (leaf K V j).card) ≤ b := by
    have pd : (V : Set I).PairwiseDisjoint (leaf K V) := by
      intro j hj k hk jk
      apply Finset.disjoint_left.mpr
      intro i hij hik
      exact (Finset.mem_sdiff.mp hij).2 (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_erase.mpr ⟨Ne.symm jk,hk⟩, (Finset.mem_sdiff.mp hik).1⟩)
    calc
      (∑ j ∈ V, (leaf K V j).card) = (V.biUnion (leaf K V)).card :=
        (Finset.card_biUnion pd).symm
      _ ≤ (badDel f (S ∪ V)).card := by
        apply Finset.card_le_card
        intro i hit
        obtain ⟨j,hj,hpriv⟩ := Finset.mem_biUnion.mp hit
        obtain ⟨hk,unique⟩ := Finset.mem_sdiff.mp hpriv
        obtain ⟨hi,base,bad⟩ := Finset.mem_filter.mp hk
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_union_left _ hi, ?_⟩
        apply unique_exposed sq ex S V (dis.mono_right sub)
          (fun T hT => top T (fun ⦃k⦄ hz => sub (hT hz))) i j hi hj base bad
        intro t ht tj
        by_contra hn
        have hfalse : f (insert t (S.erase i)) = false := by simpa using hn
        exact unique (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_erase.mpr ⟨tj,ht⟩, Finset.mem_filter.mpr ⟨hi,base,hfalse⟩⟩)
      _ ≤ b := accept _ (top V sub)
  have cover : (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false)
      ⊆ badDel f S ∪ U.biUnion K := by
    intro i hit
    obtain ⟨hi,V,sub,hbad⟩ := Finset.mem_filter.mp hit
    by_cases h : f (S.erase i) = false
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    apply Finset.mem_union_right
    by_contra hn
    have base : f (S.erase i) = true := by simpa using h
    have low := fill sq (S.erase i) V base (by
      intro t ht
      by_contra hn'
      have hfalse : f (insert t (S.erase i)) = false := by simpa using hn'
      exact hn (Finset.mem_biUnion.mpr ⟨t,sub ht,Finset.mem_filter.mpr ⟨hi,base,hfalse⟩⟩))
    have iv : i ∉ V := fun hm => Finset.disjoint_left.mp dis hi (sub hm)
    have eq : (S ∪ V).erase i = S.erase i ∪ V := by
      ext k
      by_cases ki : k = i
      · subst k; simp [iv]
      · simp [ki]
    rw [eq,low] at hbad
    cases hbad
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (accept S hS) (erosion K b U cap)))

end DeletionShadow
```
