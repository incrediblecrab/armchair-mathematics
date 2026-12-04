```lean
namespace DeletionShadow

variable {I : Type} [DecidableEq I]

def goodAdd [Fintype I] (f : Finset I → Bool) (Z : Finset I) :=
  Finset.univ.filter fun i => i ∉ Z ∧ f (insert i Z) = true

def badAdd [Fintype I] (f : Finset I → Bool) (Z : Finset I) :=
  Finset.univ.filter fun i => i ∉ Z ∧ f (insert i Z) = false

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
      have impossible : b / (n+1) + 1 ≤ b / (n+1) :=
        (Nat.le_div_iff_mul_le (show 0 < n+1 by omega)).mpr
          (by simpa only [hc, Nat.mul_comm] using prod)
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

theorem deletion_shadow_charge [Fintype I] (f : Finset I → Bool) (s b : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true → (badDel f Z).card ≤ b)
    (S U : Finset I) (dis : Disjoint S U) (hS : f S = true)
    (free : ∀ j ∈ U, f (insert j S) = true) :
    (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false).card ≤
      (badDel f S).card + allowance b U.card := by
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
    (Nat.add_le_add le_rfl (erosion K b U cap)))

theorem deletion_shadow_bound [Fintype I] (f : Finset I → Bool) (s b : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true → (badDel f Z).card ≤ b)
    (S U : Finset I) (dis : Disjoint S U) (hS : f S = true)
    (free : ∀ j ∈ U, f (insert j S) = true) :
    (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false).card ≤
      b + allowance b U.card :=
  (deletion_shadow_charge f s b hs reject accept S U dis hS free).trans
    (Nat.add_le_add (accept S hS) le_rfl)

private theorem allowance_ceiling (b n : ℕ) : allowance b n ≤ allowance b b := by
  have mono : Monotone (allowance b) := monotone_nat_of_le_succ (by
    intro k
    change allowance b k ≤ allowance b k + b / (k+1)
    omega)
  induction n with
  | zero => exact mono (Nat.zero_le _)
  | succ n ih =>
    by_cases h : n+1 ≤ b
    · exact mono h
    · change allowance b n + b / (n+1) ≤ allowance b b
      simpa only [Nat.div_eq_of_lt (show b < n+1 by omega), Nat.add_zero] using ih

/-- At side ratio `s-1`, every accepting input has a certificate whose weighted
width is at most the pointwise accepting budget plus a dimension-free harmonic
surcharge. `B` consists of required ones and `G` of required zeros. -/
theorem priced_accepting_certificate [Fintype I] (f : Finset I → Bool) (s : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true →
      (badAdd f Z).card + (s-1) * (badDel f Z).card ≤ (s-1)*s)
    (X : Finset I) (hx : f X = true) :
    ∃ B G : Finset I, B ⊆ X ∧ Disjoint X G ∧
      (∀ Y : Finset I, B ⊆ Y → Disjoint Y G → f Y = true) ∧
      G.card + (s-1)*B.card ≤ (s-1)*(s + allowance s s) := by
  classical
  let Box (B : Finset I) := ∀ Y : Finset I, B ⊆ Y → Y ⊆ X → f Y = true
  have shrink : ∀ n : ℕ, ∀ S : Finset I, S.card = n → S ⊆ X → Box S →
      ∃ B : Finset I, B ⊆ X ∧ Box B ∧ ∀ i ∈ B, ¬ Box (B.erase i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hc sub ok
      by_cases done_ : ∀ i ∈ S, ¬ Box (S.erase i)
      · exact ⟨S,sub,ok,done_⟩
      · obtain ⟨i,hi,go⟩ : ∃ i ∈ S, Box (S.erase i) := by
          by_contra! h
          exact done_ h
        have pos : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
        have lt : (S.erase i).card < n := by rw [Finset.card_erase_of_mem hi]; omega
        exact ih _ lt _ rfl (by intro k hk; exact sub (Finset.mem_erase.mp hk).2) go
  obtain ⟨B,hBX,boxB,essential⟩ := shrink X.card X rfl Finset.Subset.rfl (by
    intro Y hXY hYX
    rwa [Finset.Subset.antisymm hYX hXY])
  let U := X \ B
  have dis : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro k hk hu
    exact (Finset.mem_sdiff.mp hu).2 hk
  have hB : f B = true := boxB B Finset.Subset.rfl hBX
  have free (j : I) (hj : j ∈ U) : f (insert j B) = true := by
    apply boxB
    · intro k hk; exact Finset.mem_insert_of_mem hk
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (Finset.mem_sdiff.mp hj).1
      · exact hBX hk
  have exposed (i : I) (hi : i ∈ B) :
      ∃ V : Finset I, V ⊆ U ∧ f ((B ∪ V).erase i) = false := by
    have fail := essential i hi
    change ¬ (∀ Y : Finset I, B.erase i ⊆ Y → Y ⊆ X → f Y = true) at fail
    push_neg at fail
    obtain ⟨Y,hBY,hYX,hn⟩ := fail
    have bad : f Y = false := by simpa using hn
    have absent : i ∉ Y := by
      intro im
      have ok := boxB Y (by
        intro k hk
        by_cases e : k = i
        · simpa only [e] using im
        · exact hBY (Finset.mem_erase.mpr ⟨e,hk⟩)) hYX
      rw [ok] at bad
      cases bad
    refine ⟨Y \ B, ?_, ?_⟩
    · intro k hk
      obtain ⟨hy,hb⟩ := Finset.mem_sdiff.mp hk
      exact Finset.mem_sdiff.mpr ⟨hYX hy,hb⟩
    · have e : (B ∪ (Y \ B)).erase i = Y := by
        ext k
        constructor
        · intro hk
          obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hk
          rcases Finset.mem_union.mp hu with hb | hy
          · exact hBY (Finset.mem_erase.mpr ⟨ne,hb⟩)
          · exact (Finset.mem_sdiff.mp hy).1
        · intro hk
          have ne : k ≠ i := by rintro rfl; exact absent hk
          apply Finset.mem_erase.mpr
          refine ⟨ne, ?_⟩
          by_cases hb : k ∈ B
          · exact Finset.mem_union_left _ hb
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,hb⟩)
      rwa [e]
  have bcap (Z : Finset I) (hz : f Z = true) : (badDel f Z).card ≤ s := by
    by_contra! lt
    have h := Nat.mul_lt_mul_of_pos_left lt (show 0 < s-1 by omega)
    have c := accept Z hz
    omega
  have shadow := deletion_shadow_charge f s s hs reject bcap B U dis hB free
  have small : B.card ≤ (badDel f B).card + allowance s s := by
    refine (Finset.card_le_card ?_).trans (shadow.trans (Nat.add_le_add le_rfl
      (allowance_ceiling s U.card)))
    intro i hi
    exact Finset.mem_filter.mpr ⟨hi,exposed i hi⟩
  refine ⟨B,badAdd f B,hBX,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro j hj hg
    obtain ⟨_,out,hbad⟩ := Finset.mem_filter.mp hg
    have ok := free j (Finset.mem_sdiff.mpr ⟨hj,out⟩)
    rw [ok] at hbad
    cases hbad
  · intro Y sub hd
    have ok := fill (rules f s hs reject).1 B Y hB (by
      intro j hj
      by_cases mem : j ∈ B
      · simpa only [Finset.insert_eq_of_mem mem] using hB
      · by_contra hn
        exact Finset.disjoint_left.mp hd hj (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,mem,by simpa using hn⟩))
    simpa only [Finset.union_eq_right.mpr sub] using ok
  · have cost := Nat.mul_le_mul_left (s-1) small
    have cap := accept B hB
    rw [Nat.mul_add] at cost ⊢
    omega

end DeletionShadow
```
