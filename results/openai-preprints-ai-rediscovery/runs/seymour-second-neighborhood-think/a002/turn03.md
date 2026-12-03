```lean
namespace SixColumnReduction

variable {V : Type} [DecidableEq V]

def hood (F : V → Finset V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion F

private theorem mem_hood {F : V → Finset V} {S : Finset V} {a : V} :
    a ∈ hood F S ↔ a ∈ S ∨ ∃ j ∈ S, a ∈ F j := by
  simp [hood]

private theorem hood_mono (F : V → Finset V) {S T : Finset V} (h : S ⊆ T) :
    hood F S ⊆ hood F T := by
  intro a ha
  rcases mem_hood.mp ha with hs | ⟨j,hj,hja⟩
  · exact mem_hood.mpr (.inl (h hs))
  · exact mem_hood.mpr (.inr ⟨j,h hj,hja⟩)

private theorem part (S T : Finset V) :
    (S \ T).card + (S ∩ T).card = S.card := by
  have hd : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext a
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

private theorem disjoint_bound {S T U : Finset V} (hd : Disjoint S T)
    (hs : S ⊆ U) (ht : T ⊆ U) : S.card + T.card ≤ U.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card fun _ h => (Finset.mem_union.mp h).elim (@hs _) (@ht _)

private theorem overlap {H J T U : Finset V} (hd : Disjoint H J)
    (hh : H ⊆ U) (hj : J ⊆ U) (ht : T ⊆ U) :
    H.card + J.card + T.card ≤ U.card + (H ∩ T).card + (J ∩ T).card := by
  have sub : (H ∪ J) ∪ T ⊆ U := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (Finset.mem_union.mp h).elim (@hh _) (@hj _)
    · exact ht h
  have e : (H ∪ J) ∩ T = (H ∩ T) ∪ (J ∩ T) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have h := Finset.card_union_add_card_inter (H ∪ J) T
  rw [e, Finset.card_union_of_disjoint hd] at h
  have hu := Finset.card_le_card sub
  have hc := Finset.card_union_le (H ∩ T) (J ∩ T)
  omega

private theorem flip_count (F : V → Finset V) (S T : Finset V) :
    (∑ i ∈ S, (T ∩ F i).card) =
      ∑ j ∈ T, (S.filter fun i => j ∈ F i).card := by
  have one (i : V) : (T ∩ F i).card = ∑ j ∈ T, if j ∈ F i then 1 else 0 := by
    have e : T.filter (fun j => j ∈ F i) = T ∩ F i := by ext; simp
    rw [← Finset.sum_filter, e]
    simp
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp

private theorem cap (F : V → Finset V) (ori : ∀ {i j}, j ∈ F i → i ∉ F j)
    (S : Finset V) :
    2 * (∑ i ∈ S, (S ∩ F i).card) ≤ S.card * (S.card - 1) := by
  let pred (i : V) := S.filter fun j => i ∈ F j
  have e : (∑ i ∈ S, (S ∩ F i).card) = ∑ i ∈ S, (pred i).card :=
    flip_count F S S
  calc
    _ = (∑ i ∈ S, (S ∩ F i).card) + ∑ i ∈ S, (pred i).card := by omega
    _ = ∑ i ∈ S, ((S ∩ F i).card + (pred i).card) := Finset.sum_add_distrib.symm
    _ ≤ ∑ _i ∈ S, (S.card - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hd : Disjoint (S ∩ F i) (pred i) := Finset.disjoint_left.mpr
        (fun _ hx hy => ori (Finset.mem_inter.mp hx).2 (Finset.mem_filter.mp hy).2)
      have hs : S ∩ F i ⊆ S.erase i := by
        intro a ha
        obtain ⟨hS,hF⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_erase.mpr ⟨fun he => by subst a; exact ori hF hF, hS⟩
      have ht : pred i ⊆ S.erase i := by
        intro a ha
        obtain ⟨hS,hF⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_erase.mpr ⟨fun he => by subst a; exact ori hF hF, hS⟩
      simpa only [Finset.card_erase_of_mem hi] using disjoint_bound hd hs ht
    _ = _ := by simp

def RowOK (k z h w : ℕ) : Prop :=
  (z = 0 → 5*h ≤ w + 10*k) ∧
  (z = 1 → 4*h + 6 ≤ w + 8*k) ∧
  (z = 2 → 3*h + 9 ≤ w + 6*k) ∧
  (z = 3 → 2*h + 9 ≤ w + 4*k) ∧
  (z = 4 → h + 6 ≤ w + 2*k)

private theorem row_arith {c k z h w u e : ℕ}
    (hc : z+c = 5) (hr : u < 2*(k+c))
    (hs : c*(h+c+6) ≤ c*u + w + e) (he : 2*e ≤ c*(c-1)) :
    RowOK k z h w := by
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · have : c = 5 := by omega
    subst c; omega
  · have : c = 4 := by omega
    subst c; omega
  · have : c = 3 := by omega
    subst c; omega
  · have : c = 2 := by omega
    subst c; omega
  · have : c = 1 := by omega
    subst c; omega

def Local (A : Finset V) (D : V → Finset V) (m : V → ℕ) (p : Finset V) (q : ℕ) :
    Prop :=
  p ⊆ A ∧ (∑ i ∈ A, (D i).card) ≤ 15 ∧ (∑ i ∈ A, m i) ≤ 9 ∧
  (q = 2 ∨ q = 3) ∧ 5*q ≤ 10 + ∑ i ∈ A, m i ∧ 6 ≤ p.card + q ∧
  ∀ i ∈ A,
    let k := (D i).card
    let H := hood D (D i)
    let full := A.filter fun a => m a = 0
    m i < k ∧ m i ≤ 4 ∧ RowOK k (m i) H.card (∑ j ∈ H, m j) ∧
    (∀ L : Finset V, L ⊆ D i → L.card < k →
      ((H ∩ full) \ hood D L).card + 2*L.card < 2*k) ∧
    (i ∈ p → ∀ j ∈ insert i (D i),
      8 + 2*m i ≤ 2*k + q + m j + (p \ H).card)

theorem extract_in_layer [Fintype V] (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (B : Finset V) (h6 : (firstNeighbors r v).card = 6) (h5 : B.card = 5)
    (hB : secondNeighbors r v ⊆ B) (ab : Disjoint (firstNeighbors r v) B)
    (hmin : ∀ i, 6 ≤ (firstNeighbors r i).card)
    (hbad : ∀ i, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (hcut : ∀ i (S : Finset V), S ⊆ firstNeighbors r i → S ≠ firstNeighbors r i →
      2*S.card ≤ (hood (firstNeighbors r) S).card) :
    let A := firstNeighbors r v
    ∃ (p : Finset V) (q : ℕ),
      Local A (fun i => A ∩ firstNeighbors r i) (fun i => (B \ firstNeighbors r i).card) p q := by
  classical
  let F := firstNeighbors r
  let A := F v
  let D (i : V) := A ∩ F i
  let C (i : V) := B ∩ F i
  let m (i : V) := (B \ F i).card
  let H (i : V) := hood D (D i)
  let U (i : V) := hood F (F i)
  let full := A.filter fun a => m a = 0
  change ∃ p q, Local A D m p q
  change A.card = 6 at h6
  change Disjoint A B at ab
  change ∀ i, 6 ≤ (F i).card at hmin
  have memF {a b : V} : b ∈ F a ↔ r a b := by simp [F, firstNeighbors]
  have ori : ∀ {a b}, b ∈ F a → a ∉ F b :=
    fun hab hba => hr.asymmetric (memF.mp hab) (memF.mp hba)
  have eqU (i : V) : U i = F i ∪ secondNeighbors r i := by
    ext a
    change a ∈ hood F (F i) ↔ _
    simp only [mem_hood, Finset.mem_union, memF, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨j,hj,ha⟩)
      · exact .inl h
      · by_cases hi : r i a
        · exact .inl hi
        · exact .inr ⟨fun he => hr.asymmetric hj (he ▸ ha), hi, j, hj, ha⟩
    · rintro (h | ⟨_,_,j,hj,ha⟩)
      · exact .inl h
      · exact .inr ⟨j,hj,ha⟩
  have bad (i : V) : (U i).card < 2*(F i).card := by
    rw [eqU]
    have h := Finset.card_union_le (F i) (secondNeighbors r i)
    have h' : (secondNeighbors r i).card < (F i).card := hbad i
    omega
  have child {i j : V} (hj : j ∈ F i) : F j ⊆ U i :=
    fun a ha => mem_hood.mpr (.inr ⟨j,hj,ha⟩)
  have dA (i : V) : D i ⊆ A := fun _ h => (Finset.mem_inter.mp h).1
  have dF (i : V) : D i ⊆ F i := fun _ h => (Finset.mem_inter.mp h).2
  have cB (i : V) : C i ⊆ B := fun _ h => (Finset.mem_inter.mp h).1
  have cF (i : V) : C i ⊆ F i := fun _ h => (Finset.mem_inter.mp h).2
  have lay {i : V} (hi : i ∈ A) : (F i).card = (D i).card + (C i).card := by
    have e : D i ∪ C i = F i := by
      ext a
      constructor
      · intro h
        exact (Finset.mem_union.mp h).elim (@dF i _) (@cF i _)
      · intro h
        have ha := child hi h
        rw [eqU v] at ha
        rcases Finset.mem_union.mp ha with hh | hh
        · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hh,h⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨hB hh,h⟩))
    exact e ▸ Finset.card_union_of_disjoint
      (show Disjoint (D i) (C i) from Finset.disjoint_left.mpr
        fun _ h h' => Finset.disjoint_left.mp ab (dA i h) (cB i h'))
  have mc (i : V) : m i + (C i).card = 5 := (part B (F i)).trans h5
  have small (i : V) (hi : i ∈ A) : m i < (D i).card := by
    have h := hmin i
    have h' := lay hi
    have h'' := mc i
    omega
  have sumD : (∑ i ∈ A, (D i).card) ≤ 15 := by
    have h := cap F @ori A
    change 2*(∑ i ∈ A, (D i).card) ≤ A.card * (A.card - 1) at h
    rw [h6] at h
    omega
  have sumM : (∑ i ∈ A, m i) ≤ 9 := by
    have h := Finset.sum_le_sum (s := A) (f := fun i => m i + 1)
      (g := fun i => (D i).card) (fun i hi => small i hi)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, h6] at h
    omega
  let par (b : V) := A.filter fun i => b ∈ F i
  let cost (b : V) := (B ∩ F b).card + (A \ par b).card
  have missed : (∑ b ∈ B, (A \ par b).card) = ∑ i ∈ A, m i := by
    let G (i : V) := B \ F i
    have h := flip_count G A B
    have left (i : V) : B ∩ G i = G i := by
      ext; simp [G]
    simp_rw [left] at h
    refine Eq.trans ?_ h.symm
    apply Finset.sum_congr rfl
    intro b hb
    congr 1
    ext i
    simp only [par, G, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have totalCost : (∑ b ∈ B, cost b) ≤ 10 + ∑ i ∈ A, m i := by
    have h := cap F @ori B
    rw [h5] at h
    simp only [cost, Finset.sum_add_distrib, missed]
    omega
  let q := (10 + ∑ i ∈ A, m i) / 5
  obtain ⟨b,hb,hbest⟩ := Finset.exists_min_image B cost
    (Finset.card_pos.mp (show 0 < B.card by omega))
  have cheap : cost b ≤ q := by
    have h := Finset.sum_le_sum (s := B) (fun t ht => hbest t ht)
    simp only [Finset.sum_const, nsmul_eq_mul, h5] at h
    dsimp only [q]
    omega
  have pA : par b ⊆ A := fun _ h => (Finset.mem_filter.mp h).1
  have ppart : (A \ par b).card + (par b).card = 6 := by
    have e : A ∩ par b = par b := by ext; simp [par]
    simpa only [e,h6] using part A (par b)
  change (B ∩ F b).card + (A \ par b).card ≤ q at cheap
  refine ⟨par b,q,pA,sumD,sumM,by dsimp only [q]; omega,
    by dsimp only [q]; omega,by omega,?_⟩
  intro i hi
  change m i < (D i).card ∧ m i ≤ 4 ∧ RowOK (D i).card (m i) (H i).card _ ∧
    (∀ L : Finset V, L ⊆ D i → L.card < (D i).card →
      ((H i ∩ full) \ hood D L).card + 2*L.card < 2*(D i).card) ∧ _
  have dc : (D i).card ≤ 5 := by
    have hs : D i ⊆ A.erase i := fun a ha => Finset.mem_erase.mpr
      ⟨fun e => by subst a; exact ori (dF i ha) (dF i ha), dA i ha⟩
    simpa only [Finset.card_erase_of_mem hi,h6] using Finset.card_le_card hs
  have hsm := small i hi
  have hrow := bad i
  rw [lay hi] at hrow
  have hA : H i ⊆ A := by
    intro a ha
    rcases mem_hood.mp ha with h | ⟨j,_,h⟩
    · exact dA i h
    · exact dA j h
  have hU : H i ⊆ U i := by
    intro a ha
    rcases mem_hood.mp ha with h | ⟨j,hj,h⟩
    · exact mem_hood.mpr (.inl (dF i h))
    · exact child (dF i hj) (dF j h)
  have disBC (j : V) : Disjoint (H i) (C j) := Finset.disjoint_left.mpr
    (fun _ h h' => Finset.disjoint_left.mp ab (hA h) (cB j h'))
  have cU {j : V} (hj : j ∈ insert i (D i)) : C j ⊆ U i := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact fun _ h => mem_hood.mpr (.inl (cF _ h))
    · exact fun _ h => child (dF i hj) (cF j h)
  refine ⟨hsm,by omega,?_,?_,?_⟩
  · have per (t : V) (ht : t ∈ C i) :
        (H i).card + (C i).card + 6 ≤
          (U i).card + (H i ∩ F t).card + (C i ∩ F t).card := by
      have h := overlap (disBC i) hU (cU (Finset.mem_insert_self ..)) (child (cF i ht))
      have h' := hmin t
      omega
    have incoming : (∑ t ∈ C i, (H i ∩ F t).card) ≤ ∑ j ∈ H i, m j := by
      rw [flip_count]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hc,ha⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_sdiff.mpr ⟨cB i hc, ori ha⟩
    apply row_arith (mc i) hrow (e := ∑ t ∈ C i, (C i ∩ F t).card)
      _ (cap F @ori (C i))
    calc
      _ ≤ (C i).card * (U i).card + (∑ t ∈ C i, (H i ∩ F t).card) +
            ∑ t ∈ C i, (C i ∩ F t).card := by
        simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_add]
          using Finset.sum_le_sum (s := C i) per
      _ ≤ _ := add_le_add (add_le_add le_rfl incoming) le_rfl
  · intro L hL hsize
    let S := C i ∪ L
    let K := ((H i ∩ full) \ hood D L)
    have hS : S ⊆ F i := fun _ h =>
      (Finset.mem_union.mp h).elim (@cF i _) (fun h => dF i (hL h))
    have sCard : S.card = (C i).card + L.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
        fun _ hc hl => Finset.disjoint_left.mp ab (dA i (hL hl)) (cB i hc))
    have ne : S ≠ F i := by
      intro e
      have h := congrArg Finset.card e
      have h' := lay hi
      omega
    have retained := hcut i S hS ne
    change 2*S.card ≤ (hood F S).card at retained
    have subK : K ⊆ U i := fun _ ha =>
      hU (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1
    have hd : Disjoint K (hood F S) := by
      apply Finset.disjoint_left.mpr
      intro a ha hs
      obtain ⟨hpair,hn⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hh,hf⟩ := Finset.mem_inter.mp hpair
      have hz : (B \ F a).card = 0 := (Finset.mem_filter.mp hf).2
      have allB {t : V} (ht : t ∈ B) : t ∈ F a := by
        by_contra ht'
        have pos := Finset.card_pos.mpr
          (show (B \ F a).Nonempty from ⟨t,Finset.mem_sdiff.mpr ⟨ht,ht'⟩⟩)
        omega
      rcases mem_hood.mp hs with h | ⟨t,ht,hta⟩
      · rcases Finset.mem_union.mp h with hc | hl
        · exact Finset.disjoint_left.mp ab (hA hh) (cB i hc)
        · exact hn (mem_hood.mpr (.inl hl))
      · rcases Finset.mem_union.mp ht with hc | hl
        · exact ori hta (allB (cB i hc))
        · exact hn (mem_hood.mpr (.inr ⟨t,hl,Finset.mem_inter.mpr ⟨hA hh,hta⟩⟩))
    have h := disjoint_bound hd subK (hood_mono F hS)
    change K.card + 2*L.card < 2*(D i).card
    omega
  · intro hip j hj
    have ib : b ∈ F i := (Finset.mem_filter.mp hip).2
    have ov := overlap (disBC j) hU (cU hj) (child ib)
    have lim : (C j ∩ F b).card ≤ (B ∩ F b).card :=
      Finset.card_le_card fun _ h => Finset.mem_inter.mpr
        ⟨cB j (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
    have hd : Disjoint (H i ∩ F b) (par b ∩ H i) := by
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      exact ori (Finset.mem_inter.mp ha).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp ha').1).2
    have left := disjoint_bound hd
      (show H i ∩ F b ⊆ H i from fun _ h => (Finset.mem_inter.mp h).1)
      (show par b ∩ H i ⊆ H i from fun _ h => (Finset.mem_inter.mp h).2)
    have right := part (par b) (H i)
    have hdeg := hmin b
    have hci := mc i
    have hcj := mc j
    change 8 + 2*m i ≤ 2*(D i).card + q + m j + (par b \ H i).card
    omega

private theorem extend_layer {S Y : Finset V} (sub : S ⊆ Y) :
    ∀ k : ℕ, S.card ≤ k → k ≤ Y.card →
      ∃ Z : Finset V, S ⊆ Z ∧ Z ⊆ Y ∧ Z.card = k := by
  intro k
  induction k with
  | zero =>
    intro hs _
    exact ⟨S, fun _ h => h, sub, by omega⟩
  | succ k ih =>
    intro hs hy
    by_cases h : S.card = k+1
    · exact ⟨S,fun _ ha => ha,sub,h⟩
    obtain ⟨Z,hS,hY,hk⟩ := ih (by omega) (by omega)
    obtain ⟨a,ha,hn⟩ : ∃ a ∈ Y, a ∉ Z := by
      by_contra! hno
      have hle := Finset.card_le_card (show Y ⊆ Z from fun i hi => hno i hi)
      omega
    refine ⟨insert a Z, fun _ ht => Finset.mem_insert.mpr (.inr (hS ht)), ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ha
      · exact hY ht
    · simp [hn,hk]

def SortedProfile : Prop :=
  ∃ (D : Fin 6 → Finset (Fin 6)) (m : Fin 6 → ℕ) (p : Finset (Fin 6)) (q : ℕ),
    (∀ i j, j ∈ D i → i ∉ D j) ∧
    Monotone (fun i => 16*m i + 2*(D i).card + if i ∈ p then 1 else 0) ∧
    Local Finset.univ D m p q

private theorem sorted_of_local {A : Finset V} (ha : A.card = 6)
    {D : V → Finset V} {m : V → ℕ} {p : Finset V} {q : ℕ}
    (closed : ∀ i ∈ A, D i ⊆ A) (ori : ∀ {i j}, j ∈ D i → i ∉ D j)
    (h : Local A D m p q) : SortedProfile := by
  classical
  let key (i : V) := 16*m i + 2*(D i).card + if i ∈ p then 1 else 0
  let f₀ : Fin 6 ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using ha : Fintype.card ↥A = 6)).symm
  let g (i : Fin 6) := key (f₀ i).val
  let f := (Tuple.sort g).trans f₀
  let e : Fin 6 ↪ V := ⟨fun i => (f i).val, fun _ _ he => f.injective (Subtype.ext he)⟩
  have sortKey : Monotone (fun i : Fin 6 => key (e i)) := by
    change Monotone (g ∘ Tuple.sort g)
    exact Tuple.monotone_sort g
  let back (S : Finset V) := Finset.univ.filter (fun i : Fin 6 => e i ∈ S)
  have mb (S : Finset V) (i : Fin 6) : i ∈ back S ↔ e i ∈ S := by simp [back]
  have ea (i : Fin 6) : e i ∈ A := (f i).property
  have push (S : Finset V) (hs : S ⊆ A) : (back S).map e = S := by
    ext a
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
      exact (mb S i).mp hi
    · intro ht
      let i := f.symm ⟨a, hs ht⟩
      have ei : e i = a := congrArg Subtype.val (f.apply_symm_apply ⟨a,hs ht⟩)
      exact Finset.mem_map.mpr ⟨i,(mb S i).mpr (by rwa [ei]),ei⟩
  have univMap : (Finset.univ : Finset (Fin 6)).map e = A := by
    have hu : back A = Finset.univ := by ext i; simp [back, ea i]
    simpa only [hu] using push A (fun _ hi => hi)
  have cardOf {X : Finset (Fin 6)} {Y : Finset V} (hXY : X.map e = Y) :
      X.card = Y.card := by simpa only [Finset.card_map] using congrArg Finset.card hXY
  have sumOf (X : Finset (Fin 6)) (w : V → ℕ) :
      (∑ i ∈ X, w (e i)) = ∑ a ∈ X.map e, w a := by simp
  obtain ⟨hp,hd,hm,hq,hq',hpc,rows⟩ := h
  let E (i : Fin 6) := back (D (e i))
  let μ (i : Fin 6) := m (e i)
  let P' := back p
  have ed (i : Fin 6) : (E i).map e = D (e i) := push _ (closed _ (ea i))
  have ec (i : Fin 6) : (E i).card = (D (e i)).card := cardOf (ed i)
  have ep : P'.map e = p := push p hp
  have ek (i : Fin 6) :
      (16*μ i + 2*(E i).card + if i ∈ P' then 1 else 0) = key (e i) := by
    simp only [μ, ec, P', mb, key]
  have sumD : (∑ i, (E i).card) = ∑ a ∈ A, (D a).card := by
    simp_rw [ec]
    simpa only [univMap] using sumOf Finset.univ (fun a => (D a).card)
  have sumM : (∑ i, μ i) = ∑ a ∈ A, m a := by
    simpa only [univMap] using sumOf Finset.univ m
  have hoodMap (L : Finset (Fin 6)) : (hood E L).map e = hood D (L.map e) := by
    ext a
    simp only [Finset.mem_map, mem_hood]
    constructor
    · rintro ⟨i,(hi | ⟨j,hj,hi⟩),rfl⟩
      · exact .inl ⟨i,hi,rfl⟩
      · exact .inr ⟨e j,⟨j,hj,rfl⟩,(mb _ _).mp hi⟩
    · rintro (⟨i,hi,rfl⟩ | ⟨_,⟨j,hj,rfl⟩,ha'⟩)
      · exact ⟨i,.inl hi,rfl⟩
      · rw [← ed j] at ha'
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha'
        exact ⟨i,.inr ⟨j,hj,hi⟩,rfl⟩
  refine ⟨E, μ, P', q, fun i j hij hji => ori ((mb _ _).mp hij) ((mb _ _).mp hji),
    fun i j hij => ?_, Finset.subset_univ _, sumD.le.trans hd, sumM.le.trans hm,
    hq, by simpa only [sumM] using hq', by simpa only [cardOf ep] using hpc, ?_⟩
  · simpa only [ek] using sortKey hij
  · intro i _
    let H := hood E (E i)
    let F' := (Finset.univ : Finset (Fin 6)).filter fun a => μ a = 0
    have eH : H.map e = hood D (D (e i)) := (hoodMap _).trans (congrArg (hood D) (ed i))
    have eF : F'.map e = A.filter (fun a => m a = 0) := by
      have ef' : F' = back (A.filter (fun a => m a = 0)) := by
        ext t; simp [F', back, μ, ea t]
      rw [ef']
      exact push _ (Finset.filter_subset ..)
    have sH : (∑ j ∈ H, μ j) = ∑ a ∈ hood D (D (e i)), m a := by
      simpa only [eH] using sumOf H m
    obtain ⟨hs,hz,hr,hcut,hcol⟩ := rows (e i) (ea i)
    change μ i < (E i).card ∧ μ i ≤ 4 ∧ RowOK (E i).card (μ i) H.card (∑ j ∈ H, μ j) ∧
      (∀ L : Finset (Fin 6), L ⊆ E i → L.card < (E i).card →
        ((H ∩ F') \ hood E L).card + 2*L.card < 2*(E i).card) ∧
      (i ∈ P' → ∀ j ∈ insert i (E i),
        8 + 2*μ i ≤ 2*(E i).card + q + μ j + (P' \ H).card)
    refine ⟨by simpa only [ec,μ] using hs, hz,
      by simpa only [ec,μ,cardOf eH,sH] using hr, ?_, ?_⟩
    · intro L hL hsize
      have hLD : L.map e ⊆ D (e i) := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
        exact (mb _ _).mp (hL hj)
      have hlt : (L.map e).card < (D (e i)).card := by
        simpa only [Finset.card_map,ec] using hsize
      have elt : (((H ∩ F') \ hood E L).map e) =
          (hood D (D (e i)) ∩ A.filter (fun a => m a = 0)) \ hood D (L.map e) := by
        rw [Finset.map_sdiff, Finset.map_inter, eH, eF, hoodMap]
      simpa only [Finset.card_map, cardOf elt, ec] using hcut (L.map e) hLD hlt
    · intro hi j hj
      have ej : e j ∈ insert (e i) (D (e i)) := by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_insert_self .. 
        · exact Finset.mem_insert.mpr (.inr ((mb _ _).mp hj))
      have epH : (P' \ H).map e = p \ hood D (D (e i)) := by
        rw [Finset.map_sdiff,ep,eH]
      simpa only [ec,μ,cardOf epH] using hcol ((mb _ _).mp hi) (e j) ej

theorem sorted_profile_of_six [Fintype V] (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (h6 : (firstNeighbors r v).card = 6)
    (hmin : ∀ i, 6 ≤ (firstNeighbors r i).card)
    (hbad : ∀ i, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (hcut : ∀ i (S : Finset V), S ⊆ firstNeighbors r i → S ≠ firstNeighbors r i →
      2*S.card ≤ (hood (firstNeighbors r) S).card) : SortedProfile := by
  classical
  let A := firstNeighbors r v
  let Y := Finset.univ \ A
  change A.card = 6 at h6
  have sub : secondNeighbors r v ⊆ Y := by
    intro a ha
    have hn : ¬r v a := by
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.2.1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa [A,firstNeighbors] using hn⟩
  have ori : ∀ {i j}, j ∈ firstNeighbors r i → i ∉ firstNeighbors r j := by
    intro i j hij hji
    exact hr.asymmetric (by simpa [firstNeighbors] using hij : r i j)
      (by simpa [firstNeighbors] using hji)
  have enough : 5 ≤ Y.card := by
    have cnt : Y.card + 6 = Fintype.card V := by
      simpa only [Finset.univ_inter, h6, Finset.card_univ] using part Finset.univ A
    by_contra! hn
    have deg := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : V => 6)
      (g := fun i => (firstNeighbors r i).card) (fun i _ => hmin i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at deg
    have hc := cap (firstNeighbors r) @ori Finset.univ
    simp only [Finset.univ_inter, Finset.card_univ] at hc
    have lim : Fintype.card V - 1 ≤ 10 := by omega
    have hh := Nat.mul_le_mul_left (Fintype.card V) lim
    omega
  have small : (secondNeighbors r v).card ≤ 5 := by
    have hv : (secondNeighbors r v).card < A.card := hbad v
    omega
  obtain ⟨B,hB,hY,h5⟩ := extend_layer sub 5 small enough
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp (hY hb)).2 ha
  obtain ⟨p,q,h⟩ := extract_in_layer r hr v B h6 h5 hB ab hmin hbad hcut
  apply sorted_of_local h6 (D := fun i => A ∩ firstNeighbors r i)
    (m := fun i => (B \ firstNeighbors r i).card) (p := p) (q := q) _ _ h
  · exact fun _ _ _ ht => (Finset.mem_inter.mp ht).1
  · exact fun {_ _} hj hi => ori (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hi).2

end SixColumnReduction
```
