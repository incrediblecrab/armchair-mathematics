```lean
namespace RegularQuartet

def point {I : Type} (y : Fin 4 → Bool) (z : I → Bool) : Fin 4 ⊕ I → Bool :=
  Sum.elim y z

def pack (a b c d : Bool) : BitVec 4 :=
  (if a then 1 else 0) ||| (if b then 2 else 0) |||
  (if c then 4 else 0) ||| (if d then 8 else 0)

def index (y : Fin 4 → Bool) := pack (y 0) (y 1) (y 2) (y 3)
def bit : Fin 4 → BitVec 4 := ![1, 2, 4, 8]
def mask : Fin 4 → BitVec 16 := ![0x5555, 0x3333, 0x0f0f, 0x00ff]
def stride : Fin 4 → Nat := ![1, 2, 4, 8]
def unpack (p : BitVec 4) (i : Fin 4) : Bool := (p &&& bit i) != 0

theorem unpack_index (y : Fin 4 → Bool) : unpack (index y) = y := by
  have bits (a b c d : Bool) :
      unpack (pack a b c d) 0 = a ∧ unpack (pack a b c d) 1 = b ∧
      unpack (pack a b c d) 2 = c ∧ unpack (pack a b c d) 3 = d := by
    simp [unpack, pack, bit]
    bv_decide
  obtain ⟨h0,h1,h2,h3⟩ := bits (y 0) (y 1) (y 2) (y 3)
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

theorem index_unpack (p : BitVec 4) : index (unpack p) = p := by
  simp [index, pack, unpack, bit]
  bv_decide

def readAt (w : BitVec 16) (p : BitVec 4) : Bool :=
  (w &&& ((1 : BitVec 16) <<< p)) != 0

def tab (u : BitVec 4 → Bool) : BitVec 16 :=
  let v (k : BitVec 4) := if u k then ((1 : BitVec 16) <<< k) else 0
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5 ||| v 6 ||| v 7 |||
    v 8 ||| v 9 ||| v 10 ||| v 11 ||| v 12 ||| v 13 ||| v 14 ||| v 15

theorem read_tab (u : BitVec 4 → Bool) (p : BitVec 4) : readAt (tab u) p = u p := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by
    bv_decide
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    unfold readAt tab <;> bv_decide

def row {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool) (z : I → Bool) : BitVec 16 :=
  tab fun p => f (point (unpack p) z)

theorem represents {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool) (y z) :
    f (point y z) = readAt (row f z) (index y) := by
  rw [row, read_tab, unpack_index]

def parity (w : BitVec 16) : BitVec 16 :=
  let v := w ^^^ (w >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) &&& 1

noncomputable def D {I : Type} (f : (I → Bool) → Bool) (i : I) (x : I → Bool) :
    Bool := decide (f (flip x {i}) ≠ f x)

def Degree {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Degree d (D f i)

def dx (i : Fin 4) (v : BitVec 4 → Bool) (p : BitVec 4) : Bool :=
  decide (v (p ^^^ bit i) ≠ v p)

theorem index_flip (y : Fin 4 → Bool) (i : Fin 4) :
    index (flip y {i}) = index y ^^^ bit i := by
  fin_cases i <;> simp [index, pack, bit, flip] <;> bv_decide

private theorem flip_left {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (a : Fin 4) :
    flip (point y z) {Sum.inl a} = point (flip y {a}) z := by
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem flip_right {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (i : I) :
    flip (point y z) {Sum.inr i} = point y (flip z {i}) := by
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem leftD {I : Type} {f : ((Fin 4 ⊕ I) → Bool) → Bool}
    {v : (I → Bool) → BitVec 4 → Bool}
    (rep : ∀ y z, f (point y z) = v z (index y)) (i : Fin 4) :
    ∀ y z, D f (Sum.inl i) (point y z) = dx i (v z) (index y) := by
  intro y z
  simp only [D, dx, flip_left, rep, index_flip]

private theorem read_xor (v w : BitVec 16) (p : BitVec 4) :
    decide (readAt v p ≠ readAt w p) = readAt (v ^^^ w) p := by
  unfold readAt
  bv_decide

private theorem word_four (w : BitVec 16) :
    parity w = if dx 3 (dx 2 (dx 1 (dx 0 (readAt w)))) 0 then 1 else 0 := by
  unfold parity dx readAt
  simp [bit]
  bv_decide

def a : Fin 4 → Fin 4 := ![1,0,0,0]
def b : Fin 4 → Fin 4 := ![2,2,1,1]
def c : Fin 4 → Fin 4 := ![3,3,3,2]

private theorem word_face (w : BitVec 16) (j : Fin 4) :
    parity (w &&& mask j) =
      if dx (c j) (dx (b j) (dx (a j) (readAt w))) 0 then 1 else 0 := by
  fin_cases j <;> unfold parity dx readAt <;> simp [a,b,c,bit,mask] <;> bv_decide

theorem quartic_row_data {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool)
    (deg : Degree 4 f)
    (monomial : ∀ x, D (D (D (D f (Sum.inl 0)) (Sum.inl 1)) (Sum.inl 2))
      (Sum.inl 3) x = true) :
    (∀ z, parity (row f z) = 1) ∧
    (∀ (i : I) (j : Fin 4) z u,
      parity ((row f (flip z {i}) ^^^ row f z) &&& mask j) =
      parity ((row f (flip u {i}) ^^^ row f u) &&& mask j)) := by
  let o : Fin 4 → Bool := fun _ => false
  have iz : index o = 0 := by simp [index, pack, o]
  constructor
  · intro z
    have e := leftD (leftD (leftD (leftD (represents f) 0) 1) 2) 3 o z
    have hit := e.symm.trans (monomial (point o z))
    rw [iz] at hit
    rw [word_four, hit]
    rfl
  · intro i j z u
    have rightRep : ∀ y t, D f (Sum.inr i) (point y t) =
        readAt (row f (flip t {i}) ^^^ row f t) (index y) := by
      intro y t
      simp only [D, flip_right, represents, read_xor]
    let k := D (D (D (D f (Sum.inr i)) (Sum.inl (a j))) (Sum.inl (b j))) (Sum.inl (c j))
    have ev (t : I → Bool) : k (point o t) =
        dx (c j) (dx (b j) (dx (a j) (readAt (row f (flip t {i}) ^^^ row f t)))) 0 := by
      simpa only [iz] using leftD (leftD (leftD rightRep (a j)) (b j)) (c j) o t
    have eq : k (point o z) = k (point o u) :=
      deg (Sum.inr i) (Sum.inl (a j)) (Sum.inl (b j)) (Sum.inl (c j)) _ _
    rw [ev z, ev u] at eq
    simp only [word_face, eq]

def chart (I : Type) : ((I → Bool) × Fin 16) ≃ ((Fin 4 ⊕ I) → Bool) where
  toFun t := point (unpack ⟨t.2⟩) t.1
  invFun u := (fun i => u (.inr i), (index (fun i => u (.inl i))).toFin)
  left_inv t := by
    rcases t with ⟨z,p⟩
    apply Prod.ext
    · rfl
    · exact congrArg BitVec.toFin (index_unpack ⟨p⟩)
  right_inv u := by
    funext j
    rcases j with i | i
    · exact congrFun (unpack_index (fun k => u (.inl k))) i
    · rfl

def edges (w : BitVec 16) (i : Fin 4) :=
  (w ^^^ (w >>> stride i)) &&& mask i

def pop (w : BitVec 16) : BitVec 16 :=
  let x := w - ((w >>> 1) &&& 0x5555)
  let x := (x &&& 0x3333) + ((x >>> 2) &&& 0x3333)
  let x := (x + (x >>> 4)) &&& 0x0f0f
  (x + (x >>> 8)) &&& 0x001f

def charge (b : Bool) : ℕ := if b then 1 else 0
def tick (b : Bool) : BitVec 16 := if b then 1 else 0

private theorem word_sum (w : BitVec 16) (i : Fin 4) :
    (∑ p : Fin 16, tick (dx i (readAt w) ⟨p⟩)) = 2 * pop (edges w i) := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ, tick, dx, readAt, bit, pop, edges, mask, stride] <;>
    bv_decide

private theorem cast_sum {A : Type} (s : Finset A) (v : A → Bool) :
    BitVec.ofNat 16 (∑ p ∈ s, charge (v p)) = ∑ p ∈ s, tick (v p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, BitVec.ofNat_add, ih]
    cases v p <;> rfl

private theorem word_count (w : BitVec 16) (i : Fin 4) :
    (∑ p : Fin 16, charge (dx i (readAt w) ⟨p⟩)) = 2 * (pop (edges w i)).toNat := by
  let v (p : Fin 16) := dx i (readAt w) ⟨p⟩
  have small : (∑ p, charge (v p)) ≤ 16 := by
    calc
      _ ≤ ∑ _p : Fin 16, 1 := Finset.sum_le_sum fun p _ => by cases v p <;> decide
      _ = _ := by simp
  have bound (u : BitVec 16) : pop u ≤ (16 : BitVec 16) := by unfold pop; bv_decide
  have small' : (pop (edges w i)).toNat ≤ 16 := bound _
  have eq := congrArg BitVec.toNat ((cast_sum Finset.univ v).trans (word_sum w i))
  change (∑ p, charge (v p)) % 65536 = (2 * (pop (edges w i)).toNat) % 65536 at eq
  change (∑ p, charge (v p)) = _
  omega

theorem derivative_count {I : Type} [Fintype I] (f : ((Fin 4 ⊕ I) → Bool) → Bool)
    (i : Fin 4) :
    (Finset.univ.filter fun x => f (flip x {Sum.inl i}) ≠ f x).card =
      2 * ∑ z, (pop (edges (row f z) i)).toNat := by
  classical
  let v := D f (Sum.inl i)
  have ind : (∑ x, charge (v x)) =
      (Finset.univ.filter fun x => f (flip x {Sum.inl i}) ≠ f x).card := by
    simp only [charge, v, D, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    simp
  rw [← ind]
  calc
    _ = ∑ t : (I → Bool) × Fin 16, charge (v (chart I t)) :=
      ((chart I).sum_comp (fun x => charge (v x))).symm
    _ = ∑ z, ∑ p : Fin 16, charge (dx i (readAt (row f z)) ⟨p⟩) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro p _
      change charge (D f (Sum.inl i) (point (unpack ⟨p⟩) z)) = _
      rw [leftD (represents f) i, index_unpack]
    _ = _ := by simp only [word_count, Finset.mul_sum]

def single (w : BitVec 16) : Prop := w ≠ 0 ∧ w &&& (w-1) = 0

private theorem pop_low (w : BitVec 16) (hn : w ≠ 0) : (1 : BitVec 16) ≤ pop w := by
  unfold pop
  bv_decide

private theorem pop_high (w : BitVec 16) (hn : w &&& (w-1) ≠ 0) :
    (1 : BitVec 16) < pop w := by
  unfold pop
  bv_decide

def face (w : BitVec 16) (i : Fin 4) : Bool := parity (w &&& mask i) == 0

def background (w : BitVec 16) : Bool :=
  let v := w &&& 7
  (v == 3) || (v == 5) || (v == 6) || (v == 7)

private theorem odd_cross (w : BitVec 16) (odd : parity w = 1) (i : Fin 4) :
    edges w i ≠ 0 := by
  unfold parity at odd
  fin_cases i <;> unfold edges <;> simp [mask, stride] <;> bv_decide

private theorem tight_read (w : BitVec 16) (p : BitVec 4)
    (ht : ∀ i, single (edges w i)) :
    readAt w p = if p = index (face w) then !(background w) else background w := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  clear ht
  simp [single, edges, stride, mask] at h0 h1 h2 h3
  unfold readAt index pack face parity background
  simp [mask]
  bv_decide

theorem rows_of_regular {Z : Type} [Fintype Z] (r : Z → BitVec 16)
    (odd : ∀ z, parity (r z) = 1)
    (regular : ∀ i, (∑ z, (pop (edges (r z) i)).toNat) ≤ Fintype.card Z) :
    ∀ y z, readAt (r z) (index y) =
      if y = face (r z) then !(background (r z)) else background (r z) := by
  classical
  have low (z : Z) (i : Fin 4) : 1 ≤ (pop (edges (r z) i)).toNat :=
    pop_low _ (odd_cross _ (odd z) i)
  have tight (z : Z) (i : Fin 4) : single (edges (r z) i) := by
    refine ⟨odd_cross _ (odd z) i, ?_⟩
    by_contra hn
    have big : 1 < (pop (edges (r z) i)).toNat := pop_high _ hn
    have lt := Finset.sum_lt_sum
      (s := (Finset.univ : Finset Z)) (f := fun _ => 1)
      (g := fun u => (pop (edges (r u) i)).toNat) (fun u _ => low u i)
      ⟨z, Finset.mem_univ _, big⟩
    have opp := regular i
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at lt
    omega
  have inj : Function.Injective index := Function.LeftInverse.injective unpack_index
  intro y z
  simpa only [inj.eq_iff] using tight_read (r z) (index y) (tight z)

private theorem face_eq_iff (w v : BitVec 16) (j : Fin 4) :
    face w j = face v j ↔ parity ((w ^^^ v) &&& mask j) = 0 := by
  generalize he : mask j = m
  unfold face
  rw [he]
  unfold parity
  bv_decide

theorem parallel_of_fourth_differences {I : Type} (r : (I → Bool) → BitVec 16)
    (fourth : ∀ (i : I) (j : Fin 4) z u,
      parity ((r (flip z {i}) ^^^ r z) &&& mask j) =
      parity ((r (flip u {i}) ^^^ r u) &&& mask j)) :
    ∀ i z u, face (r (flip z {i})) = face (r z) ↔
      face (r (flip u {i})) = face (r u) := by
  intro i z u
  have eq (j : Fin 4) :
      face (r (flip z {i})) j = face (r z) j ↔
      face (r (flip u {i})) j = face (r u) j := by
    rw [face_eq_iff, face_eq_iff, fourth i j z u]
  exact ⟨fun h => funext fun j => (eq j).mp (congrFun h j),
    fun h => funext fun j => (eq j).mpr (congrFun h j)⟩

private theorem flip_ne {I : Type} (x : I → Bool) (i : I) : flip x {i} ≠ x := by
  intro he
  have hc := congrFun he i
  cases hx : x i <;> simp [flip, hx] at hc

private theorem cap {J : Type} [Fintype J] (f : (J → Bool) → Bool)
    (x : J → Bool) (B : Finset J) (hb : ∀ i ∈ B, f (flip x {i}) ≠ f x) :
    B.card ≤ sensitivity f := by
  classical
  calc
    _ ≤ sensitivityAt f x := Finset.card_le_card (by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb i hi⟩)
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

-- Regularity is stated on the original function: the whole cube has
-- 16 times as many vertices as there are exterior assignments.
theorem dimension_of_regular_quartet {I : Type} [Fintype I]
    (f : ((Fin 4 ⊕ I) → Bool) → Bool) (hs : sensitivity f ≤ 4)
    (deg : Degree 4 f)
    (monomial : ∀ x, D (D (D (D f (Sum.inl 0)) (Sum.inl 1)) (Sum.inl 2))
      (Sum.inl 3) x = true)
    (regular : ∀ i : Fin 4, (Finset.univ.filter fun x =>
      f (flip x {Sum.inl i}) ≠ f x).card ≤ 2 * Fintype.card (I → Bool))
    (active : ∀ i : I, ∃ z y, f (point y (flip z {i})) ≠ f (point y z)) :
    Fintype.card I ≤ 4 := by
  classical
  obtain ⟨odd, fourth⟩ := quartic_row_data f deg monomial
  have budget (i : Fin 4) :
      (∑ z, (pop (edges (row f z) i)).toNat) ≤ Fintype.card (I → Bool) := by
    have h := regular i
    rw [derivative_count f i] at h
    omega
  let g := fun z => face (row f z)
  let h := fun z => background (row f z)
  have shape (y z) : f (point y z) = if y = g z then !(h z) else h z :=
    (represents f y z).trans (rows_of_regular (row f) odd budget y z)
  have parallel : ∀ i z u, g (flip z {i}) = g z ↔ g (flip u {i}) = g u :=
    parallel_of_fourth_differences (row f) fourth
  let L : Fin 4 ↪ (Fin 4 ⊕ I) := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
  let R : I ↪ (Fin 4 ⊕ I) := ⟨Sum.inr, fun _ _ e => Sum.inr.inj e⟩
  have sat (z : I → Bool) (i : I) :
      f (point (g z) (flip z {i})) = f (point (g z) z) := by
    by_contra hn
    have miss : R i ∉ Finset.univ.map L := by
      intro hin
      obtain ⟨j, _, e⟩ := Finset.mem_map.mp hin
      change Sum.inl j = Sum.inr i at e
      cases e
    have too := (cap f (point (g z) z) (insert (R i) (Finset.univ.map L)) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with e | hj
      · subst j
        change f (flip (point (g z) z) {Sum.inr i}) ≠ _
        rwa [flip_right]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
        change f (flip (point (g z) z) {Sum.inl k}) ≠ _
        rw [flip_left]
        simp [shape, flip_ne (g z) k])).trans hs
    simp [miss] at too
  have same (z : I → Bool) (i : I) (e : g (flip z {i}) = g z) :
      h (flip z {i}) = h z := by
    simpa [shape, e] using sat z i
  have move (z : I → Bool) (i : I) : g (flip z {i}) ≠ g z := by
    intro e
    obtain ⟨u, y, hu⟩ := active i
    have eu := (parallel i z u).mp e
    exact hu (by simp only [shape, eu, same u i eu])
  have opposite (z : I → Bool) (i : I) : h (flip z {i}) = !(h z) := by
    simpa [shape, (move z i).symm] using sat z i
  by_contra! hn
  have h5 : 5 ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq h5
  let z : I → Bool := fun _ => false
  let V := insert (g z) (T.image fun i => g (flip z {i}))
  have im : (T.image fun i => g (flip z {i})).card ≤ T.card := Finset.card_image_le
  have small : V.card ≤ 6 := by
    have ins := Finset.card_insert_le (g z) (T.image fun i => g (flip z {i}))
    change (insert (g z) (T.image fun i => g (flip z {i}))).card ≤ 6
    omega
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → Bool, y ∉ V := by
    by_contra! cover
    have hc := Finset.card_le_card (show Finset.univ ⊆ V from fun j _ => cover j)
    have size : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
    omega
  have base : y ≠ g z := by
    rintro rfl
    exact hy (Finset.mem_insert_self _ _)
  have too := (cap f (point y z) (T.map R) (by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have far : y ≠ g (flip z {i}) := by
      rintro rfl
      exact hy (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    change f (flip (point y z) {Sum.inr i}) ≠ _
    rw [flip_right]
    simp [shape, far, base, opposite z i])).trans hs
  simp [hT] at too

end RegularQuartet
```
