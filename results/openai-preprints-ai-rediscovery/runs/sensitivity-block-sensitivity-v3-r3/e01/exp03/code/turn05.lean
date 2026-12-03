import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


namespace FiniteTest

theorem shrink {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) (hb : f (flip x B) ≠ f x) :
    ∃ A ⊆ B, f (flip x A) ≠ f x ∧ A.card ≤ sensitivity f := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases h : ∃ A ⊂ B, f (flip x A) ≠ f x
  · obtain ⟨A, hA, ha⟩ := h
    obtain ⟨D, hD, hd, hn⟩ := ih A hA ha
    exact ⟨D, fun _ hi => hA.1 (hD hi), hd, hn⟩
  · refine ⟨B, fun _ hi => hi, hb, ?_⟩
    calc
      B.card ≤ sensitivityAt f (flip x B) := by
        apply Finset.card_le_card
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have he : flip (flip x B) {i} = flip x (B.erase i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [flip, hi]
          · simp [flip, hj]
        have hv : f (flip x (B.erase i)) = f x := by
          by_contra hv
          exact h ⟨_, Finset.erase_ssubset hi, hv⟩
        rw [he, hv]
        exact Ne.symm hb
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

noncomputable def wire {I J : Type} (x : I → Bool) (U : Finset I)
    (e : ↥U ↪ J) (y : J → Bool) : I → Bool :=
  fun i => if hi : i ∈ U then (if y (e ⟨i, hi⟩) then !(x i) else x i) else x i

theorem wire_hit {I J : Type} (x : I → Bool) (U : Finset I)
    (e : ↥U ↪ J) (y : J → Bool) (k : ↥U) :
    wire x U e (flip y {e k}) = flip (wire x U e y) {k.val} := by
  classical
  funext i
  by_cases hu : i ∈ U
  · by_cases hi : i = k.val
    · subst i
      cases h : y (e k) <;> simp [wire, flip, k.property, h]
    · have he : e ⟨i, hu⟩ ≠ e k := fun hh => hi (congrArg Subtype.val (e.injective hh))
      simp [wire, flip, hu, he, hi]
  · have hi : i ≠ k.val := by rintro rfl; exact hu k.property
    simp [wire, flip, hu, hi]

theorem wire_miss {I J : Type} (x : I → Bool) (U : Finset I)
    (e : ↥U ↪ J) (y : J → Bool) (q : J) (hq : ¬ ∃ k, e k = q) :
    wire x U e (flip y {q}) = wire x U e y := by
  classical
  funext i
  by_cases hi : i ∈ U
  · have he : e ⟨i, hi⟩ ≠ q := fun hh => hq ⟨_, hh⟩
    simp [wire, hi, flip, he]
  · simp [wire, hi]

theorem wire_sensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (c : Bool → Bool) (x : I → Bool)
    (U : Finset I) (e : ↥U ↪ J) :
    sensitivity (fun y => c (f (wire x U e y))) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro y _
  let good := (Finset.univ : Finset ↥U).filter fun k =>
    f (flip (wire x U e y) {k.val}) ≠ f (wire x U e y)
  calc
    sensitivityAt (fun z => c (f (wire x U e z))) y ≤ (good.map e).card := by
      apply Finset.card_le_card
      intro q hq
      have hbad : c (f (wire x U e (flip y {q}))) ≠ c (f (wire x U e y)) :=
        (Finset.mem_filter.mp hq).2
      by_cases he : ∃ k, e k = q
      · obtain ⟨k, rfl⟩ := he
        refine Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [wire_hit] at hbad
        exact fun hh => hbad (congrArg c hh)
      · exact False.elim (hbad (by rw [wire_miss x U e y q he]))
    _ = (good.map (Function.Embedding.subtype (fun i => i ∈ U))).card := by simp
    _ ≤ sensitivityAt f (wire x U e y) := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

def row {m d : ℕ} (a : Fin m) : Finset (Fin m × Fin d) :=
  Finset.univ.filter fun q => q.1 = a

def feasible (d m : ℕ) : Prop :=
  ∃ g : (Fin m × Fin d → Bool) → Bool, sensitivity g ≤ d ∧
    g (fun _ => false) = false ∧
    ∀ a, g (flip (fun _ => false) (row a)) = true

theorem pad {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    {d m : ℕ} (hs : sensitivity f ≤ d) (B : Fin m → Finset I)
    (hd : Pairwise fun a b => Disjoint (B a) (B b))
    (hsmall : ∀ a, (B a).card ≤ d) (hb : ∀ a, f (flip x (B a)) ≠ f x) :
    feasible d m := by
  classical
  let U := Finset.univ.biUnion B
  have hmem (k : ↥U) : ∃ a, k.val ∈ B a := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp k.property
    exact ⟨a, ha⟩
  let owner (k : ↥U) := Classical.choose (hmem k)
  have ho (k : ↥U) : k.val ∈ B (owner k) := Classical.choose_spec (hmem k)
  have howner (k : ↥U) (a : Fin m) : owner k = a ↔ k.val ∈ B a := by
    constructor
    · rintro rfl
      exact ho k
    · intro ha
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) (ho k) ha
  let slot (a : Fin m) (k : ↥(B a)) : Fin d :=
    Fin.castLE (by simpa using hsmall a) (Fintype.equivFin ↥(B a) k)
  have hslot (a : Fin m) : Function.Injective (slot a) := by
    intro p q hp
    apply (Fintype.equivFin ↥(B a)).injective
    apply Fin.ext
    exact congrArg (fun j : Fin d => j.val) hp
  have aux {a b : Fin m} {i j : I} (hi : i ∈ B a) (hj : j ∈ B b)
      (hab : a = b) (hc : slot a ⟨i, hi⟩ = slot b ⟨j, hj⟩) : i = j := by
    subst b
    exact congrArg Subtype.val (hslot a hc)
  let e : ↥U ↪ Fin m × Fin d :=
    ⟨fun k => (owner k, slot (owner k) ⟨k.val, ho k⟩),
     fun u v h => Subtype.ext (aux (ho u) (ho v) (congrArg Prod.fst h) (congrArg Prod.snd h))⟩
  have hz : wire x U e (fun _ => false) = x := by
    funext i
    by_cases hi : i ∈ U <;> simp [wire, hi]
  have hr (a : Fin m) :
      wire x U e (flip (fun _ => false) (row a)) = flip x (B a) := by
    funext i
    by_cases hi : i ∈ U
    · by_cases ha : i ∈ B a
      · have he : (e ⟨i, hi⟩).1 = a := (howner ⟨i, hi⟩ a).2 ha
        simp [wire, hi, flip, row, he, ha]
      · have he : (e ⟨i, hi⟩).1 ≠ a := mt (howner ⟨i, hi⟩ a).1 ha
        simp [wire, hi, flip, row, he, ha]
    · have ha : i ∉ B a := fun hh => hi (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hh⟩)
      simp [wire, hi, flip, ha]
  let c (b : Bool) := decide (b ≠ f x)
  exact ⟨fun y => c (f (wire x U e y)), (wire_sensitivity f c x U e).trans hs,
    by simp [hz, c], fun a => by simp [hr a, c, hb a]⟩

theorem attain {α : Type} [Fintype α] [Nonempty α] (v : α → ℕ) {m : ℕ}
    (h : m ≤ Finset.univ.sup v) : ∃ a, m ≤ v a := by
  by_contra! hn
  have hp := hn (Classical.arbitrary α)
  have hle : Finset.univ.sup v ≤ m - 1 :=
    Finset.sup_le fun a _ => by have := hn a; omega
  omega

theorem finite_test {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {d m : ℕ} (hm : 0 < m) (hs : sensitivity f ≤ d) (hb : m ≤ blockSensitivity f) :
    feasible d m := by
  classical
  obtain ⟨x, hx⟩ := attain (blockSensitivityAt f) hb
  unfold blockSensitivityAt at hx
  obtain ⟨blocks, hblocks⟩ := attain _ hx
  split at hblocks
  next hh =>
    let enum : Fin m ↪ ↥blocks :=
      ⟨fun j => (Fintype.equivFin ↥blocks).symm (Fin.castLE (by simpa using hblocks) j),
       by
        intro a b he
        apply Fin.ext
        exact congrArg (fun k : Fin (Fintype.card ↥blocks) => k.val)
          ((Fintype.equivFin ↥blocks).symm.injective he)⟩
    let D (j : Fin m) : Finset I := (enum j).val
    have hD (j : Fin m) : D j ∈ blocks := (enum j).property
    choose B hsub hsens hsize using fun j => shrink f x (D j) (hh.2 _ (hD j)).2
    refine pad f x hs B ?_ (fun j => (hsize j).trans hs) hsens
    intro a b hab
    have hne : D a ≠ D b := fun he => hab (enum.injective (Subtype.ext he))
    exact Finset.disjoint_left.mpr fun hi hj =>
      Finset.disjoint_left.mp (hh.1 _ (hD a) _ (hD b) hne) (hsub a hi) (hsub b hj)
  next => omega

theorem feasible_witness {d m : ℕ} (h : feasible d m) :
    ∃ g : (Fin m × Fin d → Bool) → Bool, sensitivity g ≤ d ∧ m ≤ blockSensitivity g := by
  classical
  obtain ⟨g, hs, hz, hr⟩ := h
  let z : Fin m × Fin d → Bool := fun _ => false
  have hb (a : Fin m) : g (flip z (row a)) ≠ g z := by
    change g (flip (fun _ => false) (row a)) ≠ g (fun _ => false)
    rw [hr a, hz]
    decide
  have hn (a : Fin m) : (row (d := d) a).Nonempty := by
    by_contra he
    have hem := Finset.not_nonempty_iff_eq_empty.mp he
    have hf : flip z (row a) = z := by funext i; simp [hem, flip]
    exact hb a (congrArg g hf)
  let e : Fin m ↪ Finset (Fin m × Fin d) :=
    ⟨row, by
      intro a b he
      obtain ⟨q, hq⟩ := hn a
      have hq' : q ∈ row b := he ▸ hq
      have ha : q.1 = a := (Finset.mem_filter.mp hq).2
      have hb' : q.1 = b := (Finset.mem_filter.mp hq').2
      exact ha.symm.trans hb'⟩
  let blocks := Finset.univ.map e
  have rep {A : Finset (Fin m × Fin d)} (ha : A ∈ blocks) : ∃ a : Fin m, row a = A := by
    obtain ⟨a, _, he⟩ := Finset.mem_map.mp ha
    exact ⟨a, he⟩
  have hv : (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B.Nonempty ∧ g (flip z B) ≠ g z) := by
    constructor
    · intro A hA B hB hne
      obtain ⟨a, rfl⟩ := rep hA
      obtain ⟨b, rfl⟩ := rep hB
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      have ha : q.1 = a := (Finset.mem_filter.mp hq).2
      have hb' : q.1 = b := (Finset.mem_filter.mp hq').2
      exact hne (congrArg (row (d := d)) (ha.symm.trans hb'))
    · intro B hB
      obtain ⟨a, rfl⟩ := rep hB
      exact ⟨hn a, hb a⟩
  refine ⟨g, hs, le_trans ?_ (Finset.le_sup (f := blockSensitivityAt g) (Finset.mem_univ z))⟩
  unfold blockSensitivityAt
  apply le_trans ?_ (Finset.le_sup (Finset.mem_univ blocks))
  rw [if_pos hv]
  simp [blocks]

namespace Two

set_option maxHeartbeats 0
set_option maxRecDepth 32768

abbrev Q := Fin 4 × Fin 2

structure Octet where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool

def input (v : Octet) (q : Q) : Bool :=
  ![![v.a, v.b], ![v.c, v.d], ![v.e, v.f], ![v.g, v.h]] q.1 q.2

def nbr (v : Octet) (q : Q) : Octet :=
  ![![{v with a := !v.a}, {v with b := !v.b}],
    ![{v with c := !v.c}, {v with d := !v.d}],
    ![{v with e := !v.e}, {v with f := !v.f}],
    ![{v with g := !v.g}, {v with h := !v.h}]] q.1 q.2

def deltas (col : Octet → Bool) (v : Octet) : Octet :=
  ⟨col {v with a := !v.a} != col v, col {v with b := !v.b} != col v,
   col {v with c := !v.c} != col v, col {v with d := !v.d} != col v,
   col {v with e := !v.e} != col v, col {v with f := !v.f} != col v,
   col {v with g := !v.g} != col v, col {v with h := !v.h} != col v⟩

def no3 (one two : Bool) : List Bool → Bool
  | [] => true
  | k :: ks => !(two && k) && no3 (one || k) (two || (one && k)) ks

def ok (v : Octet) : Bool := no3 false false [v.a,v.b,v.c,v.d,v.e,v.f,v.g,v.h]

theorem ok_of_count (v : Octet) :
    (Finset.univ.filter (fun q : Q => input v q = true)).card ≤ 2 → ok v = true := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := v
  revert a b c d e f g h
  decide

theorem delta_at (col : Octet → Bool) (v : Octet) (q : Q) :
    input (deltas col v) q = (col (nbr v q) != col v) := by
  obtain ⟨i,j⟩ := q
  fin_cases i <;> fin_cases j <;> rfl

theorem input_nbr (v : Octet) (q : Q) : input (nbr v q) = flip (input v) {q} := by
  funext p
  by_cases hp : p = q
  · subst p
    simp only [flip, Finset.mem_singleton, if_pos rfl]
    obtain ⟨i,j⟩ := q
    fin_cases i <;> fin_cases j <;> rfl
  · simp only [flip, Finset.mem_singleton, if_neg hp]
    obtain ⟨i,j⟩ := q
    obtain ⟨k,l⟩ := p
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | rfl | exact False.elim (hp rfl)

theorem local_ok (g : (Q → Bool) → Bool) (hs : sensitivity g ≤ 2) (v : Octet) :
    ok (deltas (fun u => g (input u)) v) = true := by
  apply ok_of_count
  calc
    _ = sensitivityAt g (input v) := by
      unfold sensitivityAt
      apply congrArg Finset.card
      ext q
      simp [delta_at, input_nbr]
    _ ≤ sensitivity g := Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ _)
    _ ≤ 2 := hs

def zero : Octet := ⟨false,false,false,false,false,false,false,false⟩

def pin (a : Fin 4) : Octet :=
  ⟨decide (a = 0), decide (a = 0), decide (a = 1), decide (a = 1),
   decide (a = 2), decide (a = 2), decide (a = 3), decide (a = 3)⟩

theorem input_zero : input zero = fun _ => false := by
  funext q
  obtain ⟨i,j⟩ := q
  fin_cases i <;> fin_cases j <;> rfl

theorem input_pin (a : Fin 4) : input (pin a) = flip (fun _ => false) (row a) := by
  funext q
  have hv : input (pin a) q = decide (q.1 = a) := by
    obtain ⟨i,j⟩ := q
    fin_cases i <;> fin_cases j <;> fin_cases a <;> rfl
  rw [hv]
  by_cases h : q.1 = a <;> simp [flip, row, h]

theorem allBool (p : Bool → Prop) : (∀ b, p b) ↔ p false ∧ p true :=
  ⟨fun h => ⟨h false, h true⟩, fun h b => by cases b; exact h.1; exact h.2⟩

theorem oct_unsat (col : Octet → Bool) (hz : col zero = false)
    (hp : ∀ a, col (pin a) = true) (hh : ∀ v, ok (deltas col v) = true) : False := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  change col ⟨true,true,false,false,false,false,false,false⟩ = true at h0
  change col ⟨false,false,true,true,false,false,false,false⟩ = true at h1
  change col ⟨false,false,false,false,true,true,false,false⟩ = true at h2
  change col ⟨false,false,false,false,false,false,true,true⟩ = true at h3
  change col ⟨false,false,false,false,false,false,false,false⟩ = false at hz
  have h : ∀ a b c d e f g k : Bool, ok (deltas col ⟨a,b,c,d,e,f,g,k⟩) = true :=
    fun _ _ _ _ _ _ _ _ => hh _
  clear hh hp
  simp only [allBool] at h
  simp only [ok, no3, deltas, Bool.not_true, Bool.not_false] at h
  bv_decide (config := { timeout := 120 })

theorem no_four : ¬ feasible 2 4 := by
  rintro ⟨g, hs, hz, hr⟩
  apply oct_unsat (fun v => g (input v))
  · simpa only [input_zero] using hz
  · intro a
    simpa only [input_pin] using hr a
  · exact local_ok g hs

theorem sensitivity_two_bound {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) : blockSensitivity f ≤ 3 := by
  by_contra! hb
  exact no_four (finite_test f (m := 4) (by decide) hs (by omega))

end Two
end FiniteTest



end Problem
