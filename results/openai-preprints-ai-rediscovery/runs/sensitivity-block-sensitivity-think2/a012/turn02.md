```lean
namespace AntipodalSheets

private theorem incidence_sum {X J : Type} [Fintype X] [DecidableEq X]
    (S : J → Finset X) (K : Finset J) :
    (∑ x : X, (K.filter fun i => x ∈ S i).card) = ∑ i ∈ K, (S i).card := by
  classical
  calc
    _ = ∑ x : X, ∑ i ∈ K, (if x ∈ S i then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter] <;> simp
    _ = ∑ i ∈ K, ∑ x : X, (if x ∈ S i then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have e : Finset.univ.filter (fun x : X => x ∈ S i) = S i := by
        ext x
        simp
      rw [← Finset.sum_filter, e] <;> simp

set_option maxHeartbeats 2000000 in
theorem no_ten_sheets {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (nbr : X → Finset X) (opp : X → X) (invol : Function.Involutive opp)
    (connected : ∀ U : Finset X, U.Nonempty →
      (∀ x ∈ U, nbr x ⊆ U) → U = Finset.univ)
    (S : Fin 10 → Finset X) (T : X → Fin 10 → Finset (Fin 10))
    (L : Finset (Fin 10))
    (hsym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x : X, (Finset.univ.filter fun i => x ∈ S i).card ≤ 3)
    (onCap : ∀ i x, x ∈ S i →
      (nbr x \ S i).card + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, x ∉ S i →
      (nbr x ∩ S i).card + (T x i).card ≤ 3)
    (light : ∀ i ∈ L, 4 * (S i).card = Fintype.card X ∧
      (∀ x ∈ S i, 2 ≤ (nbr x \ S i).card) ∧
      (∀ x, x ∉ S i → opp x ∉ S i → (nbr x ∩ S i).Nonempty))
    (heavy : ∀ i ∉ L, 3 * Fintype.card X ≤ 8 * (S i).card) : False := by
  classical
  let A (x : X) := Finset.univ.filter fun i => x ∈ S i
  let G (x : X) := L.filter fun i => x ∈ S i
  let H (x : X) := (Lᶜ).filter fun i => x ∈ S i
  let miss (x : X) (j : Fin 10) := (Finset.univ.erase j) \ T x j
  have partition_card (x : X) : (G x).card + (H x).card = (A x).card := by
    have hd : Disjoint (G x) (H x) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hg hh
      have hc : i ∈ Lᶜ := (Finset.mem_filter.mp hh).1
      exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hg).1
    have hu : G x ∪ H x = A x := by
      ext i
      by_cases h : i ∈ L <;> simp [G, H, A, h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have ten : L.card + (Lᶜ).card = 10 := by
    have hd : Disjoint L Lᶜ := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_compl.mp k) h
    have hu : L ∪ Lᶜ = Finset.univ := by
      ext i
      by_cases h : i ∈ L <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu] <;> decide
  have saturated_cut (x : X) (sat : (A x).card = 3) :
      L.card + (G x).card + (∑ j ∈ H x, (nbr x \ S j).card) ≤
        6 + (G (opp x)).card := by
    have cover : L ⊆ (G x ∪ G (opp x)) ∪ (H x).biUnion (miss x) := by
      intro i hi
      by_cases hx : x ∈ S i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hi, hx⟩))))
      by_cases ho : opp x �� S i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨hi, ho⟩))))
      have hn := Finset.card_pos.mpr ((light i hi).2.2 x hx ho)
      have cap := offCap i x hx
      have few : (T x i).card < (A x).card := by omega
      have find : ∃ j ∈ A x, j ∉ T x i := by
        by_contra! h
        exact (not_le_of_gt few) (Finset.card_le_card (show A x ⊆ T x i from h))
      obtain ⟨j, hj, hjm⟩ := find
      have hjS : x ∈ S j := (Finset.mem_filter.mp hj).2
      have ne : i ≠ j := by
        rintro rfl
        exact hx hjS
      have hm : i ∈ miss x j := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, fun h => hjm ((hsym x i j).mpr h)⟩
      have hjL : j ∉ L := by
        intro h
        have h₁ := (light j h).2.1 x hjS
        have h₂ : (nbr x \ S j).card + (miss x j).card ≤ 2 := onCap j x hjS
        have h₃ := Finset.card_pos.mpr (show (miss x j).Nonempty from ⟨i, hm⟩)
        omega
      have hjH : j ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjL, hjS⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j, hjH, hm⟩))
    have cover_count : L.card ≤ (G x).card + (G (opp x)).card +
        ∑ j ∈ H x, (miss x j).card := calc
      _ ≤ ((G x ∪ G (opp x)) ∪ (H x).biUnion (miss x)).card := Finset.card_le_card cover
      _ ≤ (G x ∪ G (opp x)).card + ((H x).biUnion (miss x)).card :=
        Finset.card_union_le _ _
      _ ≤ _ := add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    have spare : (∑ j ∈ H x, (nbr x \ S j).card) + (∑ j ∈ H x, (miss x j).card) ≤
        (H x).card * 2 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j ∈ H x, 2 := Finset.sum_le_sum fun j hj =>
          onCap j x (Finset.mem_filter.mp hj).2
        _ = _ := by simp [nsmul_eq_mul]
    have p := partition_card x
    omega
  let N := Fintype.card X
  let U := ∑ x : X, (A x).card
  let V := ∑ x : X, (G x).card
  let W := ∑ x : X, (H x).card
  have pos : 0 < N := Fintype.card_pos
  have total : V + W = U := by
    change (∑ x : X, (G x).card) + (∑ x : X, (H x).card) = ∑ x : X, (A x).card
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => partition_card x
  have lm : 4 * V = L.card * N := by
    have e : V = ∑ i ∈ L, (S i).card := incidence_sum S L
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ L, N := Finset.sum_congr rfl fun i hi => (light i hi).1
      _ = _ := by simp [nsmul_eq_mul]
  have hm : (Lᶜ).card * (3 * N) ≤ 8 * W := by
    have e : W = ∑ i ∈ Lᶜ, (S i).card := incidence_sum S Lᶜ
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, 3 * N := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => heavy i (Finset.mem_compl.mp hi)
  have mass : 30 * N ≤ 8 * U + L.card * N := by
    have e : (L.card + (Lᶜ).card) * N = 10 * N := congrArg (fun z : ℕ => z * N) ten
    nlinarith only [e, total, lm, hm]
  have ceiling : U ≤ 3 * N := calc
    U ≤ ∑ _x : X, 3 := Finset.sum_le_sum fun x _ => root x
    _ = _ := by simp [N, nsmul_eq_mul, Nat.mul_comm]
  by_cases low : L.card ≤ 6
  · have six : L.card = 6 := by
      by_contra ne
      have five : L.card ≤ 5 := by omega
      have b := Nat.mul_le_mul_right N five
      nlinarith only [b, pos, mass, ceiling]
    have allMass : U = 3 * N := by
      rw [six] at mass
      omega
    have sat (x : X) : (A x).card = 3 := by
      by_contra h
      have lt : (A x).card < 3 := lt_of_le_of_ne (root x) h
      have bad : U < ∑ _y : X, 3 := Finset.sum_lt_sum
        (fun y _ => (show (A y).card ≤ 3 from root y)) ⟨x, Finset.mem_univ _, lt⟩
      have e : (∑ _y : X, 3) = 3 * N := by simp [N, nsmul_eq_mul, Nat.mul_comm]
      omega
    have zero (x : X) : (∑ j ∈ H x, (nbr x \ S j).card) = 0 := by
      have a := saturated_cut x (sat x)
      have b := saturated_cut (opp x) (sat (opp x))
      rw [invol x] at b
      omega
    have full (i : Fin 10) (hi : i ∉ L) : S i = Finset.univ := by
      apply connected
      · apply Finset.card_pos.mp
        have b : 3 * N ≤ 8 * (S i).card := heavy i hi
        omega
      · intro x hx y hy
        by_contra out
        have p := Finset.card_pos.mpr
          (show (nbr x \ S i).Nonempty from ⟨y, Finset.mem_sdiff.mpr ⟨hy, out⟩⟩)
        have mem : i ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi, hx⟩
        have b := Finset.single_le_sum (fun j _ => Nat.zero_le ((nbr x \ S j).card)) mem
        have z := zero x
        omega
    let x := Classical.choice (inferInstance : Nonempty X)
    have sub : Lᶜ ⊆ A x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [full i (Finset.mem_compl.mp hi)]⟩
    have b := Finset.card_le_card sub
    have r := sat x
    omega
  · have seven : 7 ≤ L.card := by omega
    have lc (x : X) : (G x).card ≤ 2 := by
      by_contra! bad
      have p := partition_card x
      have r : (A x).card ≤ 3 := root x
      have e : (A x).card = 3 := by omega
      have cut := saturated_cut x e
      have p' := partition_card (opp x)
      have r' : (A (opp x)).card ≤ 3 := root _
      omega
    have point (x : X) : (A x).card + (G x).card ≤ 4 := by
      by_cases e : (A x).card = 3
      · have cut := saturated_cut x e
        have b := lc (opp x)
        omega
      · have a : (A x).card ≤ 3 := root x
        have b := lc x
        omega
    have bound : U + V ≤ 4 * N := calc
      U + V = ∑ x : X, ((A x).card + (G x).card) := by
        simp only [U, V, Finset.sum_add_distrib]
      _ ≤ ∑ _x : X, 4 := Finset.sum_le_sum fun x _ => point x
      _ = _ := by simp [N, nsmul_eq_mul, Nat.mul_comm]
    have b := Nat.mul_le_mul_right N seven
    nlinarith only [b, pos, mass, lm, bound]

end AntipodalSheets

namespace SheetGap

def V : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × V n

noncomputable def volume : (n : ℕ) → (V n → Prop) → ℕ
  | 0, P => if P () then 1 else 0
  | n+1, P => volume n (fun z => P (false,z)) + volume n (fun z => P (true,z))

noncomputable def hits : (n : ℕ) → V n → (V n → Prop) → ℕ
  | 0, _, _ => 0
  | n+1, x, P => (if P (!x.1,x.2) then 1 else 0) + hits n x.2 (fun z => P (x.1,z))

inductive Box : (n k : ℕ) → (V n → Prop) → Prop
  | base : Box 0 0 (fun _ => True)
  | free {n k : ℕ} {P : V n → Prop} (h : Box n k P) :
      Box (n+1) k (fun x => P x.2)
  | pin {n k : ℕ} {P : V n → Prop} (b : Bool) (h : Box n k P) :
      Box (n+1) (k+1) (fun x => x.1 = b ∧ P x.2)

private theorem hits_none (n : ℕ) (x : V n) : hits n x (fun _ => False) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hits, ih]

private theorem volume_none (n : ℕ) : volume n (fun _ => False) = 0 := by
  induction n with
  | zero => simp [volume]
  | succ n ih => simp [volume, ih]

theorem box_edges {n k : ℕ} {P : V n → Prop} (box : Box n k P) :
    ∀ x, (P x → hits n x (fun y => ¬ P y) = k) ∧ (¬ P x → hits n x P ≤ 1) := by
  induction box with
  | base => simp [hits]
  | @free n k P h ih =>
    rintro ⟨b,z⟩
    obtain ⟨a,c⟩ := ih z
    constructor
    · intro hz
      change P z at hz
      simpa [hits, hz] using a hz
    · intro hz
      change ¬ P z at hz
      simpa [hits, hz] using c hz
  | @pin n k P b h ih =>
    rintro ⟨t,z⟩
    by_cases e : t = b
    · subst t
      have nb : (!b) ≠ b := by cases b <;> decide
      constructor
      · intro hx
        have hp : P z := hx.2
        simp [hits, nb, (ih z).1 hp, Nat.add_comm]
      · intro hx
        have hp : ¬ P z := fun q => hx ⟨rfl,q⟩
        simpa [hits, nb] using (ih z).2 hp
    · constructor
      · exact fun hz => (e hz.1).elim
      · intro _
        change (if (!t) = b ∧ P z then 1 else 0) +
          hits n z (fun y => t = b ∧ P y) ≤ 1
        simp only [e, false_and, hits_none, Nat.add_zero]
        split <;> decide

private theorem volume_diff (n : ℕ) (P Q : V n → Prop) (sub : ∀ x, P x → Q x) :
    volume n Q = volume n P + volume n (fun y => Q y ∧ ¬ P y) := by
  induction n with
  | zero =>
    have h := sub ()
    by_cases a : P () <;> by_cases b : Q () <;> simp_all [volume]
  | succ n ih =>
    have a := ih (fun z => P (false,z)) (fun z => Q (false,z)) (fun z => sub (false,z))
    have b := ih (fun z => P (true,z)) (fun z => Q (true,z)) (fun z => sub (true,z))
    simp only [volume]
    omega

private theorem hits_diff (n : ℕ) (x : V n) (P Q : V n → Prop) :
    hits n x (fun y => ¬ (Q y ∧ ¬ P y)) ≤ hits n x (fun y => ¬ Q y) + hits n x P := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rcases x with ⟨b,z⟩
    have a := ih z (fun y => P (b,y)) (fun y => Q (b,y))
    have t : (if ¬ (Q (!b,z) ∧ ¬ P (!b,z)) then 1 else 0 : ℕ) ≤
        (if ¬ Q (!b,z) then 1 else 0) + (if P (!b,z) then 1 else 0) := by
      by_cases h : Q (!b,z) <;> by_cases g : P (!b,z) <;> simp [h,g]
    simp only [hits, Prod.fst, Prod.snd]
    omega

private theorem other_bit {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 2000000 in
/-- With at most `k` outgoing edges at each occupied vertex, either the
occupied set is a codimension-`k` face, or its density is at least
`3 / 2^(k+1)`. -/
theorem density_gap (n k : ℕ) (P : V n → Prop) (live : ∃ x, P x)
    (cost : ∀ x, P x → hits n x (fun y => ¬ P y) ≤ k) :
    (2^k * volume n P = 2^n ∧ Box n k P) ∨
      3 * 2^n ≤ 2 * (2^k * volume n P) := by
  classical
  induction n generalizing k with
  | zero =>
    have allP : ∀ y : V 0, P y := by
      obtain ⟨x,hx⟩ := live
      intro y
      have e : y = x := Subsingleton.elim (α := Unit) y x
      simpa [e] using hx
    have eqP : P = (fun _ => True) := funext fun y => propext (iff_true_intro (allP y))
    subst P
    cases k with
    | zero => exact Or.inl ⟨by simp [volume], Box.base⟩
    | succ k =>
      right
      have h : 0 < (2:ℕ)^k := by positivity
      simp only [volume, if_true, Nat.mul_one, pow_zero, pow_succ]
      omega
  | succ n ih =>
    let S (c : Bool) (y : V n) := P (c,y)
    have cap (c : Bool) (y : V n) (hy : S c y) :
        (if ¬ S (!c) y then 1 else 0) + hits n y (fun t => ¬ S c t) ≤ k :=
      cost (c,y) hy
    have vol (c : Bool) :
        volume (n+1) P = volume n (S c) + volume n (S (!c)) := by
      cases c <;> simp [volume, S, Nat.add_comm]
    obtain ⟨⟨b,z⟩,hz⟩ := live
    change S b z at hz
    by_cases other : ∃ y, S (!b) y
    · have caps (c : Bool) (y : V n) (hy : S c y) :
          hits n y (fun t => ¬ S c t) ≤ k := by
        have h := cap c y hy
        omega
      have liftLight (c : Bool) (sz : 2^k * volume n (S c) = 2^n)
          (box : Box n k (S c)) :
          (2^k * volume (n+1) P = 2^(n+1) ∧ Box (n+1) k P) ∨
          3 * 2^(n+1) ≤ 2 * (2^k * volume (n+1) P) := by
        have sub (y : V n) (hy : S c y) : S (!c) y := by
          by_contra hf
          have a := cap c y hy
          rw [if_pos hf, (box_edges box y).1 hy] at a
          omega
        by_cases rev : ∀ y, S (!c) y → S c y
        · have eqS : S (!c) = S c := funext fun y => propext ⟨rev y, sub y⟩
          have eqP : P = (fun x : V (n+1) => S c x.2) := by
            funext x
            rcases x with ⟨a,y⟩
            change S a y = S c y
            by_cases h : a = c
            · rw [h]
            · rw [other_bit h, eqS]
          left
          constructor
          · rw [vol c, eqS, Nat.mul_add, sz, pow_succ]
            omega
          · rw [eqP]
            exact Box.free box
        · push_neg at rev
          let E (y : V n) := S (!c) y ∧ ¬ S c y
          have non : ∃ y, E y := rev
          have bound (y : V n) (hy : E y) : hits n y (fun t => ¬ E t) ≤ k := by
            have a := cap (!c) y hy.1
            rw [Bool.not_not, if_pos hy.2] at a
            have g := (box_edges box y).2 hy.2
            have d := hits_diff n y (S c) (S (!c))
            change hits n y (fun t => ¬ E t) ≤ _ at d
            omega
          have lb : 2^n ≤ 2^k * volume n E := by
            rcases ih k E non bound with h | h
            · exact h.1.ge
            · omega
          have sumE : volume n (S (!c)) = volume n (S c) + volume n E :=
            volume_diff n (S c) (S (!c)) sub
          right
          rw [vol c, sumE, Nat.mul_add, Nat.mul_add, sz, pow_succ]
          omega
      rcases ih k (S b) ⟨z,hz⟩ (caps b) with h | h
      · exact liftLight b h.1 h.2
      rcases ih k (S (!b)) other (caps (!b)) with g | g
      · exact liftLight (!b) g.1 g.2
      · right
        rw [vol b, Nat.mul_add, pow_succ]
        omega
    · have empty (y : V n) : ¬ S (!b) y := fun h => other ⟨y,h⟩
      have eqEmpty : S (!b) = (fun _ => False) :=
        funext fun y => propext ⟨empty y, False.elim⟩
      have same : volume (n+1) P = volume n (S b) := by
        rw [vol b, eqEmpty, volume_none, Nat.add_zero]
      cases k with
      | zero =>
        have bad := cap b z hz
        rw [if_pos (empty z)] at bad
        omega
      | succ k =>
        have small (y : V n) (hy : S b y) : hits n y (fun t => ¬ S b t) ≤ k := by
          have h := cap b y hy
          rw [if_pos (empty y)] at h
          omega
        rcases ih k (S b) ⟨z,hz⟩ small with h | h
        · left
          constructor
          · rw [same]
            simp only [pow_succ]
            nlinarith only [h.1]
          · have eqP : P = (fun x : V (n+1) => x.1 = b ∧ S b x.2) := by
              funext x
              rcases x with ⟨a,y⟩
              apply propext
              change S a y ↔ a = b ∧ S b y
              by_cases e : a = b
              · simp [e]
              · exact iff_of_false (other_bit e ▸ empty y) (fun h => e h.1)
            rw [eqP]
            exact Box.pin b h.2
        · right
          rw [same]
          simp only [pow_succ]
          nlinarith only [h]

end SheetGap
```
