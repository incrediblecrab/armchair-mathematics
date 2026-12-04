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
      by_cases ho : opp x ∈ S i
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
        _ = _ := by simp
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
      _ = _ := by simp
  have hm : (Lᶜ).card * (3 * N) ≤ 8 * W := by
    have e : W = ∑ i ∈ Lᶜ, (S i).card := incidence_sum S Lᶜ
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, 3 * N := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => heavy i (Finset.mem_compl.mp hi)
  have mass : 30 * N ≤ 8 * U + L.card * N := by
    have e : (L.card + (Lᶜ).card) * N = 10 * N := congrArg (fun z : ℕ => z * N) ten
    nlinarith only [e, total, lm, hm]
  have ceiling : U ≤ 3 * N := calc
    U ≤ ∑ _x : X, 3 := Finset.sum_le_sum fun x _ => root x
    _ = _ := by simp [N, Nat.mul_comm]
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
      have e : (∑ _y : X, 3) = 3 * N := by simp [N, Nat.mul_comm]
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
      _ = _ := by simp [N, Nat.mul_comm]
    have b := Nat.mul_le_mul_right N seven
    nlinarith only [b, pos, mass, lm, bound]

end AntipodalSheets

namespace SheetGap

def V : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × V n

noncomputable def tick (p : Prop) : ℕ := if p then 1 else 0

private theorem tick_yes {p : Prop} (hp : p) : tick p = 1 := by simp [tick, hp]

noncomputable def volume : (n : ℕ) → (V n → Prop) → ℕ
  | 0, P => if P () then 1 else 0
  | n+1, P => volume n (fun z => P (false,z)) + volume n (fun z => P (true,z))

noncomputable def hits : (n : ℕ) → V n → (V n → Prop) → ℕ
  | 0, _, _ => 0
  | n+1, x, P => tick (P (!x.1,x.2)) + hits n x.2 (fun z => P (x.1,z))

inductive Box : (n k : ℕ) → (V n → Prop) → Prop
  | base : Box 0 0 (fun _ => True)
  | free {n k : ℕ} {P : V n → Prop} (h : Box n k P) :
      Box (n+1) k (fun x => P x.2)
  | pin {n k : ℕ} {P : V n → Prop} (b : Bool) (h : Box n k P) :
      Box (n+1) (k+1) (fun x => x.1 = b ∧ P x.2)

private theorem hits_none (n : ℕ) (x : V n) : hits n x (fun _ => False) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hits, tick, ih]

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
      simpa [hits, tick, hz] using a hz
    · intro hz
      change ¬ P z at hz
      simpa [hits, tick, hz] using c hz
  | @pin n k P b h ih =>
    rintro ⟨t,z⟩
    by_cases e : t = b
    · subst t
      have nb : (!b) ≠ b := by cases b <;> decide
      constructor
      · intro hx
        have hp : P z := hx.2
        simp [hits, tick, nb, (ih z).1 hp, Nat.add_comm]
      · intro hx
        have hp : ¬ P z := fun q => hx ⟨rfl,q⟩
        simpa [hits, tick, nb] using (ih z).2 hp
    · constructor
      · exact fun hz => (e hz.1).elim
      · intro _
        change tick ((!t) = b ∧ P z) + hits n z (fun y => t = b ∧ P y) ≤ 1
        simp only [e, false_and, hits_none, Nat.add_zero]
        unfold tick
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
    have t : tick (¬ (Q (!b,z) ∧ ¬ P (!b,z))) ≤
        tick (¬ Q (!b,z)) + tick (P (!b,z)) := by
      by_cases h : Q (!b,z) <;> by_cases g : P (!b,z) <;> simp [tick,h,g]
    simp only [hits]
    omega

private theorem other_bit {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 2000000 in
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
      simp only [volume, ite_true, Nat.mul_one, pow_zero, pow_succ]
      omega
  | succ n ih =>
    let S (c : Bool) (y : V n) := P (c,y)
    have cap (c : Bool) (y : V n) (hy : S c y) :
        tick (¬ S (!c) y) + hits n y (fun t => ¬ S c t) ≤ k := cost (c,y) hy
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
          rw [tick_yes hf, (box_edges box y).1 hy] at a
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
            rw [Bool.not_not, tick_yes hy.2] at a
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
          rw [vol c, sumE, pow_succ]
          simp only [Nat.mul_add, sz]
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
        rw [tick_yes (empty z)] at bad
        omega
      | succ k =>
        have small (y : V n) (hy : S b y) : hits n y (fun t => ¬ S b t) ≤ k := by
          have h := cap b y hy
          rw [tick_yes (empty y)] at h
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

def anti : (n : ℕ) → V n → V n
  | 0, _ => ()
  | n+1, x => (!x.1, anti n x.2)

private theorem anti_twice (n : ℕ) (x : V n) : anti n (anti n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => rcases x with ⟨b,z⟩; simp [anti, ih]

private theorem box_shadow {n k : ℕ} {P : V n → Prop} (box : Box n k P) :
    ∀ x, (k = 0 → P x) ∧
      (k = 1 → (P x ∨ P (anti n x)) ∧ (¬P x → 0 < hits n x P)) ∧
      (k = 2 → ¬P x → ¬P (anti n x) → 0 < hits n x P) := by
  induction box with
  | base => simp
  | @free n k P h ih =>
    rintro ⟨b,z⟩
    obtain ⟨z0,z1,z2⟩ := ih z
    refine ⟨z0, fun e => ⟨(z1 e).1, fun hx => ?_⟩, fun e hx ho => ?_⟩
    · have p := (z1 e).2 hx
      change 0 < tick (P z) + hits n z P
      omega
    · have p := z2 e hx ho
      change 0 < tick (P z) + hits n z P
      omega
  | @pin n k P b h ih =>
    rintro ⟨t,z⟩
    obtain ⟨z0,z1,_⟩ := ih z
    refine ⟨fun e => by omega, ?_, ?_⟩
    · intro e
      have zero : k = 0 := by omega
      have p := z0 zero
      have q := (ih (anti n z)).1 zero
      constructor
      · by_cases te : t = b
        · exact Or.inl ⟨te,p⟩
        · have v : (!t) = b := by simpa using congrArg Bool.not (other_bit te)
          exact Or.inr ⟨v,q⟩
      · intro hx
        have ne : t ≠ b := fun he => hx ⟨he,p⟩
        have v : (!t) = b := by simpa using congrArg Bool.not (other_bit ne)
        change 0 < tick ((!t) = b ∧ P z) + _
        rw [tick_yes (And.intro v p)]
        omega
    · intro e hx ho
      have one : k = 1 := by omega
      by_cases te : t = b
      · subst t
        have hp : ¬ P z := fun a => hx ⟨rfl,a⟩
        have nb : (!b) ≠ b := by cases b <;> decide
        simpa [hits, tick, nb] using (z1 one).2 hp
      · have v : (!t) = b := by simpa using congrArg Bool.not (other_bit te)
        have q : ¬ P (anti n z) := fun a => ho ⟨v,a⟩
        have p : P z := (z1 one).1.resolve_right q
        change 0 < tick ((!t) = b ∧ P z) + _
        rw [tick_yes (And.intro v p)]
        omega

instance cubeFintype (n : ℕ) : Fintype (V n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI : Fintype (V n) := ih
    exact inferInstanceAs (Fintype (Bool × V n))

private theorem card_cube (n : ℕ) : Fintype.card (V n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × V n) = 2^(n+1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

private def half {n : ℕ} (b : Bool) : V n ↪ V (n+1) :=
  ⟨fun z => (b,z), fun _ _ e => congrArg Prod.snd e⟩

private theorem card_region (n : ℕ) (P : V n → Prop) :
    (Finset.univ.filter P).card = volume n P := by
  classical
  induction n with
  | zero =>
    by_cases h : P ()
    · have e : Finset.univ.filter P = {()} := by
        ext x
        cases x
        simp [h]
      rw [e]
      simp [volume, h]
    · have e : Finset.univ.filter P = ∅ := by
        ext x
        cases x
        simp [h]
      rw [e]
      simp [volume, h]
  | succ n ih =>
    let U (b : Bool) : Finset (V (n+1)) :=
      ((Finset.univ : Finset (V n)).filter fun z => P (b,z)).map (half b)
    have mem (b t : Bool) (z : V n) : (t,z) ∈ U b ↔ t = b ∧ P (b,z) := by
      simp only [U, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u,hu,e⟩
        change (b,u) = (t,z) at e
        cases e
        exact ⟨rfl,hu⟩
      · rintro ⟨rfl,hz⟩
        exact ⟨z,hz,rfl⟩
    have union_eq : Finset.univ.filter P = U false ∪ U true := by
      ext ⟨b,z⟩
      cases b <;> simp [mem]
    have hd : Disjoint (U false) (U true) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨b,z⟩ hf ht
      exact Bool.false_ne_true (((mem false b z).mp hf).1.symm.trans ((mem true b z).mp ht).1)
    rw [union_eq, Finset.card_union_of_disjoint hd]
    simp only [U, Finset.card_map, ih, volume]

noncomputable def nbrs : (n : ℕ) → V n → Finset (V n)
  | 0, _ => ∅
  | n+1, x => insert (!x.1,x.2) ((nbrs n x.2).map (half x.1))

private theorem card_half {n : ℕ} (b : Bool) (K : Finset (V n)) (P : V (n+1) → Prop) :
    (((K.map (half b)).filter P).card) = (K.filter fun z => P (b,z)).card := by
  classical
  have e : (K.map (half b)).filter P = (K.filter fun z => P (b,z)).map (half b) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,⟨hz,hp⟩,rfl⟩
    · rintro ⟨z,⟨hz,hp⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hp⟩
  rw [e, Finset.card_map]

private theorem neighbors_filter (n : ℕ) (x : V n) (P : V n → Prop) :
    ((nbrs n x).filter P).card = hits n x P := by
  classical
  induction n with
  | zero => simp [nbrs, hits]
  | succ n ih =>
    rcases x with ⟨b,z⟩
    have nm : (!b,z) ∉ (nbrs n z).map (half b) := by
      intro h
      obtain ⟨u,_,e⟩ := Finset.mem_map.mp h
      have bad : b = !b := congrArg Prod.fst e
      cases b <;> contradiction
    have nf : (!b,z) ∉ ((nbrs n z).map (half b)).filter P :=
      fun h => nm (Finset.mem_filter.mp h).1
    by_cases hp : P (!b,z) <;>
      simp [nbrs, Finset.filter_insert, hp, nf, nm, card_half, ih, hits, tick, Nat.add_comm]

private theorem cube_connected (n : ℕ) (U : Finset (V n)) (live : U.Nonempty)
    (closed : ∀ x ∈ U, nbrs n x ⊆ U) : U = Finset.univ := by
  classical
  have cost (x : V n) (hx : x ∈ U) : hits n x (fun y => y ∉ U) ≤ 0 := by
    rw [← neighbors_filter]
    have e : (nbrs n x).filter (fun y => y ∉ U) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hn,hout⟩ := Finset.mem_filter.mp hy
      exact hout (closed x hx hn)
    simp [e]
  rcases density_gap n 0 (fun x => x ∈ U) live cost with h | h
  · exact Finset.eq_univ_iff_forall.mpr fun x => (box_shadow h.2 x).1 rfl
  · have ub : volume n (fun x => x ∈ U) ≤ 2^n := by
      rw [← card_region, ← card_cube]
      exact Finset.card_le_univ _
    have p : 0 < (2:ℕ)^n := by positivity
    simp only [pow_zero, one_mul] at h
    omega

set_option maxHeartbeats 2000000 in
theorem no_ten_live_cube_sheets (n : ℕ) (S : Fin 10 → V n → Prop)
    (T : V n → Fin 10 → Finset (Fin 10))
    (live : ∀ i, ∃ x, S i x)
    (sym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x, (Finset.univ.filter fun i => S i x).card ≤ 3)
    (onCap : ∀ i x, S i x →
      hits n x (fun y => ¬ S i y) + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, ¬ S i x →
      hits n x (S i) + (T x i).card ≤ 3) : False := by
  classical
  letI : Nonempty (V n) := ⟨Classical.choose (live 0)⟩
  let R (i : Fin 10) := Finset.univ.filter (S i)
  let L := Finset.univ.filter fun i => 4 * volume n (S i) = 2^n ∧ Box n 2 (S i)
  have mem (i : Fin 10) (x : V n) : x ∈ R i ↔ S i x := by simp [R]
  have diff (i : Fin 10) (x : V n) :
      (nbrs n x \ R i).card = hits n x (fun y => ¬ S i y) := by
    have e : nbrs n x \ R i = (nbrs n x).filter (fun y => ¬ S i y) := by
      ext y
      simp [R]
    rw [e, neighbors_filter]
  have inter (i : Fin 10) (x : V n) :
      (nbrs n x ∩ R i).card = hits n x (S i) := by
    have e : nbrs n x ∩ R i = (nbrs n x).filter (S i) := by
      ext y
      simp [R]
    rw [e, neighbors_filter]
  apply AntipodalSheets.no_ten_sheets (nbrs n) (anti n) (anti_twice n)
    (cube_connected n) R T L sym
  · intro x
    simpa only [mem] using root x
  · intro i x hx
    rw [diff]
    exact onCap i x ((mem i x).mp hx)
  · intro i x hx
    rw [inter]
    exact offCap i x (fun h => hx ((mem i x).mpr h))
  · intro i hi
    have h : 4 * volume n (S i) = 2^n ∧ Box n 2 (S i) := (Finset.mem_filter.mp hi).2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [R, card_region, card_cube] using h.1
    · intro x hx
      rw [diff, (box_edges h.2 x).1 ((mem i x).mp hx)]
    · intro x hx ho
      apply Finset.card_pos.mp
      rw [inter]
      exact (box_shadow h.2 x).2.2 rfl
        (fun p => hx ((mem i x).mpr p)) (fun p => ho ((mem i _).mpr p))
  · intro i hi
    have cap (x : V n) (hx : S i x) : hits n x (fun y => ¬ S i y) ≤ 2 := by
      have a := onCap i x hx
      omega
    rcases density_gap n 2 (S i) (live i) cap with h | h
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · change 3 * 2^n ≤ 2 * (4 * volume n (S i)) at h
      simp only [R, card_region, card_cube]
      omega

def toggle (B : Finset (Fin 10)) (j : Fin 10) : Finset (Fin 10) :=
  if j ∈ B then B.erase j else insert j B

set_option maxHeartbeats 2000000 in
/-- A rejecting face with ten exterior directions can be extended in at least
one of them if every sensitive star has size at most three. -/
theorem extend_rejecting_face (n : ℕ) (f : V n → Finset (Fin 10) → Bool)
    (base : ∀ x, f x ∅ = false)
    (cap : ∀ x B, hits n x (fun y => f y B ≠ f x B) +
      (Finset.univ.filter fun j => f x (toggle B j) ≠ f x B).card ≤ 3) :
    ∃ i : Fin 10, ∀ x, f x {i} = false := by
  classical
  by_contra! bad
  let S (i : Fin 10) (x : V n) := f x {i} = true
  let T (x : V n) (i : Fin 10) :=
    (Finset.univ.erase i).filter fun j => f x {i,j} = true
  apply no_ten_live_cube_sheets n S T
  · intro i
    obtain ⟨x,hx⟩ := bad i
    exact ⟨x, by cases h : f x {i} <;> simp_all [S]⟩
  · intro x i j
    simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [Finset.pair_comm i j, ne_comm]
  · intro x
    have c := cap x ∅
    have e : (Finset.univ.filter fun j => f x (toggle ∅ j) ≠ f x ∅) =
        Finset.univ.filter (fun j => S j x) := by
      ext j
      simp [S, toggle, base]
    rw [e] at c
    omega
  · intro i x hx
    change f x {i} = true at hx
    have c := cap x {i}
    let M := (Finset.univ.erase i) \ T x i
    have eqM : (Finset.univ.filter fun j => f x (toggle {i} j) ≠ f x {i}) =
        insert i M := by
      ext j
      by_cases e : j = i
      · subst j
        simp [toggle, hx, base]
      · simp [M, T, toggle, e, Ne.symm e, hx, Finset.pair_comm j i]
    have absent : i ∉ M := by simp [M]
    rw [eqM, Finset.card_insert_of_notMem absent, hx] at c
    change hits n x (fun y => ¬ f y {i} = true) + M.card ≤ 2
    omega
  · intro i x hx
    have hf : f x {i} = false := by
      cases e : f x {i} <;> simp_all [S]
    have c := cap x {i}
    have eqT : (Finset.univ.filter fun j => f x (toggle {i} j) ≠ f x {i}) = T x i := by
      ext j
      by_cases e : j = i
      · subst j
        simp [T, toggle, base, hf]
      · simp [T, toggle, e, Ne.symm e, hf, Finset.pair_comm j i]
    rw [eqT, hf] at c
    have ep : (fun y => f y {i} ≠ false) = S i := by
      funext y
      simp [S]
    rwa [ep] at c

end SheetGap
```
