```lean
namespace SheetGap

abbrev V : ℕ → Type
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
  | succ n ih =>
    rcases x with ⟨b,z⟩
    change (!(!b), anti n (anti n z)) = (b,z)
    rw [Bool.not_not, ih z]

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

private def agg : (n : ℕ) → (V n → ℕ) → ℕ
  | 0, f => f ()
  | n+1, f => agg n (fun z => f (false,z)) + agg n (fun z => f (true,z))

private theorem agg_const (n c : ℕ) : agg n (fun _ => c) = c * 2^n := by
  induction n with
  | zero => simp [agg]
  | succ n ih => rw [agg, ih, pow_succ, ← Nat.mul_assoc]; omega

private theorem agg_add (n : ℕ) (f g : V n → ℕ) :
    agg n (fun x => f x + g x) = agg n f + agg n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := ih (fun z => f (false,z)) (fun z => g (false,z))
    have b := ih (fun z => f (true,z)) (fun z => g (true,z))
    simp only [agg]
    omega

private theorem agg_le (n : ℕ) (f g : V n → ℕ) (h : ∀ z, f z ≤ g z) :
    agg n f ≤ agg n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact add_le_add (ih _ _ (fun z => h (false,z))) (ih _ _ (fun z => h (true,z)))

private theorem agg_lt (n : ℕ) (f g : V n → ℕ) (h : ∀ z, f z ≤ g z)
    (lt : ∃ z, f z < g z) : agg n f < agg n g := by
  induction n with
  | zero => obtain ⟨⟨⟩,hz⟩ := lt; exact hz
  | succ n ih =>
    obtain ⟨⟨b,z⟩,hz⟩ := lt
    cases b with
    | false =>
      exact add_lt_add_of_lt_of_le (ih _ _ (fun y => h (false,y)) ⟨z,hz⟩)
        (agg_le n _ _ (fun y => h (true,y)))
    | true =>
      exact add_lt_add_of_le_of_lt (agg_le n _ _ (fun y => h (false,y)))
        (ih _ _ (fun y => h (true,y)) ⟨z,hz⟩)

private theorem volume_le (n : ℕ) (P : V n → Prop) : volume n P ≤ 2^n := by
  induction n with
  | zero => by_cases hp : P () <;> simp [volume,hp]
  | succ n ih =>
    have a := ih (fun z => P (false,z))
    have b := ih (fun z => P (true,z))
    rw [volume, pow_succ]
    omega

noncomputable def pick {I : Type} (D : Finset I) (P : I → Prop) : Finset I := D.filter P

private theorem incidence (n : ℕ) (S : Fin 10 → V n → Prop) (K : Finset (Fin 10)) :
    agg n (fun x => (pick K (fun i => S i x)).card) = ∑ i ∈ K, volume n (S i) := by
  classical
  induction n with
  | zero =>
    change (K.filter (fun i => S i ())).card = ∑ i ∈ K, (if S i () then 1 else 0 : ℕ)
    rw [← Finset.sum_filter] <;> simp
  | succ n ih =>
    have a := ih (fun i z => S i (false,z))
    have b := ih (fun i z => S i (true,z))
    simp only [agg, volume, Finset.sum_add_distrib]
    exact congrArg₂ Nat.add a b

set_option maxHeartbeats 2000000 in
theorem no_ten_live_cube_sheets (n : ℕ) (S : Fin 10 → V n → Prop)
    (T : V n → Fin 10 → Finset (Fin 10))
    (live : ∀ i, ∃ x, S i x)
    (sym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x, (pick Finset.univ (fun i => S i x)).card ≤ 3)
    (onCap : ∀ i x, S i x →
      hits n x (fun y => ¬ S i y) + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, ¬ S i x →
      hits n x (S i) + (T x i).card ≤ 3) : False := by
  classical
  let L := pick Finset.univ (fun i => 4 * volume n (S i) = 2^n ∧ Box n 2 (S i))
  have light (i : Fin 10) (hi : i ∈ L) :
      4 * volume n (S i) = 2^n ∧ Box n 2 (S i) := (Finset.mem_filter.mp hi).2
  have heavy (i : Fin 10) (hi : i ∉ L) : 3 * 2^n ≤ 8 * volume n (S i) := by
    have cap (x : V n) (hx : S i x) : hits n x (fun y => ¬ S i y) ≤ 2 := by
      have a := onCap i x hx
      omega
    rcases density_gap n 2 (S i) (live i) cap with h | h
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · change 3 * 2^n ≤ 2 * (4 * volume n (S i)) at h
      omega
  let A (x : V n) := pick Finset.univ (fun i => S i x)
  let G (x : V n) := pick L (fun i => S i x)
  let H (x : V n) := pick Lᶜ (fun i => S i x)
  let miss (x : V n) (j : Fin 10) := (Finset.univ.erase j) \ T x j
  let bd (x : V n) (j : Fin 10) := hits n x (fun y => ¬ S j y)
  have part (x : V n) : (G x).card + (H x).card = (A x).card := by
    have hd : Disjoint (G x) (H x) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hg hh
      have hc : i ∈ Lᶜ := (Finset.mem_filter.mp hh).1
      exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hg).1
    have hu : G x ∪ H x = A x := by
      ext i
      by_cases h : i ∈ L <;> simp [G, H, A, pick, h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have ten : L.card + (Lᶜ).card = 10 := by
    have hd : Disjoint L Lᶜ := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_compl.mp k) h
    have hu : L ∪ Lᶜ = Finset.univ := by ext i; by_cases h : i ∈ L <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu] <;> decide
  have cut (x : V n) (sat : (A x).card = 3) :
      L.card + (G x).card + (∑ j ∈ H x, bd x j) ≤ 6 + (G (anti n x)).card := by
    have cover : L ⊆ (G x ∪ G (anti n x)) ∪ (H x).biUnion (miss x) := by
      intro i hi
      by_cases hx : S i x
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hi, hx⟩))))
      by_cases ho : S i (anti n x)
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨hi, ho⟩))))
      have hn := (box_shadow (light i hi).2 x).2.2 rfl hx ho
      have cap := offCap i x hx
      have few : (T x i).card < (A x).card := by omega
      have find : ∃ j ∈ A x, j ∉ T x i := by
        by_contra! h
        exact (not_le_of_gt few) (Finset.card_le_card (show A x ⊆ T x i from h))
      obtain ⟨j, hj, hjm⟩ := find
      have hjS : S j x := (Finset.mem_filter.mp hj).2
      have ne : i ≠ j := by rintro rfl; exact hx hjS
      have hm : i ∈ miss x j := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, fun h => hjm ((sym x i j).mpr h)⟩
      have hjL : j ∉ L := by
        intro h
        have a : bd x j = 2 := (box_edges (light j h).2 x).1 hjS
        have b : bd x j + (miss x j).card ≤ 2 := onCap j x hjS
        have c := Finset.card_pos.mpr (show (miss x j).Nonempty from ⟨i, hm⟩)
        omega
      have hjH : j ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjL, hjS⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j, hjH, hm⟩))
    have count : L.card ≤ (G x).card + (G (anti n x)).card +
        ∑ j ∈ H x, (miss x j).card := calc
      _ ≤ ((G x ∪ G (anti n x)) ∪ (H x).biUnion (miss x)).card := Finset.card_le_card cover
      _ ≤ (G x ∪ G (anti n x)).card + ((H x).biUnion (miss x)).card :=
        Finset.card_union_le _ _
      _ ≤ _ := add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    have spare : (∑ j ∈ H x, bd x j) + (∑ j ∈ H x, (miss x j).card) ≤
        (H x).card * 2 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j ∈ H x, 2 := Finset.sum_le_sum fun j hj =>
          onCap j x (Finset.mem_filter.mp hj).2
        _ = _ := by simp
    have p := part x
    omega
  let N := 2^n
  let U := agg n (fun x => (A x).card)
  let Vg := agg n (fun x => (G x).card)
  let W := agg n (fun x => (H x).card)
  have pos : 0 < N := by dsimp [N]; positivity
  have total : Vg + W = U := by
    change agg n (fun x => (G x).card) + agg n (fun x => (H x).card) = _
    rw [← agg_add]
    exact congrArg (agg n) (funext part)
  have lm : 4 * Vg = L.card * N := by
    have e : Vg = ∑ i ∈ L, volume n (S i) := incidence n S L
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ L, N := Finset.sum_congr rfl fun i hi => (light i hi).1
      _ = _ := by simp
  have hm : (Lᶜ).card * (3 * N) ≤ 8 * W := by
    have e : W = ∑ i ∈ Lᶜ, volume n (S i) := incidence n S Lᶜ
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, 3 * N := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => heavy i (Finset.mem_compl.mp hi)
  have mass : 30 * N ≤ 8 * U + L.card * N := by
    have e : (L.card + (Lᶜ).card) * N = 10 * N := congrArg (fun z : ℕ => z * N) ten
    nlinarith only [e, total, lm, hm]
  have ceiling : U ≤ 3 * N :=
    (agg_le n (fun x => (A x).card) (fun _ => 3) root).trans_eq (agg_const n 3)
  by_cases low : L.card ≤ 6
  · have six : L.card = 6 := by
      by_contra ne
      have five : L.card ≤ 5 := by omega
      have b := Nat.mul_le_mul_right N five
      nlinarith only [b, pos, mass, ceiling]
    have allMass : U = 3 * N := by rw [six] at mass; omega
    have sat (x : V n) : (A x).card = 3 := by
      by_contra h
      have lt : (A x).card < 3 := lt_of_le_of_ne (root x) h
      have bad : U < 3 * N :=
        (agg_lt n (fun y => (A y).card) (fun _ => 3) root ⟨x,lt⟩).trans_eq (agg_const n 3)
      omega
    have zero (x : V n) : (∑ j ∈ H x, bd x j) = 0 := by
      have a := cut x (sat x)
      have b := cut (anti n x) (sat (anti n x))
      rw [anti_twice n x] at b
      omega
    have full (i : Fin 10) (hi : i ∉ L) : ∀ x, S i x := by
      have zc (x : V n) (hx : S i x) : bd x i ≤ 0 := by
        have mem : i ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi,hx⟩
        have b := Finset.single_le_sum (fun j _ => Nat.zero_le (bd x j)) mem
        have z := zero x
        omega
      rcases density_gap n 0 (S i) (live i) zc with h | h
      · exact fun x => (box_shadow h.2 x).1 rfl
      · have u := volume_le n (S i)
        have p : 0 < (2:ℕ)^n := pos
        simp only [pow_zero, one_mul] at h
        omega
    obtain ⟨x,_⟩ := live 0
    have sub : Lᶜ ⊆ A x := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, full i (Finset.mem_compl.mp hi) x⟩
    have b := Finset.card_le_card sub
    have r := sat x
    omega
  · have seven : 7 ≤ L.card := by omega
    have lc (x : V n) : (G x).card ≤ 2 := by
      by_contra! bad
      have p := part x
      have r : (A x).card ≤ 3 := root x
      have e : (A x).card = 3 := by omega
      have c := cut x e
      have p' := part (anti n x)
      have r' : (A (anti n x)).card ≤ 3 := root _
      omega
    have point (x : V n) : (A x).card + (G x).card ≤ 4 := by
      by_cases e : (A x).card = 3
      · have c := cut x e
        have b := lc (anti n x)
        omega
      · have a : (A x).card ≤ 3 := root x
        have b := lc x
        omega
    have bound : U + Vg ≤ 4 * N := calc
      _ = agg n (fun x => (A x).card + (G x).card) :=
        (agg_add n (fun x => (A x).card) (fun x => (G x).card)).symm
      _ ≤ agg n (fun _ => 4) := agg_le n _ _ point
      _ = _ := agg_const n 4
    have b := Nat.mul_le_mul_right N seven
    nlinarith only [b, pos, mass, lm, bound]

def toggle {I : Type} [DecidableEq I] (B : Finset I) (j : I) : Finset I :=
  if j ∈ B then B.erase j else insert j B

def Budget {I : Type} [DecidableEq I] (n : ℕ) (D : Finset I)
    (f : V n → Finset I → Bool) : Prop :=
  ∀ x B, B ⊆ D → hits n x (fun y => f y B ≠ f x B) +
    (pick D (fun j => f x (toggle B j) ≠ f x B)).card ≤ 3

private theorem count_image {I : Type} (D : Finset I) (e : Fin 10 ↪ I)
    (he : ∀ i, e i ∈ D) (K : Finset (Fin 10)) (q : I → Prop)
    (good : ∀ j ∈ K, q (e j)) : K.card ≤ (pick D q).card := by
  classical
  have sub : K.map e ⊆ pick D q := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨he j, good j hj⟩
  simpa only [Finset.card_map] using Finset.card_le_card sub

set_option maxHeartbeats 2000000 in
theorem extend_rejecting_face {I : Type} [DecidableEq I] (n : ℕ) (D : Finset I)
    (f : V n → Finset I → Bool) (base : ∀ x, f x ∅ = false)
    (cap : Budget n D f) (large : 10 ≤ D.card) :
    ∃ i ∈ D, ∀ x, f x {i} = false := by
  classical
  obtain ⟨K,hKD,hK⟩ := Finset.exists_subset_card_eq large
  let a : Fin 10 ≃ ↥K := Fintype.equivOfCardEq (by simpa using hK.symm)
  let e : Fin 10 ↪ I := ⟨fun j => (a j).val, fun _ _ h => a.injective (Subtype.ext h)⟩
  have he (j : Fin 10) : e j ∈ D := hKD (a j).property
  have row (i : Fin 10) : ({e i} : Finset I) ⊆ D := Finset.singleton_subset_iff.mpr (he i)
  by_contra! bad
  let S (i : Fin 10) (x : V n) := f x {e i} = true
  let T (x : V n) (i : Fin 10) :=
    pick (Finset.univ.erase i) (fun j => f x {e i,e j} = true)
  apply no_ten_live_cube_sheets n S T
  · intro i
    obtain ⟨x,hx⟩ := bad (e i) (he i)
    exact ⟨x, by cases h : f x {e i} <;> simp_all [S]⟩
  · intro x i j
    simp only [T, pick, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [Finset.pair_comm (e i) (e j), ne_comm]
  · intro x
    let C := pick Finset.univ (fun i => S i x)
    have z := cap x ∅ (Finset.empty_subset _)
    have le := count_image D e he C (fun j => f x (toggle ∅ j) ≠ f x ∅) (by
      intro j hj
      have h : f x {e j} = true := (Finset.mem_filter.mp hj).2
      simp [toggle, base, h])
    change C.card ≤ 3
    exact le.trans ((Nat.le_add_left _ _).trans z)
  · intro i x hx
    change f x {e i} = true at hx
    let M := (Finset.univ.erase i) \ T x i
    have absent : i ∉ M := by simp [M]
    let q (j : I) := f x (toggle {e i} j) ≠ f x {e i}
    have le := count_image D e he (insert i M) q (by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j; simp [q,toggle,hx,base]
      · obtain ⟨her,ht⟩ := Finset.mem_sdiff.mp h
        have ne : j ≠ i := (Finset.mem_erase.mp her).1
        have en : e j ≠ e i := fun eq => ne (e.injective eq)
        have hp : ¬ f x {e i,e j} = true := fun p => ht (Finset.mem_filter.mpr ⟨her,p⟩)
        simpa only [q, toggle, Finset.mem_singleton, en, if_false, hx,
          Finset.pair_comm (e j) (e i)] using hp)
    rw [Finset.card_insert_of_notMem absent] at le
    have c := cap x {e i} (row i)
    change hits n x (fun y => f y {e i} ≠ f x {e i}) + (pick D q).card ≤ 3 at c
    rw [hx] at c
    change hits n x (fun y => f y {e i} ≠ true) + M.card ≤ 2
    omega
  · intro i x hx
    have hf : f x {e i} = false := by cases h : f x {e i} <;> simp_all [S]
    let q (j : I) := f x (toggle {e i} j) ≠ f x {e i}
    have le := count_image D e he (T x i) q (by
      intro j hj
      obtain ⟨her,hp⟩ := Finset.mem_filter.mp hj
      have ne : j ≠ i := (Finset.mem_erase.mp her).1
      have en : e j ≠ e i := fun eq => ne (e.injective eq)
      simp [q, toggle, en, hf, Finset.pair_comm (e j) (e i), hp])
    have c := cap x {e i} (row i)
    change hits n x (fun y => f y {e i} ≠ f x {e i}) + (pick D q).card ≤ 3 at c
    have eq : (fun y => f y {e i} ≠ f x {e i}) = S i := by
      funext y
      simp [S,hf]
    rw [eq] at c
    exact (Nat.add_le_add_left le _).trans c

private def grow {I : Type} [DecidableEq I] (i : I) : Bool → Finset I → Finset I
  | false, B => B
  | true, B => insert i B

private theorem grow_self {I : Type} [DecidableEq I] (i : I) (b : Bool) (B : Finset I)
    (hi : i ∉ B) : grow i (!b) B = toggle (grow i b B) i := by
  cases b <;> simp [grow,toggle,hi]

private theorem grow_other {I : Type} [DecidableEq I] (i j : I) (b : Bool) (B : Finset I)
    (ne : j ≠ i) : grow i b (toggle B j) = toggle (grow i b B) j := by
  cases b with
  | false => rfl
  | true =>
    change insert i (toggle B j) = toggle (insert i B) j
    ext k
    by_cases hj : j ∈ B <;> by_cases hk : k = i <;> by_cases hkj : k = j <;>
      simp_all [toggle]

private theorem pick_insert {I : Type} [DecidableEq I] (i : I) (E : Finset I)
    (hi : i ∉ E) (q : I → Prop) :
    (pick (insert i E) q).card = tick (q i) + (pick E q).card := by
  classical
  have hn : i ∉ pick E q := fun h => hi (Finset.mem_filter.mp h).1
  by_cases h : q i
  · have eq : pick (insert i E) q = insert i (pick E q) := by
      ext j
      by_cases e : j = i <;> simp [pick,e,h]
    rw [eq, Finset.card_insert_of_notMem hn, tick_yes h, Nat.add_comm]
  · have eq : pick (insert i E) q = pick E q := by
      ext j
      by_cases e : j = i <;> simp [pick,e,h]
    simp [eq,tick,h]

private theorem easy_cover {I : Type} (n : ℕ) (D : Finset I) (f : V n → Finset I → Bool)
    (base : ∀ z, f z ∅ = false) (small : D.card ≤ 9) :
    ∃ H ⊆ D, H.card ≤ 9 ∧ ∀ x B, B ⊆ D → Disjoint B H → f x B = false := by
  refine ⟨D, Finset.Subset.rfl, small, ?_⟩
  intro x B sub dis
  have eq : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun j hj => Finset.disjoint_left.mp dis hj (sub hj))
  simpa only [eq] using base x

set_option maxHeartbeats 2000000 in
private theorem face_cover {I : Type} [DecidableEq I] (m : ℕ) :
    ∀ (n : ℕ) (D : Finset I) (f : V n → Finset I → Bool), D.card ≤ m →
      (∀ z, f z ∅ = false) → Budget n D f →
      ∃ H ⊆ D, H.card ≤ 9 ∧ ∀ x B, B ⊆ D → Disjoint B H → f x B = false := by
  induction m with
  | zero =>
    intro n D f size base _
    exact easy_cover n D f base (by omega)
  | succ m ih =>
    intro n D f size base cap
    by_cases small : D.card ≤ 9
    · exact easy_cover n D f base small
    obtain ⟨i,hi,extension⟩ := extend_rejecting_face n D f base cap (by omega)
    let E := D.erase i
    have ni : i ∉ E := Finset.notMem_erase i D
    have ins : insert i E = D := Finset.insert_erase hi
    let g (u : V (n+1)) (B : Finset I) := f u.2 (grow i u.1 B)
    have gb (u : V (n+1)) : g u ∅ = false := by
      rcases u with ⟨b,z⟩
      cases b with
      | false => exact base z
      | true => simpa [g,grow] using extension z
    have gc : Budget (n+1) E g := by
      rintro ⟨b,z⟩ B sub
      let C := grow i b B
      let q (j : I) := f z (toggle C j) ≠ f z C
      let p (j : I) := g (b,z) (toggle B j) ≠ g (b,z) B
      have bi : i ∉ B := fun h => ni (sub h)
      have subC : C ⊆ D := by
        have sub' : B ⊆ D := sub.trans (Finset.erase_subset _ _)
        cases b with
        | false => exact sub'
        | true => exact Finset.insert_subset hi sub'
      have eq : pick E q = pick E p := by
        ext j
        by_cases hj : j ∈ E
        · have ne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [pick, Finset.mem_filter, hj, true_and, p, q, g, C, grow_other i j b B ne]
        · simp [pick,hj]
      have full : (pick D q).card = tick (q i) + (pick E p).card := calc
        _ = (pick (insert i E) q).card := congrArg (fun W => (pick W q).card) ins.symm
        _ = _ := by rw [pick_insert i E ni q, eq]
      have tEq : tick (f z (grow i (!b) B) ≠ f z C) = tick (q i) :=
        congrArg (fun A => tick (f z A ≠ f z C)) (grow_self i b B bi)
      have c : hits n z (fun y => f y C ≠ f z C) + (pick D q).card ≤ 3 := cap z C subC
      rw [full] at c
      change tick (f z (grow i (!b) B) ≠ f z C) +
        hits n z (fun y => f y C ≠ f z C) + (pick E p).card ≤ 3
      rw [tEq]
      omega
    have sm : E.card ≤ m := by
      have e : E.card = D.card - 1 := Finset.card_erase_of_mem hi
      omega
    obtain ⟨H,hHE,hs,hgood⟩ := ih (n+1) E g sm gb gc
    refine ⟨H,hHE.trans (Finset.erase_subset _ _),hs,?_⟩
    intro x B sub dis
    have sB : B.erase i ⊆ E := by
      intro j hj
      obtain ⟨ne,hb⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨ne,sub hb⟩
    have dB : Disjoint (B.erase i) H := dis.mono_left (Finset.erase_subset _ _)
    by_cases bi : i ∈ B
    · have h := hgood (true,x) (B.erase i) sB dB
      change f x (insert i (B.erase i)) = false at h
      rwa [Finset.insert_erase bi] at h
    · have h := hgood (false,x) (B.erase i) sB dB
      change f x (B.erase i) = false at h
      rwa [Finset.erase_eq_of_notMem bi] at h

private theorem flip_toggle {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I) (i : I) :
    flip x (toggle B i) = flip (flip x B) {i} := by
  classical
  funext j
  by_cases e : j = i
  · subst j
    by_cases hi : i ∈ B <;> simp [flip,toggle,hi]
  · by_cases hi : i ∈ B <;> simp [flip,toggle,hi,e]

set_option maxHeartbeats 2000000 in
theorem sensitivity_three_certificate {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 3) (x : I → Bool) :
    ∃ H : Finset I, H.card ≤ 9 ∧ ∀ B : Finset I, Disjoint B H → f (flip x B) = f x := by
  classical
  let g (_ : V 0) (B : Finset I) := decide (f (flip x B) ≠ f x)
  have base (u : V 0) : g u ∅ = false := by
    have e : flip x ∅ = x := by funext j; simp [flip]
    simp [g,e]
  have cap : Budget 0 Finset.univ g := by
    intro u B _
    let K := pick Finset.univ (fun j => g u (toggle B j) ≠ g u B)
    have sub : K ⊆ Finset.univ.filter (fun j => f (flip (flip x B) {j}) ≠ f (flip x B)) := by
      intro j hj
      have ne : g u (toggle B j) ≠ g u B := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ne ?_⟩
      simp only [g,flip_toggle,h]
    change 0 + K.card ≤ 3
    rw [Nat.zero_add]
    calc
      K.card ≤ sensitivityAt f (flip x B) := Finset.card_le_card sub
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
      _ ≤ 3 := hs
  obtain ⟨H,_,size,good⟩ := face_cover (Finset.univ : Finset I).card 0
    Finset.univ g le_rfl base cap
  refine ⟨H,size,?_⟩
  intro B dis
  have h := good () B (Finset.subset_univ _) dis
  simpa [g] using h

end SheetGap
```
