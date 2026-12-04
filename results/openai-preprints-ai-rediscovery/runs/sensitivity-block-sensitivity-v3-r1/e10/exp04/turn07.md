```lean
namespace IncidenceBudget

def mark (c z : Bool) : ℝ := if z = c then 1 else 0

noncomputable def mass {G I : Type} [Fintype G]
    (c : Bool) (f : (I → Bool) → Bool) (X : G → I → Bool) : ℝ :=
  ∑ g, mark c (f (X g))

noncomputable def density {G I : Type} [Fintype G]
    (c : Bool) (f : (I → Bool) → Bool) (X : G → I → Bool) : ℝ :=
  mass c f X / (Fintype.card G : ℝ)

theorem mass_row {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (c : Bool) (k : ℕ) (hs : sensitivity f ≤ k)
    (X : G → I → Bool) (T : J → G → I → Bool)
    (d : G → J → I) (tr : J → Equiv.Perm G)
    (inj : ∀ g, Function.Injective (d g))
    (step : ∀ g j, flip (X g) {d g j} = T j (tr j g)) :
    ∑ j, (mass c f (T j) - mass c f X) ≤
      (k : ℝ) * ((Fintype.card G : ℝ) - mass c f X) := by
  classical
  have point (g : G) :
      ∑ j, (mark c (f (flip (X g) {d g j})) - mark c (f (X g))) ≤
        (k : ℝ) * (1 - mark c (f (X g))) := by
    by_cases h : f (X g) = c
    · simp only [show mark c (f (X g)) = 1 from if_pos h, sub_self, mul_zero]
      apply Finset.sum_nonpos
      intro j _
      apply sub_nonpos.mpr
      unfold mark
      split <;> norm_num
    · let U := Finset.univ.filter fun j => f (flip (X g) {d g j}) = c
      have sub : U.image (d g) ⊆ Finset.univ.filter
          (fun i => f (flip (X g) {i}) ≠ f (X g)) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hc : f (flip (X g) {d g j}) = c := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => h (e.symm.trans hc)⟩
      have bound : U.card ≤ k := calc
        U.card = (U.image (d g)).card := (Finset.card_image_of_injective _ (inj g)).symm
        _ ≤ sensitivityAt f (X g) := Finset.card_le_card sub
        _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
        _ ≤ k := hs
      have hsum : ∑ j, mark c (f (flip (X g) {d g j})) = (U.card : ℝ) := by
        rw [show (U.card : ℝ) = ∑ _j ∈ U, (1 : ℝ) by simp]
        simp only [U, Finset.sum_filter, mark]
      simp only [show mark c (f (X g)) = 0 from if_neg h, sub_zero, mul_one, hsum]
      exact_mod_cast bound
  have marginal (j : J) :
      ∑ g, mark c (f (flip (X g) {d g j})) = ∑ g, mark c (f (T j g)) := by
    calc
      _ = ∑ g, mark c (f (T j (tr j g))) := by simp only [step]
      _ = _ := Equiv.sum_comp (tr j) (fun g => mark c (f (T j g)))
  calc
    _ = ∑ j, ∑ g, (mark c (f (flip (X g) {d g j})) - mark c (f (X g))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_sub_distrib, marginal]
      rfl
    _ = ∑ g, ∑ j, (mark c (f (flip (X g) {d g j})) - mark c (f (X g))) :=
      Finset.sum_comm
    _ ≤ ∑ g, (k : ℝ) * (1 - mark c (f (X g))) :=
      Finset.sum_le_sum fun g _ => point g
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp [mass]

theorem density_row {G I J : Type} [Fintype G] [Nonempty G] [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (c : Bool) (k : ℕ) (hs : sensitivity f ≤ k)
    (X : G → I → Bool) (T : J → G → I → Bool)
    (d : G → J → I) (tr : J → Equiv.Perm G)
    (inj : ∀ g, Function.Injective (d g))
    (step : ∀ g j, flip (X g) {d g j} = T j (tr j g)) :
    ∑ j, (density c f (T j) - density c f X) ≤ (k : ℝ) * (1 - density c f X) := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold density
  simp_rw [← sub_div]
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ _ := mass_row f c k hs X T d tr inj step
    _ = _ := by field_simp [ne_of_gt hc] <;> ring

def TwoBatch {G I : Type} (m n : ℕ) (X A B : G → I → Bool) : Prop :=
  ∃ (d : G → (Fin m ⊕ Fin n) → I) (tr : (Fin m ⊕ Fin n) → Equiv.Perm G),
    (∀ g, Function.Injective (d g)) ∧ ∀ g j,
      flip (X g) {d g j} =
        (Sum.elim (fun _ : Fin m => A) (fun _ : Fin n => B) j) (tr j g)

theorem two_row {G I : Type} [Fintype G] [Nonempty G] [Fintype I]
    {m n : ℕ} {X A B : G → I → Bool} (b : TwoBatch m n X A B)
    (f : (I → Bool) → Bool) (c : Bool) (k : ℕ) (hs : sensitivity f ≤ k) :
    (m : ℝ) * (density c f A - density c f X) +
      (n : ℝ) * (density c f B - density c f X) ≤ (k : ℝ) * (1 - density c f X) := by
  obtain ⟨d, tr, inj, step⟩ := b
  have h := density_row f c k hs X (Sum.elim (fun _ : Fin m => A) (fun _ : Fin n => B))
    d tr inj step
  simp [Fintype.sum_sum_type, nsmul_eq_mul] at h
  linarith only [h]

theorem density_false {G I : Type} [Fintype G] [Nonempty G]
    (f : (I → Bool) → Bool) (X : G → I → Bool) :
    density false f X = 1 - density true f X := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : mass false f X + mass true f X = (Fintype.card G : ℝ) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _g : G, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro g _
        cases e : f (X g) <;> simp [mark]
      _ = _ := by simp
  unfold density
  field_simp [ne_of_gt hc] <;> linarith

theorem seven_frame_contra {G I : Type} [Fintype G] [Nonempty G] [Fintype I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 4)
    (S E SS ES SSS ESS : G → I → Bool)
    (s0 : ∀ g, f (S g) = false) (e1 : ∀ g, f (E g) = true)
    (r₁ : TwoBatch 2 18 S E SS) (r₂ : TwoBatch 2 18 E S ES)
    (r₃ : TwoBatch 4 15 SS ES SSS) (r₄ : TwoBatch 2 15 ES SS ESS)
    (r₅ : TwoBatch 6 0 SSS ESS ESS) : False := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have z : density true f S = 0 := by simp [density, mass, mark, s0]
  have o : density true f E = 1 := by simp [density, mass, mark, e1, ne_of_gt hc]
  have h₁ := two_row r₁ f true 4 hs
  have h₂ := two_row r₂ f false 4 hs
  have h₃ := two_row r₃ f true 4 hs
  have h₄ := two_row r₄ f false 4 hs
  have h₅ := two_row r₅ f true 4 hs
  simp only [density_false] at h₂ h₄
  norm_num [z, o] at h₁ h₂ h₃ h₄ h₅
  linarith only [h₁, h₂, h₃, h₄, h₅]

namespace Cycles

abbrev Atom := Fin 7 × ℤ
abbrev Shape := Finset Atom
abbrev Apart (u v : Atom) : Prop :=
  u.1 ≠ v.1 ∨ (u.2 ≠ v.2 ∧ u.2 ≤ v.2 + 2 ∧ v.2 ≤ u.2 + 2)

def edit (S : Shape) (d : Atom) : Shape :=
  if d ∈ S then S.erase d else insert d S

private theorem flip_edit {I : Type} (x : I → Bool) (S : Shape) (d : Atom)
    (r : Atom → I) (sep : ∀ p ∈ S, p ≠ d → r p ≠ r d) :
    flip (flip x (S.image r)) {r d} = flip x ((edit S d).image r) := by
  classical
  funext k
  by_cases hk : k = r d
  · subst k
    by_cases hd : d ∈ S
    · have hp : r d ∈ S.image r := Finset.mem_image_of_mem r hd
      have hn : r d ∉ (S.erase d).image r := by
        intro bad
        obtain ⟨p,hm,he⟩ := Finset.mem_image.mp bad
        obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hm
        exact sep p hin hne he
      simp [flip, edit, hd, hp, hn]
    · have hn : r d ∉ S.image r := by
        intro bad
        obtain ⟨p,hm,he⟩ := Finset.mem_image.mp bad
        exact sep p hm (fun e => hd (e ▸ hm)) he
      simp [flip, edit, hd, hn]
  · have eq : k ∈ (edit S d).image r ↔ k ∈ S.image r := by
      by_cases hd : d ∈ S
      · simp only [edit, if_pos hd, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨p, ⟨_,hp⟩, he⟩
          exact ⟨p,hp,he⟩
        · rintro ⟨p,hp,he⟩
          refine ⟨p,⟨?_,hp⟩,he⟩
          rintro rfl
          exact hk he.symm
      · simp [edit, hd, hk]
    simp [flip, hk, eq]

structure Move where
  dir : Atom
  src : Fin 7
  dst : Fin 7
  offset : ℤ

def perm (m : Move) : Equiv.Perm (Fin 7) := Equiv.swap m.src m.dst
def shift (m : Move) (j : Fin 7) : ℤ := if j = m.src then m.offset else 0
def rename (m : Move) (p : Atom) : Atom := (perm m p.1, shift m p.1 + p.2)

def S : Shape := {(0,0)}
def E : Shape := {(0,0),(0,1)}
def SS : Shape := insert (1,0) S
def ES : Shape := insert (1,0) E
def SSS : Shape := insert (2,0) SS
def ESS : Shape := insert (2,0) ES

def complete {m : ℕ} (j : Fin m) : Move :=
  let slot : Fin 7 := (j.val / 2 : ℕ)
  let pos := j.val % 2 = 0
  ⟨(slot, if pos then 1 else -1), 0, slot, if pos then 0 else -1⟩

def dropEnd (j : Fin 2) : Move :=
  ⟨(0, if j.val = 0 then 1 else 0), 0, 0, if j.val = 0 then 0 else 1⟩

def extra {m : ℕ} (used : ℕ) (j : Fin m) : Move :=
  let slot : Fin 7 := (used + j.val / 3 : ℕ)
  let off : ℤ := (j.val % 3 : ℕ)
  ⟨(slot,off), used, slot, off⟩

abbrev target {m n : ℕ} (A B : Shape) : Fin m ⊕ Fin n → Shape :=
  Sum.elim (fun _ => A) (fun _ => B)

def Good (m n : ℕ) (X A B : Shape) (M : Fin m ⊕ Fin n → Move) : Prop :=
  (∀ j, (target A B j).image (rename (M j)) = edit X (M j).dir) ∧
  (∀ j, ∀ p ∈ X, p ≠ (M j).dir → Apart p (M j).dir) ∧
  (∀ j k, j ≠ k → Apart (M j).dir (M k).dir)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tables :
    Good 2 18 S E SS (Sum.elim complete (extra 1)) ∧
    Good 2 18 E S ES (Sum.elim dropEnd (extra 1)) ∧
    Good 4 15 SS ES SSS (Sum.elim complete (extra 2)) ∧
    Good 2 15 ES SS ESS (Sum.elim dropEnd (extra 2)) ∧
    Good 6 0 SSS ESS ESS (Sum.elim complete (extra 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold Good <;> decide

noncomputable def value {G I : Type} (x : I → Bool) (r : G → Atom → I)
    (S : Shape) (g : G) : I → Bool := flip x (S.image (r g))

private theorem realize {G I : Type} (x : I → Bool) (r : G → Atom → I)
    (motion : Move → Equiv.Perm G)
    (sep : ∀ g u v, Apart u v → r g u ≠ r g v)
    (cov : ∀ m g p, r (motion m g) p = r g (rename m p))
    {m n : ℕ} {X A B : Shape} {M : Fin m ⊕ Fin n → Move}
    (h : Good m n X A B M) :
    TwoBatch m n (value x r X) (value x r A) (value x r B) := by
  classical
  refine ⟨fun g j => r g (M j).dir, fun j => motion (M j), ?_, ?_⟩
  · intro g j k he
    by_contra hn
    exact sep g _ _ (h.2.2 j k hn) he
  · intro g j
    have step (t : Fin m ⊕ Fin n) :
        flip (value x r X g) {r g (M t).dir} =
          value x r (target A B t) (motion (M t) g) := by
      calc
        _ = flip x ((edit X (M t).dir).image (r g)) :=
          flip_edit x X (M t).dir (r g) fun p hp hn => sep g _ _ (h.2.1 t p hp hn)
        _ = _ := by
          have he : r (motion (M t) g) = fun p => r g (rename (M t) p) :=
            funext (cov (M t) g)
          unfold value
          rw [he, ← h.1 t, Finset.image_image]
    cases j with
    | inl a => exact step (.inl a)
    | inr b => exact step (.inr b)

abbrev Frame (N : ℕ) := Equiv.Perm (Fin 7) × (Fin 7 → ZMod (N+1))

def reader {I : Type} {N : ℕ} (coord : Fin 7 → ZMod (N+1) → I)
    (g : Frame N) (p : Atom) : I := coord (g.1 p.1) (g.2 p.1 + (p.2 : ZMod (N+1)))

def motion (N : ℕ) (m : Move) : Equiv.Perm (Frame N) where
  toFun g := ((perm m).trans g.1, fun i => g.2 (perm m i) + (shift m i : ZMod (N+1)))
  invFun g := ((perm m).symm.trans g.1,
    fun i => g.2 ((perm m).symm i) - (shift m ((perm m).symm i) : ZMod (N+1)))
  left_inv := by
    rintro ⟨p,z⟩
    apply Prod.ext
    · ext i; simp
    · funext i; simp
  right_inv := by
    rintro ⟨p,z⟩
    apply Prod.ext
    · ext i; simp
    · funext i; simp

-- N+1 is any common multiple of the seven lengths. Each component may wind
-- around its own shorter cycle. Only three consecutive vertices must differ.
theorem seven_unequal {I : Type} [Fintype I] (N : ℕ) (coord : Fin 7 → ZMod (N+1) → I)
    (hd : ∀ i j, i ≠ j → ∀ u v, coord i u ≠ coord j v)
    (hl : ∀ i v, coord i v ≠ coord i (v+1) ∧ coord i v ≠ coord i (v+2))
    (x : I → Bool) (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 4)
    (s0 : ∀ i v, f (flip x {coord i v}) = false)
    (e1 : ∀ i v, f (flip x {coord i v, coord i (v+1)}) = true) : False := by
  classical
  have near (i : Fin 7) (s : ZMod (N+1)) (u v : ℤ) (h : u < v) (hh : v ≤ u+2) :
      coord i (s+(u : ZMod (N+1))) ≠ coord i (s+(v : ZMod (N+1))) := by
    rcases (show v = u+1 ∨ v = u+2 by omega) with rfl | rfl
    · simpa [add_assoc] using (hl i (s+(u : ZMod (N+1)))).1
    · simpa [add_assoc] using (hl i (s+(u : ZMod (N+1)))).2
  have sep : ∀ (g : Frame N) u v, Apart u v → reader coord g u ≠ reader coord g v := by
    rintro g ⟨i,u⟩ ⟨j,v⟩ hh
    by_cases hij : i = j
    · subst j
      have H : u ≠ v ∧ u ≤ v+2 ∧ v ≤ u+2 := by simpa [Apart] using hh
      rcases lt_or_gt_of_ne H.1 with h | h
      · exact near _ _ _ _ h H.2.2
      · exact (near _ _ _ _ h H.2.1).symm
    · exact hd _ _ (fun he => hij (g.1.injective he)) _ _
  have cov (m : Move) (g : Frame N) (p : Atom) :
      reader coord (motion N m g) p = reader coord g (rename m p) := by
    simp [reader, motion, rename, add_assoc]
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := tables
  apply seven_frame_contra f hs
    (value x (reader coord) S) (value x (reader coord) E)
    (value x (reader coord) SS) (value x (reader coord) ES)
    (value x (reader coord) SSS) (value x (reader coord) ESS)
  · intro g
    simpa [value, S, reader] using s0 (g.1 0) (g.2 0)
  · intro g
    simpa [value, E, reader] using e1 (g.1 0) (g.2 0)
  · exact realize x _ _ sep cov r₁
  · exact realize x _ _ sep cov r₂
  · exact realize x _ _ sep cov r₃
  · exact realize x _ _ sep cov r₄
  · exact realize x _ _ sep cov r₅

end Cycles
end IncidenceBudget
```
