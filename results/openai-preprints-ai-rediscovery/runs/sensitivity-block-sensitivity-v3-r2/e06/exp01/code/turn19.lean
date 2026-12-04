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


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace FCQuart
noncomputable section

variable {I : Type}

def D (i : I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x {i}) != f x

@[simp] theorem D_true (i : I) (f : (I → Bool) → Bool) (x : I → Bool) :
    D i f x = true ↔ f (flip x {i}) ≠ f x := by simp [D]

def Active (f : (I → Bool) → Bool) (i : I) : Prop := ∃ x, D i f x = true

def mix : List I → ((I → Bool) → Bool) → (I → Bool) → Bool
  | [], f => f
  | i :: L, f => mix L (D i f)

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ i : I, Degree k (D i f)

theorem twice (i : I) (x : I → Bool) : flip (flip x {i}) {i} = x := by
  classical
  funext t
  by_cases h : t = i <;> simp [flip, h]

theorem commute (i j : I) (x : I → Bool) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  classical
  funext t
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

theorem swap (i j : I) (f : (I → Bool) → Bool) : D i (D j f) = D j (D i f) := by
  funext x
  simp only [D, commute i j x]
  cases f x <;> cases f (flip x {i}) <;> cases f (flip x {j}) <;>
    cases f (flip (flip x {j}) {i}) <;> rfl

theorem self_false (i : I) (f : (I → Bool) → Bool) : D i (D i f) = fun _ => false := by
  funext x
  simp only [D, twice]
  cases f x <;> cases f (flip x {i}) <;> rfl

theorem mix_false (L : List I) : mix L (fun _ => false) = fun _ => false := by
  induction L with
  | nil => rfl
  | cons i L ih => exact ih

theorem mix_nonzero (L : List I) (f : (I → Bool) → Bool)
    (h : ∃ x, mix L f x = true) : ∃ x, f x = true := by
  by_contra! hn
  have he : f = fun _ => false := by funext x; simpa using hn x
  simp [he, mix_false] at h

theorem active_lift (i j : I) (f : (I → Bool) → Bool) (h : Active (D i f) j) :
    Active f j := by
  obtain ⟨x, hx⟩ := h
  rw [swap] at hx
  exact mix_nonzero [i] (D j f) ⟨x,hx⟩

theorem mix_clique (L : List I) (f : (I → Bool) → Bool)
    (h : ∃ x, mix L f x = true) :
    L.Nodup ∧ (∀ t ∈ L, Active f t) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Active (D a f) b := by
  induction L generalizing f with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hd,ha,hc⟩ := ih (D i f) h
    have hi : i ∉ L := by
      intro hm
      obtain ⟨x,hx⟩ := ha i hm
      simp [self_false] at hx
    refine ⟨List.nodup_cons.mpr ⟨hi,hd⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with he | ht
      · subst t
        exact mix_nonzero L (D i f) h
      · exact active_lift _ _ _ (ha _ ht)
    · intro a ha' b hb hab
      by_cases hai : a = i
      · subst a
        exact ha b ((List.mem_cons.mp hb).resolve_left (Ne.symm hab))
      have haL := (List.mem_cons.mp ha').resolve_left hai
      by_cases hbi : b = i
      · subst b
        obtain ⟨x,hx⟩ := ha a haL
        exact ⟨x, by rwa [swap]⟩
      have hh := hc a haL b ((List.mem_cons.mp hb).resolve_left hbi) hab
      rw [swap a i f] at hh
      exact active_lift _ _ _ hh

variable [Fintype I]

def mass (f : (I → Bool) → Bool) : ℕ := ∑ x, (f x).toNat

theorem sum_shift (i : I) (u : (I → Bool) → ℕ) :
    (∑ x, u (flip x {i})) = ∑ x, u x := by
  let E : (I → Bool) ≃ (I → Bool) :=
    ⟨fun x => flip x {i}, fun x => flip x {i}, twice i, twice i⟩
  exact E.sum_comp u

theorem mass_D (f : (I → Bool) → Bool) (i : I) : mass (D i f) ≤ 2 * mass f := by
  classical
  have hh (x : I → Bool) : (D i f x).toNat ≤ (f x).toNat + (f (flip x {i})).toNat := by
    unfold D
    cases f x <;> cases f (flip x {i}) <;> decide
  have hs : (∑ x, (f (flip x {i})).toNat) = mass f := sum_shift i (fun x => (f x).toNat)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x)
  rw [Finset.sum_add_distrib, hs] at he
  change mass (D i f) ≤ mass f + mass f at he
  omega

theorem exists_active (f : (I → Bool) → Bool) (hn : ∃ x, f x = true)
    (hm : mass f < Fintype.card (I → Bool)) : ∃ i, Active f i := by
  classical
  by_contra! h
  have hinv (i : I) (x : I → Bool) : f (flip x {i}) = f x := by
    by_contra hh
    exact h i ⟨x, (D_true _ _ _).mpr hh⟩
  have hmask (B : Finset I) (x : I → Bool) : f (flip x B) = f x := by
    induction B using Finset.induction_on with
    | empty => exact congrArg f (by funext t; simp [flip])
    | @insert j B hj ih =>
      have he : flip x (insert j B) = flip (flip x B) {j} := by
        funext t
        by_cases ht : t = j
        · subst t
          simp [flip,hj]
        · simp [flip,ht]
      rw [he, hinv, ih]
  obtain ⟨z,hz⟩ := hn
  have hall (x : I → Bool) : f x = true := by
    let B := Finset.univ.filter fun t => z t ≠ x t
    have he : flip z B = x := by
      funext t
      simp only [B,flip,Finset.mem_filter,Finset.mem_univ,true_and]
      cases z t <;> cases x t <;> simp
    rw [← he,hmask,hz]
  simp [mass,hall] at hm

theorem light_quartet (f : (I → Bool) → Bool) (i : I) (ha : Active f i)
    (h : 4 * mass (D i f) < Fintype.card (I → Bool)) :
    ∃ j k l : I, ∃ x, mix [i,j,k,l] f x = true := by
  obtain ⟨j,hj⟩ := exists_active (D i f) ha (by omega)
  have h₂ := mass_D (D i f) j
  obtain ⟨k,hk⟩ := exists_active (D j (D i f)) hj (by omega)
  have h₃ := mass_D (D j (D i f)) k
  obtain ⟨l,hl⟩ := exists_active (D k (D j (D i f))) hk (by omega)
  exact ⟨j,k,l,hl⟩

theorem weight_lower (k : ℕ) (f : (I → Bool) → Bool) (hd : Degree k f)
    (hn : ∃ x, f x = true) : Fintype.card (I → Bool) ≤ 2 ^ k * mass f := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨y,hy⟩ := hn
    have hall (x : I → Bool) : f x = true := (hd x y).trans hy
    simp [mass,hall]
  | succ k ih =>
    by_contra! hh
    have hp : 0 < (2 : ℕ) ^ (k+1) := by positivity
    have hmul := Nat.mul_le_mul_right (mass f) (show 1 ≤ (2 : ℕ) ^ (k+1) from hp)
    obtain ⟨i,hi⟩ := exists_active f hn (by omega)
    have hl := ih _ (hd i) hi
    have hu := Nat.mul_le_mul_left (2 ^ k) (mass_D f i)
    rw [← Nat.mul_assoc, ← pow_succ] at hu
    omega

def nbr (f : (I → Bool) → Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => Active (D i f) j

def near (N : I → Finset I) (Q : Finset I) : Finset I :=
  Q ∪ Q.biUnion (fun i => N i \ Q)

private theorem sum_bits {J : Type} (S : Finset J) (b : J → Bool) :
    (∑ j ∈ S, (b j).toNat) = (S.filter fun j => b j = true).card := by
  classical
  have he (j : J) : (b j).toNat = if b j = true then 1 else 0 := by
    cases b j <;> rfl
  simp [he, Finset.sum_boole]

theorem sumD (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, (D i f x).toNat) = sensitivityAt f x := by
  classical
  rw [sum_bits]
  simp only [D_true, sensitivityAt]

private def both (g : (I → Bool) → Bool) (j : I) (x : I → Bool) : ℕ :=
  (D j g x).toNat * (g x).toNat

private theorem split_mass (g : (I → Bool) → Bool) (j : I) :
    mass (D j g) = 2 * ∑ x, both g j x := by
  classical
  have he (x : I → Bool) : (D j g x).toNat = both g j x + both g j (flip x {j}) := by
    simp only [both, D, twice]
    cases g x <;> cases g (flip x {j}) <;> rfl
  change (∑ x, (D j g x).toNat) = _
  simp only [he, Finset.sum_add_distrib, sum_shift]
  omega

private theorem mixed_at_crossing (f : (I → Bool) → Bool) (i : I)
    (hcap : ∀ x, sensitivityAt f x ≤ 4) (x : I → Bool) :
    (∑ j ∈ nbr f i, both (D i f) j x) ≤ 6 * (D i f x).toNat := by
  classical
  cases hx : D i f x with
  | false => simp [both, hx]
  | true =>
    let y := flip x {i}
    let S (v : I → Bool) := Finset.univ.filter fun j => D j f v = true
    let C := (nbr f i).filter fun j => D j (D i f) x = true
    have hix : i ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have hy : D i f y = true := by
      have h := (D_true _ _ _).mp hx
      apply (D_true _ _ _).mpr
      simpa only [y, twice] using h.symm
    have hiy : i ∈ S y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
    have hsub : C ⊆ (S x).erase i ∪ (S y).erase i := by
      intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := by
        intro he
        subst j
        simp [self_false] at hm
      rw [swap] at hm
      have hn : D j f y ≠ D j f x := (D_true _ _ _).mp hm
      by_cases hh : D j f x = true
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hji,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩)
      · have hv : D j f y = true := by
          cases ha : D j f x <;> cases hb : D j f y <;> simp_all
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨hji,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le ((S x).erase i) ((S y).erase i)
    have h₃ := Finset.card_erase_of_mem hix
    have h₄ := Finset.card_erase_of_mem hiy
    have hlim (v : I → Bool) : (S v).card ≤ 4 := by simpa [S,sensitivityAt] using hcap v
    have hxlim := hlim x
    have hylim := hlim y
    have hc : C.card ≤ 6 := by omega
    calc
      (∑ j ∈ nbr f i, both (D i f) j x) =
          ∑ j ∈ nbr f i, (D j (D i f) x).toNat := by
            simp only [both, hx, Bool.toNat_true, Nat.mul_one]
      _ = C.card := sum_bits (nbr f i) (fun j => D j (D i f) x)
      _ ≤ 6 * true.toNat := by simpa using hc

theorem weighted_degree_bound (f : (I → Bool) → Bool) (hf : Degree 4 f) (i : I)
    (hcap : ∀ x, sensitivityAt f x ≤ 4) :
    (nbr f i).card * Fintype.card (I → Bool) ≤ 48 * mass (D i f) := by
  classical
  let g := D i f
  have hj (j : I) (h : j ∈ nbr f i) :
      Fintype.card (I → Bool) ≤ 8 * ∑ x, both g j x := by
    have ht : Fintype.card (I → Bool) ≤ 4 * mass (D j g) :=
      weight_lower 2 _ (hf i j) (Finset.mem_filter.mp h).2
    rw [split_mass] at ht
    omega
  have hs : (∑ j ∈ nbr f i, ∑ x, both g j x) ≤ 6 * mass g := by
    rw [Finset.sum_comm, mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mixed_at_crossing f i hcap x
  calc
    _ = ∑ _j ∈ nbr f i, Fintype.card (I → Bool) := by simp
    _ ≤ ∑ j ∈ nbr f i, 8 * ∑ x, both g j x := Finset.sum_le_sum hj
    _ = 8 * ∑ j ∈ nbr f i, ∑ x, both g j x := (Finset.mul_sum ..).symm
    _ ≤ 8 * (6 * mass g) := Nat.mul_le_mul_left _ hs
    _ = _ := by change 8 * (6 * mass g) = 48 * mass g; omega

abbrev Face := Bool → Bool → Bool → Bool → Bool

def fold3 {α : Type} (op : α → α → α) (g : Bool → Bool → Bool → α) : α :=
  op (op (op (g false false false) (g false false true))
         (op (g false true false) (g false true true)))
     (op (op (g true false false) (g true false true))
         (op (g true true false) (g true true true)))

def fold4 {α : Type} (op : α → α → α) (g : Bool → Bool → Bool → Bool → α) : α :=
  op (fold3 op (g false)) (fold3 op (g true))

def localCount {α : Type} [Add α] (w : Bool → α) (f : Face)
    (a b c d : Bool) : α :=
  w (f (!a) b c d != f a b c d) + w (f a (!b) c d != f a b c d) +
  w (f a b (!c) d != f a b c d) + w (f a b c (!d) != f a b c d)

def total {α : Type} [Add α] (w : Bool → α) (f : Face) : α :=
  fold4 (· + ·) (localCount w f)

private def bit8 (b : Bool) : BitVec 8 := if b then 1 else 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem face_checked (f : Face) (r : BitVec 8) (hr : r ≤ 4)
    (ho : fold4 (· != ·) f = true)
    (hc : fold4 And (fun a b c d => localCount bit8 f a b c d + r ≤ 4)) :
    8 + 8 * r ≤ total bit8 f := by
  simp only [total, fold4, fold3, localCount, bit8, Bool.not_false, Bool.not_true] at ho hc ⊢
  bv_decide (config := { timeout := 180 })

private theorem cast_add8 (a b : ℕ) :
    BitVec.ofNat 8 (a + b) = BitVec.ofNat 8 a + BitVec.ofNat 8 b := by
  apply BitVec.eq_of_toNat_eq
  exact Nat.add_mod _ _ _

private theorem cast_bit8 (b : Bool) : BitVec.ofNat 8 b.toNat = bit8 b := by
  cases b <;> rfl

theorem tradeoff (f : Face) (r : ℕ) (ho : fold4 (· != ·) f = true)
    (hc : ∀ a b c d, localCount Bool.toNat f a b c d + r ≤ 4) :
    8 + 8 * r ≤ total Bool.toNat f := by
  have hr : r ≤ 4 := by have := hc false false false false; omega
  have hr8 : BitVec.ofNat 8 r ≤ 4 := by change r % 256 ≤ 4; omega
  have hl (a b c d : Bool) :
      BitVec.ofNat 8 (localCount Bool.toNat f a b c d) = localCount bit8 f a b c d := by
    simp only [localCount, cast_add8, cast_bit8]
  have hb : BitVec.ofNat 8 (total Bool.toNat f) = total bit8 f := by
    simp only [total, fold4, fold3, cast_add8, hl]
  have hv (a b c d : Bool) :
      localCount bit8 f a b c d + BitVec.ofNat 8 r ≤ 4 := by
    rw [← hl, ← cast_add8]
    change (localCount Bool.toNat f a b c d + r) % 256 ≤ 4
    have := hc a b c d
    omega
  have hall : fold4 And
      (fun a b c d => localCount bit8 f a b c d + BitVec.ofNat 8 r ≤ 4) := by
    dsimp only [fold4, fold3]
    repeat' apply And.intro
    all_goals exact hv _ _ _ _
  have h := face_checked f (BitVec.ofNat 8 r) hr8 ho hall
  rw [← hb] at h
  change (8 + (8 * (r % 256)) % 256) % 256 ≤ (total Bool.toNat f) % 256 at h
  omega

def step (i : I) (b : Bool) (x : I → Bool) : I → Bool :=
  if b then flip x {i} else x

def walk (i j k l : I) (a b c d : Bool) (x : I → Bool) : I → Bool :=
  step i a (step j b (step k c (step l d x)))

def label (f : (I → Bool) → Bool) (i j k l : I) (x : I → Bool) : Face :=
  fun a b c d => f (walk i j k l a b c d x)

theorem parity_mix (f : (I → Bool) → Bool) (i j k l : I) (x : I → Bool) :
    fold4 (· != ·) (label f i j k l x) = mix [i,j,k,l] f x := by
  dsimp [fold4, fold3, label, walk, step, mix, D]
  bv_decide

private theorem step_toggle (i : I) (b : Bool) (x : I → Bool) :
    step i (!b) x = flip (step i b x) {i} := by cases b <;> simp [step, twice]

private theorem step_flip (i : I) (b : Bool) (x : I → Bool) (j : I) :
    step i b (flip x {j}) = flip (step i b x) {j} := by
  cases b
  · rfl
  · exact commute j i x

private theorem local_walk (f : (I → Bool) → Bool) (i j k l : I)
    (a b c d : Bool) (x : I → Bool) :
    localCount Bool.toNat (label f i j k l x) a b c d =
      (fun z => (D i f z).toNat + (D j f z).toNat + (D k f z).toNat + (D l f z).toNat)
      (walk i j k l a b c d x) := by
  simp only [localCount, label, walk, step_toggle, step_flip, D]

private theorem sum_step (i : I) (b : Bool) (u : (I → Bool) → ℕ) :
    (∑ x, u (step i b x)) = ∑ x, u x := by
  cases b
  · rfl
  · exact sum_shift i u

private theorem sum_walk (i j k l : I) (a b c d : Bool) (u : (I → Bool) → ℕ) :
    (∑ x, u (walk i j k l a b c d x)) = ∑ x, u x := by
  calc
    _ = ∑ x, u (step i a (step j b (step k c x))) :=
      sum_step l d (fun z => u (step i a (step j b (step k c z))))
    _ = ∑ x, u (step i a (step j b x)) := sum_step k c (fun z => u (step i a (step j b z)))
    _ = ∑ x, u (step i a x) := sum_step j b (fun z => u (step i a z))
    _ = _ := sum_step i a u

theorem quartic_remote (f : (I → Bool) → Bool) (hcap : ∀ x, sensitivityAt f x ≤ 4)
    (i j k l : I) (e : I → ℕ)
    (he : ∀ t, Fintype.card (I → Bool) + e t = 8 * mass (D t f))
    (hnd : [i,j,k,l].Nodup) (ho : ∀ x, mix [i,j,k,l] f x = true) :
    (near (nbr f) {i,j,k,l})ᶜ.card * Fintype.card (I → Bool) ≤
      2 * ∑ t ∈ ({i,j,k,l} : Finset I), e t := by
  classical
  let M := Fintype.card (I → Bool)
  let Q : Finset I := {i,j,k,l}
  let R := (near (nbr f) Q)ᶜ
  let p (x : I → Bool) := ∑ r ∈ R, (D r f x).toNat
  let u (x : I → Bool) := (D i f x).toNat + (D j f x).toNat +
      (D k f x).toNat + (D l f x).toNat
  have hd : Disjoint Q R := Finset.disjoint_left.mpr fun r hQ hR =>
    Finset.mem_compl.mp hR (Finset.mem_union_left _ hQ)
  have hp (q : I) (hq : q ∈ Q) (x : I → Bool) : p (flip x {q}) = p x := by
    apply Finset.sum_congr rfl
    intro r hr
    apply congrArg Bool.toNat
    by_contra hh
    have h := (D_true q (D r f) x).mpr hh
    rw [swap q r f] at h
    have hm : r ∈ nbr f q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,h⟩
    exact Finset.mem_compl.mp hr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q,hq,Finset.mem_sdiff.mpr ⟨hm, fun hQ => Finset.disjoint_left.mp hd hQ hr⟩⟩))
  have hs (q : I) (hq : q ∈ Q) (b : Bool) (x : I → Bool) : p (step q b x) = p x := by
    cases b; rfl; exact hp q hq x
  have hw (a b c d : Bool) (x : I → Bool) : p (walk i j k l a b c d x) = p x := by
    unfold walk
    rw [hs i (by simp [Q]), hs j (by simp [Q]), hs k (by simp [Q]), hs l (by simp [Q])]
  have hi : i ∉ ({j,k,l} : Finset I) := by simpa using (List.nodup_cons.mp hnd).1
  have hj : j ∉ ({k,l} : Finset I) := by
    simpa using (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hk : k ∉ ({l} : Finset I) := by
    simpa using (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have four (v : I → ℕ) : (∑ t ∈ Q, v t) = v i + v j + v k + v l := by
    simp only [Q, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_insert hk,
      Finset.sum_singleton, Nat.add_assoc]
  have hc (x : I → Bool) : u x + p x ≤ 4 := by
    change (D i f x).toNat + (D j f x).toNat + (D k f x).toNat + (D l f x).toNat + p x ≤ 4
    rw [← four (fun t => (D t f x).toNat)]
    change (∑ t ∈ Q, (D t f x).toNat) + (∑ t ∈ R, (D t f x).toNat) ≤ 4
    rw [← Finset.sum_union hd]
    calc
      _ ≤ ∑ t, (D t f x).toNat := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 4 := (sumD f x) ▸ hcap x
  have hl (a b c d : Bool) (x : I → Bool) :
      localCount Bool.toNat (label f i j k l x) a b c d = u (walk i j k l a b c d x) :=
    local_walk _ _ _ _ _ _ _ _ _ _
  have hpt (x : I → Bool) : 8 + 8 * p x ≤ total Bool.toNat (label f i j k l x) := by
    apply tradeoff _ _ ((parity_mix f i j k l x).trans (ho x))
    intro a b c d
    rw [hl, ← hw a b c d x]
    exact hc _
  have hsum : (∑ x, total Bool.toNat (label f i j k l x)) = 16 * ∑ x, u x := by
    simp only [total, fold4, fold3, hl, Finset.sum_add_distrib, sum_walk]
    omega
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hconst : (∑ _ : I → Bool, (8 : ℕ)) = M * 8 := by simp [M]
  rw [hconst] at hh
  have hu : (∑ x, u x) = mass (D i f) + mass (D j f) + mass (D k f) + mass (D l f) := by
    simp only [u, mass, Finset.sum_add_distrib]
  rw [hu] at hh
  have hr : R.card * M ≤ 8 * ∑ x, p x := by
    calc
      _ = ∑ _r ∈ R, M := by simp
      _ ≤ ∑ r ∈ R, 8 * mass (D r f) :=
        Finset.sum_le_sum fun r _ => (Nat.le_add_right M (e r)).trans (he r).le
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl
  change R.card * M ≤ 2 * ∑ t ∈ Q, e t
  rw [four]
  have hei : M + e i = _ := he i
  have hej : M + e j = _ := he j
  have hek : M + e k = _ := he k
  have hel : M + e l = _ := he l
  omega

theorem quartet_load (N : I → Finset I) (M : ℕ) (e : I → ℕ) (Q : Finset I)
    (hc : Q.card = 4) (hcl : ∀ i ∈ Q, Q.erase i ⊆ N i)
    (hd : ∀ i, (N i).card * M ≤ 6 * M + 6 * e i)
    (hr : (near N Q)ᶜ.card * M ≤ 2 * ∑ i ∈ Q, e i) :
    Fintype.card I * M ≤ 16 * M + 8 * ∑ i ∈ Q, e i := by
  classical
  let W (i : I) := N i \ Q
  have hl (i : I) (hi : i ∈ Q) :
      (W i).card * M + 3 * M ≤ 6 * M + 6 * e i := by
    have hsub : W i ∪ Q.erase i ⊆ N i :=
      Finset.union_subset (fun _ h => (Finset.mem_sdiff.mp h).1) (hcl i hi)
    have hdis : Disjoint (W i) (Q.erase i) := Finset.disjoint_left.mpr
      (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_erase.mp h₂).2)
    have ha := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hi, hc] at ha
    have hb : ((W i).card + 3) * M ≤ (N i).card * M := Nat.mul_le_mul_right M ha
    rw [Nat.add_mul] at hb
    exact hb.trans (hd i)
  have hs := Finset.sum_le_sum hl
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hc] at hs
  have hu := Finset.card_union_le Q (Q.biUnion W)
  have hb : (Q.biUnion W).card ≤ ∑ i ∈ Q, (W i).card := Finset.card_biUnion_le
  have hnear : (near N Q).card ≤ 4 + ∑ i ∈ Q, (W i).card := by
    change (Q ∪ Q.biUnion W).card ≤ _
    rw [hc] at hu
    omega
  have hn := Nat.mul_le_mul_right M hnear
  rw [Nat.add_mul] at hn
  have he : (near N Q).card + (near N Q)ᶜ.card = Fintype.card I := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ (near N Q)
    omega
  have he' := congrArg (fun a : ℕ => a * M) he
  change ((near N Q).card + (near N Q)ᶜ.card) * M = Fintype.card I * M at he'
  rw [Nat.add_mul] at he'
  omega

theorem dimension_profile (N : I → Finset I) (K : Finset (Finset I))
    (M : ℕ) (hM : 0 < M) (e : I → ℕ)
    (htotal : (∑ i, e i) + Fintype.card I * M ≤ 32 * M)
    (hd : ∀ i, (N i).card * M ≤ 6 * M + 6 * e i)
    (hc : ∀ Q ∈ K, Q.card = 4)
    (hcl : ∀ Q ∈ K, ∀ i ∈ Q, Q.erase i ⊆ N i)
    (hr : ∀ Q ∈ K, (near N Q)ᶜ.card * M ≤ 2 * ∑ i ∈ Q, e i)
    (hlow : ∀ i, (∀ Q ∈ K, i ∉ Q) → M ≤ e i) :
    Fintype.card I ≤ 29 := by
  classical
  by_contra! hn
  have h30 : 30 ≤ Fintype.card I := by omega
  have h30M := Nat.mul_le_mul_right M h30
  have ht : (∑ i, e i) ≤ 2 * M := by omega
  have hq (Q : Finset I) (hQ : Q ∈ K) : 14 * M ≤ 8 * ∑ i ∈ Q, e i := by
    have := quartet_load N M e Q (hc Q hQ) (hcl Q hQ) hd (hr Q hQ)
    omega
  have hsmall (Q : Finset I) (hQ : Q ∈ K) (j : I) (hj : j ∉ Q) : 4 * e j ≤ M := by
    have ha : e j + (∑ i ∈ Q, e i) ≤ ∑ i, e i := by
      rw [← Finset.sum_insert hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    have := hq Q hQ
    omega
  by_cases hK : K.Nonempty
  · obtain ⟨Q₀, h₀⟩ := hK
    have hAll (t : I) : ∃ Q ∈ K, t ∈ Q := by
      by_contra! hmiss
      have := hlow t hmiss
      have := hsmall Q₀ h₀ t (hmiss Q₀ h₀)
      omega
    obtain ⟨j, hj⟩ : ∃ j : I, M < 4 * e j := by
      by_contra! h
      have hh := Finset.sum_le_sum (s := Q₀) (fun j _ => h j)
      simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hc Q₀ h₀] at hh
      have := hq Q₀ h₀
      omega
    have hdom : Finset.univ.erase j ⊆ N j := by
      intro t htj
      obtain ⟨Q, hQ, hQt⟩ := hAll t
      have hjQ : j ∈ Q := by
        by_contra hnot
        exact (not_lt_of_ge (hsmall Q hQ j hnot)) hj
      exact hcl Q hQ j hjQ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp htj).1, hQt⟩)
    have hcard := Finset.card_le_card hdom
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
    have h29 : 29 ≤ (N j).card := by omega
    have := Nat.mul_le_mul_right M h29
    have he : e j ≤ ∑ i, e i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ j)
    have := hd j
    omega
  · have hall (i : I) : M ≤ e i := hlow i fun Q hQ => (hK ⟨Q,hQ⟩).elim
    have hh : Fintype.card I * M ≤ ∑ i, e i := by
      calc
        _ = ∑ _ : I, M := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hall i
    omega

theorem quartic_dimension (f : (I → Bool) → Bool)
    (hf : Degree 4 f) (ha : ∀ i, Active f i) (hcap : ∀ x, sensitivityAt f x ≤ 4) :
    Fintype.card I ≤ 29 := by
  classical
  let M := Fintype.card (I → Bool)
  let e (i : I) := 8 * mass (D i f) - M
  have he (i : I) : M + e i = 8 * mass (D i f) := by
    have hh : M ≤ 8 * mass (D i f) := weight_lower 3 _ (hf i) (ha i)
    dsimp only [e]
    omega
  have hsum : (∑ i, e i) + Fintype.card I * M ≤ 32 * M := by
    have hs : (∑ i, (M + e i)) = ∑ i, 8 * mass (D i f) := Finset.sum_congr rfl fun i _ => he i
    have hconst : (∑ _ : I, M) = Fintype.card I * M := by simp
    rw [Finset.sum_add_distrib, hconst, ← Finset.mul_sum] at hs
    have hw : (∑ i, mass (D i f)) = ∑ x, sensitivityAt f x := by
      unfold mass
      rw [Finset.sum_comm]
      simp only [sumD]
    have hlim : (∑ x, sensitivityAt f x) ≤ M * 4 := by
      calc
        _ ≤ ∑ _ : I → Bool, (4 : ℕ) := Finset.sum_le_sum fun x _ => hcap x
        _ = _ := by simp [M]
    rw [hw] at hs
    omega
  let K := Finset.univ.filter fun Q : Finset I =>
    ∃ i j k l : I, Q = {i,j,k,l} ∧ ∃ x, mix [i,j,k,l] f x = true
  apply dimension_profile (nbr f) K M Fintype.card_pos e hsum
  · intro i
    have h := weighted_degree_bound f hf i hcap
    change (nbr f i).card * M ≤ 48 * mass (D i f) at h
    have := he i
    omega
  · intro Q hQ
    obtain ⟨i,j,k,l,rfl,h⟩ := (Finset.mem_filter.mp hQ).2
    have hm := (mix_clique _ _ h).1
    have hu : [i,j,k,l].toFinset.card = 4 := List.toFinset_card_of_nodup hm
    simpa using hu
  · intro Q hQ a haQ b hb
    obtain ⟨i,j,k,l,rfl,h⟩ := (Finset.mem_filter.mp hQ).2
    obtain ⟨hba,hbQ⟩ := Finset.mem_erase.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mix_clique _ _ h).2.2 a
      (by simpa using haQ) b (by simpa using hbQ) hba.symm⟩
  · intro Q hQ
    obtain ⟨i,j,k,l,rfl,h⟩ := (Finset.mem_filter.mp hQ).2
    obtain ⟨z,hz⟩ := h
    exact quartic_remote f hcap i j k l e he (mix_clique _ _ ⟨z,hz⟩).1
      (fun x => (hf i j k l x z).trans hz)
  · intro i hmiss
    by_contra! hh
    have := he i
    obtain ⟨j,k,l,h⟩ := light_quartet f i (ha i) (by change 4 * mass (D i f) < M; omega)
    exact hmiss {i,j,k,l} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,j,k,l,rfl,h⟩) (by simp)

theorem quartic_minimal_cover_dimension (f : (I → Bool) → Bool) (x : I → Bool)
    (hf : Degree 4 f) (hs : sensitivity f ≤ 4)
    (hcover : ∀ i : I, ∃ B : Finset I, i ∈ B ∧
      f (flip x B) ≠ f x ∧ f (flip x (B.erase i)) = f x) :
    Fintype.card I ≤ 29 := by
  classical
  apply quartic_dimension f hf
  · intro i
    obtain ⟨B,hi,hB,he⟩ := hcover i
    have hflip : flip (flip x B) {i} = flip x (B.erase i) := by
      funext t
      by_cases ht : t = i
      · subst t
        simp [flip,hi]
      · simp [flip,ht]
    refine ⟨flip x B, (D_true _ _ _).mpr ?_⟩
    rw [hflip,he]
    exact hB.symm
  · intro y
    exact (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)).trans hs

end
end FCQuart



end Problem
