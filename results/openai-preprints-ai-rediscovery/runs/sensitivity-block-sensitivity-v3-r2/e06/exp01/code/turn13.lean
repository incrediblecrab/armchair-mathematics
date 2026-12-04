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

namespace FCFace

noncomputable section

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

def edgeCount {α : Type} [Add α] (w : Bool → α) (f : Face) : α :=
  fold3 (· + ·) (fun b c d => w (f false b c d != f true b c d)) +
  fold3 (· + ·) (fun a c d => w (f a false c d != f a true c d)) +
  fold3 (· + ·) (fun a b d => w (f a b false d != f a b true d)) +
  fold3 (· + ·) (fun a b c => w (f a b c false != f a b c true))

private def bit8 (b : Bool) : BitVec 8 := if b then 1 else 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem face_checked (f : Face) (r : BitVec 8) (hr : r ≤ 4)
    (ho : fold4 (· != ·) f = true)
    (hc : fold4 And (fun a b c d => localCount bit8 f a b c d + r ≤ 4)) :
    4 + 4 * r ≤ edgeCount bit8 f := by
  simp only [fold4, fold3, localCount, edgeCount, bit8, Bool.not_false, Bool.not_true]
    at ho hc ⊢
  bv_decide (config := { timeout := 180 })

private theorem cast_add8 (a b : ℕ) :
    BitVec.ofNat 8 (a + b) = BitVec.ofNat 8 a + BitVec.ofNat 8 b := by
  apply BitVec.eq_of_toNat_eq
  change (a + b) % 256 = (a % 256 + b % 256) % 256
  exact Nat.add_mod _ _ _

private theorem cast_bit8 (b : Bool) : BitVec.ofNat 8 b.toNat = bit8 b := by
  cases b <;> rfl

theorem odd_face_tradeoff (f : Face) (r : ℕ) (ho : fold4 (· != ·) f = true)
    (hc : ∀ a b c d, localCount Bool.toNat f a b c d + r ≤ 4) :
    4 + 4 * r ≤ edgeCount Bool.toNat f := by
  have hr : r ≤ 4 := by have := hc false false false false; omega
  have hr8 : BitVec.ofNat 8 r ≤ 4 := by change r % 256 ≤ 4; omega
  have hl (a b c d : Bool) :
      BitVec.ofNat 8 (localCount Bool.toNat f a b c d) = localCount bit8 f a b c d := by
    simp only [localCount, cast_add8, cast_bit8]
  have hb : BitVec.ofNat 8 (edgeCount Bool.toNat f) = edgeCount bit8 f := by
    simp only [edgeCount, fold3, cast_add8, cast_bit8]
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
  change (4 + (4 * (r % 256)) % 256) % 256 ≤ (edgeCount Bool.toNat f) % 256 at h
  omega

variable {I : Type}

def step (i : I) (b : Bool) (x : I → Bool) : I → Bool :=
  if b then flip x {i} else x

def walk (i j k l : I) (a b c d : Bool) (x : I → Bool) : I → Bool :=
  step i a (step j b (step k c (step l d x)))

def label (f : (I → Bool) → Bool) (i j k l : I) (x : I → Bool) : Face :=
  fun a b c d => f (walk i j k l a b c d x)

def cross (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : ℕ :=
  (f (flip x {i}) != f x).toNat

private theorem twice (i : I) (x : I → Bool) : flip (flip x {i}) {i} = x := by
  classical
  funext t
  by_cases ht : t = i <;> simp [flip, ht]

private theorem step_toggle (i : I) (b : Bool) (x : I → Bool) :
    step i (!b) x = flip (step i b x) {i} := by
  cases b <;> simp [step, twice]

private theorem step_flip (i : I) (b : Bool) (x : I → Bool) (j : I) :
    step i b (flip x {j}) = flip (step i b x) {j} := by
  classical
  cases b
  · rfl
  · funext t
    by_cases ha : t = i <;> by_cases hb : t = j <;> simp [step, flip, ha, hb]

private theorem walks (i j k l : I) (a b c d : Bool) (x : I → Bool) :
    walk i j k l (!a) b c d x = flip (walk i j k l a b c d x) {i} ∧
    walk i j k l a (!b) c d x = flip (walk i j k l a b c d x) {j} ∧
    walk i j k l a b (!c) d x = flip (walk i j k l a b c d x) {k} ∧
    walk i j k l a b c (!d) x = flip (walk i j k l a b c d x) {l} := by
  simp only [walk, step_toggle, step_flip, and_self]

variable [Fintype I]

private theorem sum_step (i : I) (b : Bool) (u : (I → Bool) → ℕ) :
    (∑ x, u (step i b x)) = ∑ x, u x := by
  cases b
  · rfl
  · let E : (I → Bool) ≃ (I → Bool) :=
      ⟨fun x => flip x {i}, fun x => flip x {i}, twice i, twice i⟩
    exact E.sum_comp u

private theorem sum_walk (i j k l : I) (a b c d : Bool) (u : (I → Bool) → ℕ) :
    (∑ x, u (walk i j k l a b c d x)) = ∑ x, u x := by
  calc
    _ = ∑ x, u (step i a (step j b (step k c x))) :=
      sum_step l d (fun z => u (step i a (step j b (step k c z))))
    _ = ∑ x, u (step i a (step j b x)) := sum_step k c (fun z => u (step i a (step j b z)))
    _ = ∑ x, u (step i a x) := sum_step j b (fun z => u (step i a z))
    _ = _ := sum_step i a u

private theorem reversed_cross (f : (I → Bool) → Bool) (i : I) (x : I → Bool) :
    (f x != f (flip x {i})).toNat = cross f i x := by
  unfold cross
  cases f x <;> cases f (flip x {i}) <;> rfl

set_option maxHeartbeats 800000 in
theorem sum_edges (f : (I → Bool) → Bool) (i j k l : I) :
    (∑ x, edgeCount Bool.toNat (label f i j k l x)) =
      8 * ((∑ x, cross f i x) + (∑ x, cross f j x) +
        (∑ x, cross f k x) + (∑ x, cross f l x)) := by
  classical
  let L := label f i j k l
  let W := walk i j k l
  have ea (x : I → Bool) (b c d : Bool) :
      (L x false b c d != L x true b c d).toNat = cross f i (W false b c d x) := by
    change (f _ != f (walk i j k l true b c d x)).toNat = _
    rw [(walks i j k l false b c d x).1]
    exact reversed_cross _ _ _
  have eb (x : I → Bool) (a c d : Bool) :
      (L x a false c d != L x a true c d).toNat = cross f j (W a false c d x) := by
    change (f _ != f (walk i j k l a true c d x)).toNat = _
    rw [(walks i j k l a false c d x).2.1]
    exact reversed_cross _ _ _
  have ec (x : I → Bool) (a b d : Bool) :
      (L x a b false d != L x a b true d).toNat = cross f k (W a b false d x) := by
    change (f _ != f (walk i j k l a b true d x)).toNat = _
    rw [(walks i j k l a b false d x).2.2.1]
    exact reversed_cross _ _ _
  have ed (x : I → Bool) (a b c : Bool) :
      (L x a b c false != L x a b c true).toNat = cross f l (W a b c false x) := by
    change (f _ != f (walk i j k l a b c true x)).toNat = _
    rw [(walks i j k l a b c false x).2.2.2]
    exact reversed_cross _ _ _
  change (∑ x, edgeCount Bool.toNat (L x)) = _
  simp only [edgeCount, fold3, ea, eb, ec, ed, W, Finset.sum_add_distrib, sum_walk]
  omega

/-- Aggregate the checked odd-face inequality over every base point of the cube.
The potential p can count all crossings in coordinates remote from the quartet. -/
theorem odd_face_mass (f : (I → Bool) → Bool) (i j k l : I) (p : (I → Bool) → ℕ)
    (ho : ∀ x, fold4 (· != ·) (label f i j k l x) = true)
    (hp : ∀ q ∈ ({i,j,k,l} : Finset I), ∀ x, p (flip x {q}) = p x)
    (hc : ∀ x, cross f i x + cross f j x + cross f k x + cross f l x + p x ≤ 4) :
    4 * Fintype.card (I → Bool) + 4 * ∑ x, p x ≤
      8 * ((∑ x, cross f i x) + (∑ x, cross f j x) +
        (∑ x, cross f k x) + (∑ x, cross f l x)) := by
  classical
  have hs (q : I) (hq : q ∈ ({i,j,k,l} : Finset I)) (b : Bool) (x : I → Bool) :
      p (step q b x) = p x := by cases b; rfl; exact hp q hq x
  have hw (a b c d : Bool) (x : I → Bool) : p (walk i j k l a b c d x) = p x := by
    unfold walk
    rw [hs i (by simp), hs j (by simp), hs k (by simp), hs l (by simp)]
  have he (x : I → Bool) : 4 + 4 * p x ≤ edgeCount Bool.toNat (label f i j k l x) := by
    apply odd_face_tradeoff _ _ (ho x)
    intro a b c d
    obtain ⟨ha,hb,hc',hd⟩ := walks i j k l a b c d x
    simp only [localCount, label, ha, hb, hc', hd]
    have hh := hc (walk i j k l a b c d x)
    rw [hw] at hh
    exact hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
  rw [sum_edges, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  simpa [nsmul_eq_mul, Nat.mul_comm 4 (Fintype.card (I → Bool))] using hh

end
end FCFace



end Problem
