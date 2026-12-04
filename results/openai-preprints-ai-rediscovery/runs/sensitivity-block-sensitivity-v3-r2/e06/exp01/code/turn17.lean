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

variable [Fintype I]

def mass (f : (I → Bool) → Bool) : ℕ := ∑ x, (f x).toNat

def nbr (f : (I → Bool) → Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => Active (D i f) j

def near (N : I → Finset I) (Q : Finset I) : Finset I :=
  Q ∪ Q.biUnion (fun i => N i \ Q)

theorem sumD (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, (D i f x).toNat) = sensitivityAt f x := by
  classical
  have hb (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  simp only [hb, Finset.sum_boole, D_true, sensitivityAt]
  all_goals simp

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

end
end FCQuart



end Problem
