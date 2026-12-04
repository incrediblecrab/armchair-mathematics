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

-- from e08/library/l00
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge

namespace Rect

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def Row {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  B.Nonempty ∧ ∀ S ⊆ B, f (bits S) = decide (S = B)

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool :=
  f (fun i => g (fun j => x (i,j)))

theorem row_product {I J : Type} {f : (I → Bool) → Bool}
    {g : (J → Bool) → Bool} {B : Finset I} {D : Finset J}
    (hB : Row f B) (hD : Row g D) : Row (comp f g) (B ×ˢ D) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hB.1
    obtain ⟨j, hj⟩ := hD.1
    exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩⟩
  intro S hS
  let R (i : I) := D.filter (fun j => (i,j) ∈ S)
  have hr (i : I) : R i ⊆ D := Finset.filter_subset _ _
  have hx (i : I) : (fun j => bits S (i,j)) = bits (R i) := by
    funext j
    by_cases h : (i,j) ∈ S
    · have h' := (Finset.mem_product.mp (hS h)).2
      simp [bits, R, h, h']
    · simp [bits, R, h]
  let T := B.filter fun i => R i = D
  have ht : T ⊆ B := Finset.filter_subset _ _
  have hv : (fun i => g (fun j => bits S (i,j))) = bits T := by
    funext i
    rw [hx, hD.2 (R i) (hr i)]
    by_cases hi : i ∈ B
    · simp [bits,T,hi]
    · have hn : R i ≠ D := by
        intro he
        obtain ⟨j,hj⟩ := hD.1
        have hj' : j ∈ R i := he.symm ▸ hj
        exact hi (Finset.mem_product.mp (hS (Finset.mem_filter.mp hj').2)).1
      simp [bits,T,hi,hn]
  have he : T = B ↔ S = B ×ˢ D := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hS
      intro p hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
      have hi' : p.1 ∈ T := h.symm ▸ hi
      have hd : R p.1 = D := (Finset.mem_filter.mp hi').2
      have hj' : p.2 ∈ R p.1 := hd.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2
    · rintro rfl
      apply Finset.Subset.antisymm ht
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, Finset.Subset.antisymm (hr i) ?_⟩
      intro j hj
      exact Finset.mem_filter.mpr ⟨hj, Finset.mem_product.mpr ⟨hi,hj⟩⟩
  unfold comp
  rw [hv, hB.2 T ht]
  by_cases h : S = B ×ˢ D
  · simp [he.mpr h, h]
  · have h' : T ≠ B := fun ht => h (he.mp ht)
    simp [h', h]

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) := Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem dirs_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem sensitivity_comp {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro x _
  let v (i : I) := fun j : J => x (i,j)
  let u (i : I) := g (v i)
  let A := dirs f u
  let E (i : I) := (dirs g (v i)).image (Prod.mk i)
  have hsub : dirs (comp f g) x ⊆ A.biUnion E := by
    rintro ⟨i,j⟩ hp
    have hc := (Finset.mem_filter.mp hp).2
    let w (k : I) := g (fun l : J => flip x {(i,j)} (k,l))
    have hw : w i = g (flip (v i) {j}) := by
      apply congrArg g
      funext l
      simp [flip,v]
    have haway (k : I) (hk : k ≠ i) : w k = u k := by
      apply congrArg g
      funext l
      simp [flip,v,hk]
    change f w ≠ f u at hc
    have hg : g (flip (v i) {j}) ≠ u i := by
      intro he
      apply hc
      apply congrArg f
      funext k
      by_cases hk : k = i
      · subst k
        exact hw.trans he
      · exact haway k hk
    have hw' : w = flip u {i} := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [flip, Finset.mem_singleton, hw]
        cases hu : u i <;> cases hv : g (flip (v i) {j}) <;> simp_all
      · simpa [flip,hk] using haway k hk
    have hi : i ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw' ▸ hc⟩
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,rfl⟩⟩
  change (dirs (comp f g) x).card ≤ _
  calc
    _ ≤ (A.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ A, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, sensitivity g := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (dirs_le g (v i))
    _ = A.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (dirs_le f u)

structure Packing (I K : Type) (f : (I → Bool) → Bool) where
  block : K → Finset I
  row : ∀ k, Row f (block k)
  sep : ∀ k l, k ≠ l → Disjoint (block k) (block l)

def product {I J K L : Type} {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    (p : Packing I K f) (q : Packing J L g) :
    Packing (I × J) (K × L) (comp f g) where
  block := fun a => p.block a.1 ×ˢ q.block a.2
  row := fun a => row_product (p.row a.1) (q.row a.2)
  sep := by
    rintro ⟨k,l⟩ ⟨k',l'⟩ h
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hk,hl⟩ := Finset.mem_product.mp hz
    obtain ⟨hk',hl'⟩ := Finset.mem_product.mp hz'
    by_cases e : k = k'
    · have hn : l ≠ l' := fun e' => h (Prod.ext e e')
      exact Finset.disjoint_left.mp (q.sep l l' hn) hl hl'
    · exact Finset.disjoint_left.mp (p.sep k k' e) hk hk'

theorem power {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} (p : Packing I K f) (t : ℕ) :
    ∃ (X L : Type) (iX : Fintype X) (iL : Fintype L)
      (g : (X → Bool) → Bool) (q : Packing X L g) (c : L → K → ℕ),
      @Fintype.card L iL = Fintype.card K ^ t ∧
      @sensitivity X iX g ≤ sensitivity f ^ t ∧
      (∀ l i, c l i ≤ t) ∧
      ∀ l, (q.block l).card = ∏ i, (p.block i).card ^ c l i := by
  classical
  induction t with
  | zero =>
    let g : (Unit → Bool) → Bool := fun x => x ()
    let q : Packing Unit Unit g := {
      block := fun _ => {()}
      row := by
        intro _
        refine ⟨Finset.singleton_nonempty _, ?_⟩
        intro S h
        by_cases h' : () ∈ S
        · have e := Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr h')
          simp [g, bits, e]
        · have e : S ≠ {()} := by
            rintro rfl
            simp at h'
          simp [g, bits, h', e]
      sep := fun k l h => (h (Subsingleton.elim k l)).elim }
    have hs : sensitivity g ≤ 1 := by
      apply Finset.sup_le
      intro x _
      change (dirs g x).card ≤ 1
      simpa using Finset.card_le_univ (dirs g x)
    refine ⟨Unit, Unit, inferInstance, inferInstance, g, q, fun _ _ => 0,
      by simp, by simpa using hs, by simp, ?_⟩
    simp [q]
  | succ t ih =>
    obtain ⟨X,L,iX,iL,g,q,c,hL,hg,hc,hq⟩ := ih
    letI : Fintype X := iX
    letI : Fintype L := iL
    let c' (l : K × L) (i : K) : ℕ := (if i = l.1 then 1 else 0) + c l.2 i
    refine ⟨I × X, K × L, inferInstance, inferInstance, comp f g, product p q, c',
      ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, hL, pow_succ']
    · simpa only [pow_succ'] using
        (sensitivity_comp f g).trans (Nat.mul_le_mul_left (sensitivity f) hg)
    · intro l i
      have hi := hc l.2 i
      dsimp [c']
      split_ifs <;> omega
    · rintro ⟨k,l⟩
      have hprod : (∏ i : K, (p.block i).card ^ (if i = k then 1 else 0 : ℕ)) =
          (p.block k).card := by
        rw [Finset.prod_eq_single k]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      change (p.block k ×ˢ q.block l).card = _
      simp only [Finset.card_product, hq, c', pow_add, Finset.prod_mul_distrib, hprod]

theorem histogram_bound {K L : Type} [Fintype K] [Fintype L] (t M : ℕ)
    (c : L → K → ℕ) (hc : ∀ l i, c l i ≤ t)
    (hf : ∀ d : K → Fin (t+1),
      (Finset.univ.filter fun l => ∀ i, c l i = (d i : ℕ)).card ≤ M) :
    Fintype.card L ≤ (t+1)^(Fintype.card K)*M := by
  classical
  let F (d : K → Fin (t+1)) := Finset.univ.filter fun l => ∀ i, c l i = (d i : ℕ)
  have hsub : (Finset.univ : Finset L) ⊆ Finset.univ.biUnion F := by
    intro l hl
    let d (i : K) : Fin (t+1) := ⟨c l i, Nat.lt_succ_of_le (hc l i)⟩
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hl,fun _ => rfl⟩⟩
  calc
    Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ d, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d : K → Fin (t+1), M := Finset.sum_le_sum fun d _ => hf d
    _ = _ := by simp

noncomputable def extend {X I : Type} (e : X ↪ I) (z : X → Bool) (i : I) : Bool :=
  if h : ∃ a, e a = i then z h.choose else false

@[simp] theorem extend_apply {X I : Type} (e : X ↪ I) (z : X → Bool) (a : X) :
    extend e z (e a) = z a := by
  classical
  unfold extend
  split
  next h => rw [e.injective h.choose_spec]
  next h => exact (h ⟨a,rfl⟩).elim

theorem extend_flip {X I : Type} (e : X ↪ I) (z : X → Bool) (a : X) :
    extend e (flip z {a}) = flip (extend e z) {e a} := by
  classical
  funext i
  by_cases h : ∃ b, e b = i
  · obtain ⟨b,rfl⟩ := h
    by_cases hb : b = a
    · subst b
      simp [flip]
    · have hn : e b ≠ e a := fun he => hb (e.injective he)
      simp [flip,hb,hn]
  · have hn : i ≠ e a := fun he => h ⟨a,he.symm⟩
    simp [extend,flip,h,hn]

theorem extend_bits {X I : Type} (e : X ↪ I) (S : Finset X) :
    extend e (bits S) = bits (S.map e) := by
  classical
  funext i
  by_cases h : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := h
    rw [extend_apply]
    by_cases ha : a ∈ S <;> simp [bits,ha]
  · have hn : i ∉ S.map e := by
      intro hi
      obtain ⟨a,_,he⟩ := Finset.mem_map.mp hi
      exact h ⟨a,he⟩
    simp [extend,h,bits,hn]

noncomputable def pull {X I : Type} (e : X ↪ I) (f : (I → Bool) → Bool)
    (z : X → Bool) := f (extend e z)

theorem sensitivity_pull {X I : Type} [Fintype X] [Fintype I]
    (e : X ↪ I) (f : (I → Bool) → Bool) : sensitivity (pull e f) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  have hs : (dirs (pull e f) z).map e ⊆ dirs f (extend e z) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    have hh := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [pull,extend_flip] using hh⟩
  change (dirs (pull e f) z).card ≤ _
  exact (by simpa only [Finset.card_map] using Finset.card_le_card hs :
    (dirs (pull e f) z).card ≤ (dirs f (extend e z)).card) |>.trans (dirs_le f _)

theorem row_pull {X I : Type} (e : X ↪ I) (f : (I → Bool) → Bool)
    (A : Finset X) (ha : Row f (A.map e)) : Row (pull e f) A := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hi⟩ := ha.1
    obtain ⟨a, ha', _⟩ := Finset.mem_map.mp hi
    exact ⟨a,ha'⟩
  intro S h
  have hs : S.map e ⊆ A.map e := by
    intro i hi
    obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨a,h ha',rfl⟩
  unfold pull
  rw [extend_bits, ha.2 _ hs]
  by_cases he : S = A
  · subst S
    simp
  · have hn : S.map e ≠ A.map e := by
      intro h'
      apply he
      ext a
      simpa using Finset.ext_iff.mp h' (e a)
    simp [he,hn]

def line (m r : ℕ) (k : Fin m) : Finset (Fin m × Fin r) :=
  {k} ×ˢ Finset.univ

theorem rectangle {I L : Type} [Fintype I] {f : (I → Bool) → Bool}
    (p : Packing I L f) (A : Finset L) (r : ℕ) (hr : ∀ l ∈ A, (p.block l).card = r) :
    ∃ g : (Fin A.card × Fin r → Bool) → Bool,
      sensitivity g ≤ sensitivity f ∧ ∀ k, Row g (line A.card r k) := by
  classical
  let a : Fin A.card ≃ ↥A := Fintype.equivOfCardEq (by simp)
  let b (k : Fin A.card) : Fin r ≃ ↥(p.block (a k).val) :=
    Fintype.equivOfCardEq (by simp [hr _ (a k).property])
  let e : (Fin A.card × Fin r) ↪ I := ⟨fun z => (b z.1 z.2).val, by
    rintro ⟨k,j⟩ ⟨l,d⟩ h
    change (b k j).val = (b l d).val at h
    by_cases hk : k = l
    · subst l
      exact Prod.ext rfl ((b k).injective (Subtype.ext h))
    · have hl : (a k).val ≠ (a l).val := fun he => hk (a.injective (Subtype.ext he))
      exact (Finset.disjoint_left.mp (p.sep _ _ hl) (b k j).property
        (h.symm ▸ (b l d).property)).elim⟩
  refine ⟨pull e f, sensitivity_pull e f, fun k => row_pull e f _ ?_⟩
  have he : (line A.card r k).map e = p.block (a k).val := by
    ext i
    constructor
    · intro hi
      obtain ⟨⟨l,j⟩,hl,rfl⟩ := Finset.mem_map.mp hi
      have hl' : l = k := Finset.mem_singleton.mp (Finset.mem_product.mp hl).1
      subst l
      exact (b k j).property
    · intro hi
      let v : ↥(p.block (a k).val) := ⟨i,hi⟩
      apply Finset.mem_map.mpr
      refine ⟨(k,(b k).symm v), by simp [line], ?_⟩
      change ((b k) ((b k).symm v)).val = i
      rw [Equiv.apply_symm_apply]
  rw [he]
  exact p.row _

theorem row_size {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {B : Finset I} (h : Row f B) : B.card ≤ sensitivity f := by
  classical
  have hb : f (bits B) = true := by simpa using h.2 B (Finset.Subset.refl _)
  have hs : B ⊆ dirs f (bits B) := by
    intro i hi
    have hflip : flip (bits B) {i} = bits (B.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip,bits,hi]
      · simp [flip,bits,hj]
    have hn : B.erase i ≠ B := by
      intro he
      have hm : i ∈ B.erase i := he.symm ▸ hi
      simp at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hflip,hb,h.2 _ (Finset.erase_subset _ _)]
      simp [hn]⟩
  exact (Finset.card_le_card hs).trans (dirs_le _ _)

theorem amplify {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
    {f : (I → Bool) → Bool} (p : Packing I K f) (t : ℕ) :
    ∃ (m r : ℕ) (g : (Fin m × Fin r → Bool) → Bool),
      Fintype.card K ^ t ≤ (t+1)^(Fintype.card K)*m ∧
      sensitivity g ≤ sensitivity f ^ t ∧ r ≤ sensitivity g ∧
      ∀ k, Row g (line m r k) := by
  classical
  obtain ⟨X,L,iX,iL,g,q,c,hL,hg,hc,hq⟩ := power p t
  letI : Fintype X := iX
  letI : Fintype L := iL
  let F (d : K → Fin (t+1)) := Finset.univ.filter fun l => ∀ i, c l i = (d i : ℕ)
  obtain ⟨d, _, hd⟩ := Finset.univ.exists_max_image (fun d => (F d).card)
    Finset.univ_nonempty
  have hle := histogram_bound t (F d).card c hc (fun d' => hd d' (Finset.mem_univ _))
  rw [hL] at hle
  let r := ∏ i, (p.block i).card ^ (d i : ℕ)
  have hr (l : L) (hl : l ∈ F d) : (q.block l).card = r := by
    have he := (Finset.mem_filter.mp hl).2
    rw [hq]
    exact Finset.prod_congr rfl fun i _ => by rw [he i]
  obtain ⟨G,hG,hrow⟩ := rectangle q (F d) r hr
  have hp : 0 < Fintype.card K ^ t := pow_pos Fintype.card_pos _
  have hm : 0 < (F d).card := by
    by_contra! h
    have hh : (F d).card = 0 := by omega
    rw [hh,Nat.mul_zero] at hle
    omega
  refine ⟨(F d).card,r,G,hle,hG.trans hg,?_,hrow⟩
  simpa [line, Finset.card_product] using row_size (hrow ⟨0,hm⟩)

def twist {I : Type} (x z : I → Bool) : I → Bool :=
  fun i => if z i then !(x i) else x i

def norm {I : Type} (f : (I → Bool) → Bool) (x z : I → Bool) : Bool :=
  decide (f (twist x z) ≠ f x)

theorem twist_bits {I : Type} (x : I → Bool) (A : Finset I) :
    twist x (bits A) = flip x A := by
  classical
  funext i
  by_cases hi : i ∈ A <;> simp [twist, bits, flip, hi]

theorem twist_flip {I : Type} (x z : I → Bool) (i : I) :
    twist x (flip z {i}) = flip (twist x z) {i} := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    cases he : z i <;> simp [twist, flip, he]
  · simp [twist, flip, hj]

theorem sensitivity_norm {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivity (norm f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  apply le_trans _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (twist x z)))
  apply Finset.card_le_card
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
    hn (by simp only [norm, twist_flip, he])⟩

theorem shrink {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (hb : f (flip x B) ≠ f x) :
    ∃ M ⊆ B, Row (norm f x) M := by
  classical
  let F := B.powerset.filter fun S => norm f x (bits S) = true
  have hB : B ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by simp [norm, twist_bits, hb]⟩
  obtain ⟨M, hM, hmin⟩ := F.exists_min_image Finset.card ⟨B,hB⟩
  obtain ⟨hsub, hacc⟩ := Finset.mem_filter.mp hM
  have hm := Finset.mem_powerset.mp hsub
  refine ⟨M, hm, Finset.nonempty_iff_ne_empty.mpr ?_, ?_⟩
  · rintro rfl
    have h0 : flip x (∅ : Finset I) = x := by
      funext i
      simp [flip]
    have hn : f (flip x ∅) ≠ f x := by simpa [norm, twist_bits] using hacc
    exact hn (congrArg f h0)
  · intro S hs
    by_cases he : S = M
    · subst S
      simpa using hacc
    · have hlt : S.card < M.card := Finset.card_lt_card (lt_of_le_of_ne hs he)
      cases ha : norm f x (bits S) with
      | false => simp [he]
      | true =>
        have hmem : S ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hs hm),ha⟩
        exact (Nat.not_lt_of_ge (hmin S hmem) hlt).elim

theorem bs_le_of_packing
    (H : ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
      {f : (I → Bool) → Bool}, Packing I K f → Fintype.card K ≤ sensitivity f ^ 2)
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro A _
  split
  next hA =>
    by_cases hne : A.Nonempty
    · letI : Nonempty ↥A := ⟨⟨hne.choose,hne.choose_spec⟩⟩
      choose B hsub hrow using
        fun k : ↥A => shrink f x k.val (hA.2 k.val k.property).2
      let p : Packing I (↥A) (norm f x) := {
        block := B
        row := hrow
        sep := fun k l hkl => Finset.disjoint_left.mpr fun i hi hi' =>
          Finset.disjoint_left.mp (hA.1 _ k.property _ l.property
            (fun he => hkl (Subtype.ext he))) (hsub k hi) (hsub l hi') }
      simpa only [Fintype.card_coe] using
        (H p).trans (Nat.pow_le_pow_left (sensitivity_norm f x) 2)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  next => exact Nat.zero_le _

theorem exp_compare (x y C k : ℕ)
    (h : ∀ t : ℕ, x^t ≤ C * (t+1)^k * y^t) : x ≤ y := by
  by_contra! hl
  have hy : 0 < y := by
    by_contra! hy
    have e : y = 0 := by omega
    have hx : x = 0 := by simpa [e] using h 1
    omega
  have lower (v : ℕ) : (v+1)*y^v ≤ x^(v+1) := by
    induction v with
    | zero => simpa using (show 1 ≤ x by omega)
    | succ v ih =>
      calc
        (v+1+1)*y^(v+1) = ((v+1)*y^v)*y + y^(v+1) := by ring
        _ ≤ x^(v+1)*y + x^(v+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left hl.le _)
        _ = x^(v+1)*(y+1) := by ring
        _ ≤ x^(v+1)*x := Nat.mul_le_mul_left _ hl
        _ = _ := by rw [pow_succ x (v+1)]
  have absurdBound (v : ℕ) : v+1 ≤ C*(k+2)^k*y^(k+1) := by
    let F := (v+1)^k*(y^v)^(k+1)
    have hF : 0 < F := by dsimp [F]; positivity
    have ht : (v+1)*(k+1)+1 ≤ (v+1)*(k+2) := by nlinarith
    have hh : (v+1)*F ≤ (C*(k+2)^k*y^(k+1))*F := by
      calc
        (v+1)*F = ((v+1)*y^v)^(k+1) := by
          rw [mul_pow, pow_succ (v+1) k]
          dsimp [F]
          ring
        _ ≤ (x^(v+1))^(k+1) := Nat.pow_le_pow_left (lower v) _
        _ = x^((v+1)*(k+1)) := (pow_mul _ _ _).symm
        _ ≤ _ := h ((v+1)*(k+1))
        _ ≤ C*((v+1)*(k+2))^k*y^((v+1)*(k+1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
        _ = _ := by
          rw [mul_pow, pow_mul, pow_succ y v, mul_pow]
          dsimp [F]
          ring
    exact Nat.le_of_mul_le_mul_right hh hF
  have hh := absurdBound (C*(k+2)^k*y^(k+1))
  omega

def RectangularBound : Prop :=
  ∃ C a : ℕ, ∀ (m r b : ℕ) (g : (Fin m × Fin r → Bool) → Bool),
    r ≤ 2^b → (∀ k, Row g (line m r k)) →
    m ≤ C*(b+1)^a*(sensitivity g)^2

theorem packing_le_of_rectangular (rect : RectangularBound)
    {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
    {f : (I → Bool) → Bool} (p : Packing I K f) :
    Fintype.card K ≤ sensitivity f ^ 2 := by
  classical
  obtain ⟨C,a,H⟩ := rect
  let s := sensitivity f
  let N := Fintype.card K
  change N ≤ s^2
  apply exp_compare N (s^2) (C*(s+1)^a) (N+a)
  intro t
  obtain ⟨m,r,g,hN,hs,hr,hrow⟩ := amplify p t
  have h2 : r ≤ 2^(s*t) := calc
    r ≤ s^t := hr.trans hs
    _ ≤ (2^s)^t := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = _ := (pow_mul _ _ _).symm
  have hst : s*t+1 ≤ (s+1)*(t+1) := by nlinarith
  have hh : m ≤ C*((s+1)*(t+1))^a*(s^t)^2 :=
    (H m r (s*t) g h2 hrow).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hst _)) (Nat.pow_le_pow_left hs _))
  calc
    N^t ≤ (t+1)^N*m := hN
    _ ≤ (t+1)^N*(C*((s+1)*(t+1))^a*(s^t)^2) := Nat.mul_le_mul_left _ hh
    _ = _ := by
      rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm t 2]
      ring

theorem sharp_of_rectangular (h : RectangularBound) {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) : blockSensitivity f ≤ sensitivity f ^ 2 :=
  bs_le_of_packing (fun p => packing_le_of_rectangular h p) f

theorem P_of_rectangular (h : RectangularBound) : P := by
  refine ⟨1,fun n f => ?_⟩
  rw [one_mul]
  exact_mod_cast sharp_of_rectangular h f

theorem card_le_bs {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} (p : Packing I K f) :
    Fintype.card K ≤ blockSensitivity f := by
  classical
  let z : I → Bool := fun _ => false
  let e : K ↪ Finset I := ⟨p.block, by
    intro k l he
    by_contra hn
    obtain ⟨i,hi⟩ := (p.row k).1
    exact Finset.disjoint_left.mp (p.sep k l hn) hi (he ▸ hi)⟩
  let A := Finset.univ.map e
  have hd : ∀ B ∈ A, ∀ D ∈ A, B ≠ D → Disjoint B D := by
    intro B hB D hD hn
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hD
    exact p.sep k l (fun he => hn (congrArg e he))
  have hs : ∀ B ∈ A, B.Nonempty ∧ f (flip z B) ≠ f z := by
    intro B hB
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hB
    have hrow := p.row k
    have h0 : bits (∅ : Finset I) = z := by funext i; simp [bits,z]
    have h1 : flip z (p.block k) = bits (p.block k) := by
      funext i
      by_cases hi : i ∈ p.block k <;> simp [flip,z,bits,hi]
    have hn : (∅ : Finset I) ≠ p.block k := Ne.symm hrow.1.ne_empty
    have hz : f z = false := by
      simpa [h0,hn] using hrow.2 ∅ (Finset.empty_subset _)
    have hb : f (bits (p.block k)) = true := by
      simpa using hrow.2 _ (Finset.Subset.refl _)
    refine ⟨hrow.1, ?_⟩
    change f (flip z (p.block k)) ≠ f z
    simp [h1,hb,hz]
  have hle : A.card ≤ blockSensitivityAt f z := by
    unfold blockSensitivityAt
    apply le_trans _ (Finset.le_sup (Finset.mem_univ A))
    simp [hd,hs]
  calc
    Fintype.card K = A.card := by simp [A]
    _ ≤ blockSensitivity f := hle.trans
      (Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ z))

def reindex {I J K : Type} {f : (I → Bool) → Bool}
    (p : Packing I K f) (e : J ≃ I) : Packing J K (pull e.toEmbedding f) where
  block := fun k => (p.block k).map e.symm.toEmbedding
  row := by
    intro k
    apply row_pull
    have he : ((p.block k).map e.symm.toEmbedding).map e.toEmbedding = p.block k := by
      ext i
      constructor
      · intro hi
        obtain ⟨b,hb,h⟩ := Finset.mem_map.mp hi
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
        change e (e.symm a) = i at h
        rw [e.apply_symm_apply] at h
        exact h ▸ ha
      · intro hi
        exact Finset.mem_map.mpr ⟨e.symm i,
          Finset.mem_map.mpr ⟨i,hi,rfl⟩, e.apply_symm_apply i⟩
    rw [he]
    exact p.row k
  sep := by
    intro k l hn
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hj
    exact Finset.disjoint_left.mp (p.sep k l hn) ha ((e.symm.injective he) ▸ hb)

theorem rectangular_of_P (h : P) : RectangularBound := by
  classical
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := exists_nat_ge C
  refine ⟨D,0,?_⟩
  intro m r b g _ hrow
  let p : Packing (Fin m × Fin r) (Fin m) g := {
    block := line m r
    row := hrow
    sep := by
      intro k l hn
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have hk : z.1 = k := Finset.mem_singleton.mp (Finset.mem_product.mp hz).1
      have hl : z.1 = l := Finset.mem_singleton.mp (Finset.mem_product.mp hz').1
      exact hn (hk.symm.trans hl) }
  let e := (Fintype.equivFin (Fin m × Fin r)).symm
  let G := pull e.toEmbedding g
  have hbs : m ≤ blockSensitivity G := by
    simpa only [Fintype.card_fin] using card_le_bs (reindex p e)
  have hsn : sensitivity G ≤ sensitivity g := sensitivity_pull e.toEmbedding g
  have hR : (m : ℝ) ≤ (D : ℝ)*(sensitivity g : ℝ)^2 := calc
    (m : ℝ) ≤ (blockSensitivity G : ℝ) := by exact_mod_cast hbs
    _ ≤ C*(sensitivity G : ℝ)^2 := hC _ G
    _ ≤ (D : ℝ)*(sensitivity G : ℝ)^2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
    _ ≤ (D : ℝ)*(sensitivity g : ℝ)^2 := by
      exact_mod_cast Nat.mul_le_mul_left D (Nat.pow_le_pow_left hsn 2)
  simpa only [pow_zero,mul_one] using (show m ≤ D*sensitivity g^2 by exact_mod_cast hR)

theorem P_iff_rectangularBound : P ↔ RectangularBound :=
  ⟨rectangular_of_P, P_of_rectangular⟩

end Rect



end Problem
