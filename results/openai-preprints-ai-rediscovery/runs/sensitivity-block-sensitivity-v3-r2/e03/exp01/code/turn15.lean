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

structure Ts4Ops (α : Type) where
  bot : α
  top : α
  neg : α → α
  join : α → α → α
  meet : α → α → α
  diff : α → α → α

def ts4Dirs : List (BitVec 4) := [1, 2, 4, 8]
def ts4Words : List (BitVec 4) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def ts4Roots : List (BitVec 4) := [0, 3, 12, 5, 10, 6, 9, 1, 2, 4, 8, 7]

def ts4Any {α β : Type} (o : Ts4Ops α) (l : List β) (f : β → α) : α :=
  l.foldr (fun x acc => o.join (f x) acc) o.bot
def ts4All {α β : Type} (o : Ts4Ops α) (l : List β) (f : β → α) : α :=
  l.foldr (fun x acc => o.meet (f x) acc) o.top
def ts4Circuit {α : Type} (o : Ts4Ops α) (g : BitVec 4 → α) : α :=
  let edge := fun (x i : BitVec 4) => o.diff (g (x ^^^ i)) (g x)
  let hit := fun (x z : BitVec 4) =>
    ts4Any o (ts4Dirs.filter fun j => (z &&& j) != 0) (edge x)
  let rootOK := fun (x : BitVec 4) =>
    o.meet (ts4Any o ts4Dirs (edge x)) (ts4All o ts4Dirs fun i =>
      o.join (o.neg (edge x i)) (ts4All o ts4Words fun z =>
        o.join (o.neg (g z)) (o.join (hit x z) (hit (x ^^^ i) z))))
  o.join (g 0) (o.join (o.neg (ts4Any o ts4Words g)) (ts4Any o ts4Roots rootOK))

def ts4VecOps : Ts4Ops (BitVec 256) :=
  ⟨0, -1, (fun x => ~~~x), (· ||| ·), (· &&& ·), (· ^^^ ·)⟩
def ts4LoCol (j : ℕ) : BitVec 256 :=
  BitVec.ofNat 256 (((2^256 - 1) / (2^(2^j) + 1)) * 2^(2^j))
def ts4Batch (h : Fin 256) (x : BitVec 4) : BitVec 256 :=
  if x.toNat < 8 then ts4LoCol x.toNat
  else if h.val.testBit (x.toNat - 8) then -1 else 0

def ts4Edge (g : BitVec 4 → Bool) (x i : BitVec 4) := xor (g (x ^^^ i)) (g x)
def ts4Hit (g : BitVec 4 → Bool) (x z : BitVec 4) :=
  (ts4Dirs.filter fun j => (z &&& j) != 0).any (ts4Edge g x)
def ts4RootOK (g : BitVec 4 → Bool) (x : BitVec 4) :=
  (ts4Dirs.any (ts4Edge g x)) &&
    ts4Dirs.all fun i => !(ts4Edge g x i) ||
      ts4Words.all fun z => !(g z) || (ts4Hit g x z || ts4Hit g (x ^^^ i) z)
def ts4Plain (g : BitVec 4 → Bool) :=
  g 0 || (!(ts4Words.any g) || ts4Roots.any (ts4RootOK g))

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem ts4LoCol_spec : ∀ (v : Fin 256) (j : Fin 8),
    (ts4LoCol j.val)[v.val] = v.val.testBit j.val := by decide
theorem ts4_batches_checked : ∀ h : Fin 256,
    ts4Circuit ts4VecOps (ts4Batch h) = -1 := by decide
private theorem ts4Ones : ∀ v : Fin 256, (-1 : BitVec 256)[v.val] = true := by decide

private theorem ts4_map_circuit {α : Type} (o : Ts4Ops α) (p : α → Bool)
    (pb : p o.bot = false) (pt : p o.top = true)
    (pn : ∀ a, p (o.neg a) = !(p a))
    (pj : ∀ a b, p (o.join a b) = (p a || p b))
    (pm : ∀ a b, p (o.meet a b) = (p a && p b))
    (pd : ∀ a b, p (o.diff a b) = xor (p a) (p b))
    (g : BitVec 4 → α) : p (ts4Circuit o g) = ts4Plain (fun x => p (g x)) := by
  have ha {β : Type} (l : List β) (f : β → α) :
      p (ts4Any o l f) = l.any (fun x => p (f x)) := by
    induction l with
    | nil => exact pb
    | cons x l ih =>
      change p (o.join (f x) (ts4Any o l f)) = _
      simp only [pj, ih, List.any_cons]
  have hl {β : Type} (l : List β) (f : β → α) :
      p (ts4All o l f) = l.all (fun x => p (f x)) := by
    induction l with
    | nil => exact pt
    | cons x l ih =>
      change p (o.meet (f x) (ts4All o l f)) = _
      simp only [pm, ih, List.all_cons]
  unfold ts4Circuit
  simp only [pj, pm, pd, pn, ha, hl]; rfl

private theorem ts4_project (v : Fin 256) (f : BitVec 4 → BitVec 256) :
    (ts4Circuit ts4VecOps f)[v.val] = ts4Plain (fun x x' => (f x)[v.val]) := by
  apply ts4_map_circuit ts4VecOps (fun a => a[v.val]) (g := f)
  · simp [ts4VecOps]
  · exact ts4Ones v
  · intro a
    simp [ts4VecOps]
  · intro a b
    simp [ts4VecOps]
  · intro a b
    simp [ts4VecOps]
  · intro a b
    simp [ts4VecOps, BitVec.getElem_xor]

private theorem ts4_byte_surj : ∀ f : Fin 8 → Bool,
    ∃ h : Fin 256, ∀ i : Fin 8, h.val.testBit i.val = f i := by decide

theorem ts4_gate_checked (g : BitVec 4 → Bool) : ts4Plain g = true := by
  obtain ⟨lo, hlo⟩ := ts4_byte_surj (fun i => g (BitVec.ofNat 4 i.val))
  obtain ⟨hi, hhi⟩ := ts4_byte_surj (fun i => g (BitVec.ofNat 4 (i.val + 8)))
  have ht : (fun x : BitVec 4 => (ts4Batch hi x)[lo.val]) = g := by
    funext x
    by_cases h : x.toNat < 8
    · have he := (ts4LoCol_spec lo ⟨x.toNat, h⟩).trans (hlo ⟨x.toNat, h⟩)
      simpa [ts4Batch, h] using he
    · have hb := x.isLt
      have hk : x.toNat - 8 < 8 := by omega
      have he := hhi ⟨x.toNat - 8, hk⟩
      change hi.val.testBit (x.toNat - 8) = g (BitVec.ofNat 4 (x.toNat - 8 + 8)) at he
      rw [Nat.sub_add_cancel (by omega : 8 ≤ x.toNat)] at he
      have he' : hi.val.testBit (x.toNat - 8) = g x := by simpa using he
      rw [ts4Batch, if_neg h, ← he']
      cases hi.val.testBit (x.toNat - 8)
      · simp
      · exact ts4Ones lo
  rw [← ht, ← ts4_project, ts4_batches_checked]
  exact ts4Ones lo

noncomputable def tsStar {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

def ts4Mask (i : Fin 4) := BitVec.ofNat 4 (2 ^ i.val)
def ts4Point (u : Fin 4 → Bool) (v : BitVec 4) (i : Fin 4) :=
  xor (u i) (v.getLsbD i.val)

private theorem ts4Zero : ∀ u, ts4Point u 0 = u := by decide
private theorem ts4Points : ∀ u z, ∃ v, ts4Point u v = z := by decide
private theorem ts4Mask_mem : ∀ i, ts4Mask i ∈ ts4Dirs := by decide
private theorem ts4Dirs_onto : ∀ d ∈ ts4Dirs, ∃ i, ts4Mask i = d := by decide
private theorem ts4Words_mem : ∀ v, v ∈ ts4Words := by decide
private theorem ts4Changed : ∀ u v i, ((v &&& ts4Mask i) != 0) = true →
    ts4Point u v i ≠ u i := by decide
private theorem ts4Toggle : ∀ u v i j, ts4Point u (v ^^^ ts4Mask i) j =
    (if j = i then !(ts4Point u v j) else ts4Point u v j) := by decide
private theorem ts4XEdge : ∀ a b c : Bool,
    xor (xor a c) (xor b c) = true ↔ a ≠ b := by decide

theorem ts4_cover_exists (g : (Fin 4 → Bool) → Bool) (u : Fin 4 → Bool)
    (hn : ∃ z, g z ≠ g u) :
    ∃ x, (tsStar g x).Nonempty ∧ ∀ i ∈ tsStar g x, ∀ z, g z ≠ g u →
      ∃ j, (j ∈ tsStar g x ∨ j ∈ tsStar g (flip x {i})) ∧ z j ≠ u j := by
  classical
  let q := fun v => xor (g (ts4Point u v)) (g u)
  have hq (v) : q v = true ↔ g (ts4Point u v) ≠ g u := by
    dsimp [q]
    cases g (ts4Point u v) <;> cases g u <;> decide
  have hq0 : q 0 = false := by
    change xor (g (ts4Point u 0)) (g u) = false
    rw [ts4Zero u]
    cases g u <;> rfl
  obtain ⟨z, hz⟩ := hn
  obtain ⟨v, hv⟩ := ts4Points u z
  have ha : ts4Words.any q = true := List.any_eq_true.mpr
    ⟨v, ts4Words_mem v, (hq v).2 (by rwa [hv])⟩
  have hm := ts4_gate_checked q
  unfold ts4Plain at hm
  rw [hq0, ha] at hm
  have hm' : ts4Roots.any (ts4RootOK q) = true := hm
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hm'
  have hsplit : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by decide
  obtain ⟨hne, hbranches⟩ := hsplit _ _ hr
  have hflip (v i) : ts4Point u (v ^^^ ts4Mask i) = flip (ts4Point u v) {i} := by
    funext j
    simp only [ts4Toggle, flip, Finset.mem_singleton]
  have hedge (v i) : ts4Edge q v (ts4Mask i) = true ↔ i ∈ tsStar g (ts4Point u v) := by
    simp only [ts4Edge, q, ts4XEdge, hflip, tsStar, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hhit (s w) (hh : ts4Hit q s w = true) :
      ∃ j, j ∈ tsStar g (ts4Point u s) ∧ ts4Point u w j ≠ u j := by
    obtain ⟨d, hd, he⟩ := List.any_eq_true.mp hh
    obtain ⟨hd', hb⟩ := List.mem_filter.mp hd
    obtain ⟨j, rfl⟩ := ts4Dirs_onto d hd'
    exact ⟨j, (hedge s j).1 he, ts4Changed u w j hb⟩
  refine ⟨ts4Point u r, ?_, ?_⟩
  · obtain ⟨d, hd, he⟩ := List.any_eq_true.mp hne
    obtain ⟨i, rfl⟩ := ts4Dirs_onto d hd
    exact ⟨i, (hedge r i).1 he⟩
  · intro i hi y hy
    have H := List.all_eq_true.mp hbranches (ts4Mask i) (ts4Mask_mem i)
    simp only [(hedge r i).2 hi, Bool.not_true, Bool.false_or] at H
    obtain ⟨w, rfl⟩ := ts4Points u y
    have K := List.all_eq_true.mp H w (ts4Words_mem w)
    simp only [(hq w).2 hy, Bool.not_true, Bool.false_or, Bool.or_eq_true] at K
    rcases K with K | K
    · obtain ⟨j, hj, hj'⟩ := hhit r w K
      exact ⟨j, Or.inl hj, hj'⟩
    · obtain ⟨j, hj, hj'⟩ := hhit (r ^^^ ts4Mask i) w K
      exact ⟨j, Or.inr (hflip r i ▸ hj), hj'⟩



end Problem
