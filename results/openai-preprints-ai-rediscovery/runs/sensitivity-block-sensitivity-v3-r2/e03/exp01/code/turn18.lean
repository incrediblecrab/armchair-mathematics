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
    (ts4Circuit ts4VecOps f)[v.val] = ts4Plain (fun x => (f x)[v.val]) := by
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

private theorem ts_back {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {x : I → Bool} {i : I} (hi : i ∈ tsStar g x) :
    i ∈ tsStar g (flip x {i}) ∧ g (flip x {i}) = !(g x) := by
  classical
  have hn := (Finset.mem_filter.mp hi).2
  have hh : flip (flip x {i}) {i} = x := by
    funext j
    by_cases h : j = i <;> simp [flip, h]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [hh]
    exact Ne.symm hn
  · cases h : g x <;> cases k : g (flip x {i}) <;> simp_all

private theorem ts_endpoint_budget {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {w : I → Bool → ℕ} {p : Bool → ℕ}
    (hrow : ∀ z, (∑ j ∈ tsStar g z, w j (z j)) ≤ p (g z))
    {x : I → Bool} {i : I} (hi : i ∈ tsStar g x) :
    w i (!(x i)) ≤ p (!(g x)) := by
  classical
  obtain ⟨hb, hv⟩ := ts_back hi
  have hl := Finset.single_le_sum
    (f := fun j => w j (flip x {i} j)) (fun j _ => Nat.zero_le _) hb
  have H := hl.trans (hrow (flip x {i}))
  simpa only [flip, Finset.mem_singleton_self, if_true, hv] using H

theorem ts_two_step_bound {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (w : I → Bool → ℕ) (p : Bool → ℕ)
    (c : I → ℕ) (t : ℕ) (x : I → Bool) (D : Finset I)
    (hrow : ∀ z, (∑ j ∈ tsStar g z, w j (z j)) ≤ p (g z))
    (hcap : ∀ j, c j ≤ w j false * w j true)
    (hne : D.Nonempty) (hD : D ⊆ tsStar g x)
    (hcover : ∀ i ∈ D, t ≤ (∑ j ∈ D, c j) +
      ∑ j ∈ (tsStar g (flip x {i})).erase i, c j) :
    t ≤ p false * p true := by
  classical
  have hcw (z : I → Bool) (j : I) : c j ≤ w j (z j) * w j (!(z j)) := by
    cases z j <;> simpa [Nat.mul_comm] using hcap j
  obtain ⟨i, hi, hmax⟩ := D.exists_max_image (fun j => w j (!(x j))) hne
  let y := flip x {i}
  let E := (tsStar g y).erase i
  obtain ⟨hiy, hgy⟩ := ts_back (hD hi)
  have hgyi : g y = !(g x) := hgy
  have hfirst : (∑ j ∈ D, c j) ≤ p (g x) * w i (!(x i)) := calc
    _ ≤ ∑ j ∈ D, w j (x j) * w i (!(x i)) :=
      Finset.sum_le_sum fun j hj =>
        (hcw x j).trans (Nat.mul_le_mul_left _ (hmax j hj))
    _ = (∑ j ∈ D, w j (x j)) * w i (!(x i)) := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.sum_le_sum_of_subset_of_nonneg hD
      (fun _ _ _ => Nat.zero_le _)).trans (hrow x))
  have hsecond : (∑ j ∈ E, c j) ≤ p (g x) * ∑ j ∈ E, w j (y j) := calc
    _ ≤ ∑ j ∈ E, p (g x) * w j (y j) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := ts_endpoint_budget hrow (Finset.mem_of_mem_erase hj)
      change w j (!(y j)) ≤ p (!(g y)) at h
      rw [hgyi, Bool.not_not] at h
      simpa only [Nat.mul_comm] using (hcw y j).trans (Nat.mul_le_mul_left _ h)
    _ = _ := (Finset.mul_sum ..).symm
  have hy : w i (!(x i)) + (∑ j ∈ E, w j (y j)) ≤ p (g y) := by
    have he := Finset.sum_erase_add (tsStar g y) (fun j => w j (y j)) hiy
    calc
      _ = (∑ j ∈ E, w j (y j)) + w i (y i) := by simp [y, flip, Nat.add_comm]
      _ = _ := he
      _ ≤ _ := hrow y
  calc
    t ≤ _ := hcover i hi
    _ ≤ _ := Nat.add_le_add hfirst hsecond
    _ = p (g x) * (w i (!(x i)) + ∑ j ∈ E, w j (y j)) := (Nat.mul_add ..).symm
    _ ≤ p (g x) * p (g y) := Nat.mul_le_mul_left _ hy
    _ = _ := by rw [hgyi]; cases g x <;> simp [Nat.mul_comm]

def tsRow {I : Type} {J : I → Type} (x : Sigma J → Bool) (i : I) : J i → Bool :=
  fun j => x ⟨i, j⟩

def tsComp {I : Type} {J : I → Type} (g : (I → Bool) → Bool)
    (f : ∀ i, (J i → Bool) → Bool) (x : Sigma J → Bool) : Bool :=
  g (fun i => f i (tsRow x i))

theorem ts_comp_cover {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (x : Sigma J → Bool) (C : Finset I)
    (hC : ∀ z : I → Bool, g z ≠ tsComp g f x →
      ∃ i ∈ C, z i ≠ f i (tsRow x i)) :
    blockSensitivityAt (tsComp g f) x ≤
      ∑ i ∈ C, blockSensitivityAt (f i) (tsRow x i) := by
  classical
  let part (i : I) (B : Finset (Sigma J)) : Finset (J i) :=
    Finset.univ.filter fun j => (⟨i, j⟩ : Sigma J) ∈ B
  have hrow (B : Finset (Sigma J)) (i : I) :
      tsRow (flip x B) i = flip (tsRow x i) (part i B) := by
    funext j
    simp [tsRow, flip, part]
  apply Finset.sup_le
  intro S _
  split_ifs with hS
  · let K (i : I) := S.filter fun B =>
      f i (flip (tsRow x i) (part i B)) ≠ f i (tsRow x i)
    have hsub : S ⊆ C.biUnion K := by
      intro B hB
      obtain ⟨i, hi, hn⟩ := hC (fun i => f i (tsRow (flip x B) i)) (hS.2 B hB).2
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_filter.mpr ⟨hB, by simpa only [hrow] using hn⟩⟩
    have hbound (i : I) : (K i).card ≤ blockSensitivityAt (f i) (tsRow x i) := by
      have hsens {B : Finset (Sigma J)} (hb : B ∈ K i) :
          f i (flip (tsRow x i) (part i B)) ≠ f i (tsRow x i) :=
        (Finset.mem_filter.mp hb).2
      have hne {B : Finset (Sigma J)} (hb : B ∈ K i) : (part i B).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        apply hsens hb
        apply congrArg (f i)
        funext j
        simp [he, flip]
      have hd {A B : Finset (Sigma J)} (ha : A ∈ K i) (hb : B ∈ K i) (hn : A ≠ B) :
          Disjoint (part i A) (part i B) := by
        apply Finset.disjoint_left.mpr
        intro j hja hjb
        exact Finset.disjoint_left.mp
          (hS.1 A (Finset.mem_filter.mp ha).1 B (Finset.mem_filter.mp hb).1 hn)
          (Finset.mem_filter.mp hja).2 (Finset.mem_filter.mp hjb).2
      have hinj : Set.InjOn (part i) ↑(K i) := by
        intro A ha B hb he
        by_contra hn
        obtain ⟨j, hj⟩ := hne ha
        exact Finset.disjoint_left.mp (hd ha hb hn) hj (he ▸ hj)
      let T := (K i).image (part i)
      have hTd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B := by
        intro A ha B hb hn
        obtain ⟨a, hka, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hkb, rfl⟩ := Finset.mem_image.mp hb
        exact hd hka hkb (fun e => hn (congrArg (part i) e))
      have hTs : ∀ B ∈ T, B.Nonempty ∧ f i (flip (tsRow x i) B) ≠ f i (tsRow x i) := by
        intro B hb
        obtain ⟨b, hkb, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨hne hkb, hsens hkb⟩
      calc
        (K i).card = T.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ blockSensitivityAt (f i) (tsRow x i) := by
          unfold blockSensitivityAt
          apply Finset.le_sup_of_le (Finset.mem_univ T)
          simp only [if_pos (And.intro hTd hTs), le_refl]
    calc
      S.card ≤ (C.biUnion K).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ C, (K i).card := by apply Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => hbound i
  · exact Nat.zero_le _

noncomputable def tsFiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

theorem ts_le_fiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : sensitivityAt f x ≤ tsFiber f (f x) := by
  classical
  unfold tsFiber
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem ts_sens_comp {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (x : Sigma J → Bool) :
    sensitivityAt (tsComp g f) x =
      ∑ i ∈ tsStar g (fun k => f k (tsRow x k)), sensitivityAt (f i) (tsRow x i) := by
  classical
  let z := fun k => f k (tsRow x k)
  have he : tsStar (tsComp g f) x =
      (tsStar g z).sigma (fun i => tsStar (f i) (tsRow x i)) := by
    ext ⟨i,j⟩
    let x' := flip x ({⟨i,j⟩} : Finset (Sigma J))
    let z' := fun k => f k (tsRow x' k)
    have hsame : tsRow x' i = flip (tsRow x i) {j} := by
      funext l
      simp [x', tsRow, flip]
    have hother (k : I) (hk : k ≠ i) : z' k = z k := by
      apply congrArg (f k)
      funext l
      have hn : (⟨k,l⟩ : Sigma J) ≠ ⟨i,j⟩ := fun e => hk (congrArg Sigma.fst e)
      simp [x', tsRow, flip, hn]
    rw [Finset.mem_sigma]
    simp only [tsStar, Finset.mem_filter, Finset.mem_univ, true_and]
    change (g z' ≠ g z) ↔
      (g (flip z {i}) ≠ g z) ∧ f i (flip (tsRow x i) {j}) ≠ z i
    have hz : z' i = f i (flip (tsRow x i) {j}) := congrArg (f i) hsame
    by_cases h : z' i = z i
    · have hzz : z' = z := by
        funext k
        by_cases hk : k = i
        · subst k
          exact h
        · exact hother k hk
      simp [← hz, hzz]
    · have hbit : z' i = !(z i) := by
        cases u : z' i <;> cases v : z i <;> simp_all
      have hzz : z' = flip z {i} := by
        funext k
        by_cases hk : k = i
        · subst k
          simpa [flip] using hbit
        · simpa [flip, hk] using hother k hk
      simpa only [← hz, ne_eq, not_false_eq_true, h, and_true] using
        (show (g z' ≠ g z) ↔ g (flip z {i}) ≠ g z by rw [hzz])
  simpa only [tsStar, sensitivityAt, Finset.card_sigma, z] using congrArg Finset.card he

theorem ts_comp_row_budget {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (honto : ∀ i, Function.Surjective (f i)) (z : I → Bool) :
    (∑ i ∈ tsStar g z, tsFiber (f i) (z i)) ≤ tsFiber (tsComp g f) (g z) := by
  classical
  have hex (i : I) : ∃ v, f i v = z i ∧ tsFiber (f i) (z i) = sensitivityAt (f i) v := by
    obtain ⟨v, hv⟩ := honto i (z i)
    let T := Finset.univ.filter fun u => f i u = z i
    have hT : T.Nonempty := ⟨v, by simp [T, hv]⟩
    obtain ⟨y, hy, hm⟩ := T.exists_max_image (sensitivityAt (f i)) hT
    exact ⟨y, (Finset.mem_filter.mp hy).2, le_antisymm (Finset.sup_le hm) (Finset.le_sup hy)⟩
  choose r hr hs using hex
  let x : Sigma J → Bool := fun u => r u.1 u.2
  have hrows : (fun i => f i (tsRow x i)) = z := funext hr
  have he := ts_sens_comp g f x
  rw [hrows] at he
  calc
    _ = ∑ i ∈ tsStar g z, sensitivityAt (f i) (tsRow x i) :=
      Finset.sum_congr rfl fun i _ => hs i
    _ = sensitivityAt (tsComp g f) x := he.symm
    _ ≤ tsFiber (tsComp g f) (tsComp g f x) := ts_le_fiber _ _
    _ = _ := congrArg (tsFiber (tsComp g f)) (congrArg g hrows)

def tsProduct {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Prop :=
  ∀ x, blockSensitivityAt f x ≤ tsFiber f false * tsFiber f true

private theorem ts_union_budget {I : Type} [DecidableEq I] (D E : Finset I) (c : I → ℕ) :
    (∑ j ∈ D ∪ E, c j) ≤ (∑ j ∈ D, c j) + (∑ j ∈ E, c j) := by
  have hd : Disjoint D (E \ D) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact (Finset.mem_sdiff.mp hk).2 hj
  have he : D ∪ E = D ∪ (E \ D) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he, Finset.sum_union hd]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset : E \ D ⊆ E) (fun _ _ _ => Nat.zero_le _)) _

theorem ts_product_closed4 {J : Fin 4 → Type} [∀ i, Fintype (J i)]
    (g : (Fin 4 → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (honto : ∀ i, Function.Surjective (f i)) (hc : ∀ i, tsProduct (f i)) :
    tsProduct (tsComp g f) := by
  classical
  intro x
  let u := fun i => f i (tsRow x i)
  let c := fun i => blockSensitivityAt (f i) (tsRow x i)
  by_cases hn : ∃ z, g z ≠ g u
  · obtain ⟨r, hne, hcov⟩ := ts4_cover_exists g u hn
    let D := tsStar g r
    apply ts_two_step_bound g (fun i => tsFiber (f i)) (tsFiber (tsComp g f)) c
      (blockSensitivityAt (tsComp g f) x) r D (ts_comp_row_budget g f honto)
      (fun i => hc i (tsRow x i)) hne (fun _ hj => hj)
    intro i hi
    let E := (tsStar g (flip r {i})).erase i
    have hC : ∀ z, g z ≠ tsComp g f x → ∃ j ∈ D ∪ E, z j ≠ f j (tsRow x j) := by
      intro z hz
      obtain ⟨j, hj, hd⟩ := hcov i hi z hz
      refine ⟨j, Finset.mem_union.mpr ?_, hd⟩
      rcases hj with hj | hj
      · exact Or.inl hj
      · by_cases e : j = i
        · subst j
          exact Or.inl hi
        · exact Or.inr (Finset.mem_erase.mpr ⟨e, hj⟩)
    have hb := (ts_comp_cover g f x (D ∪ E) hC).trans (ts_union_budget D E c)
    refine hb.trans (Nat.add_le_add_left ?_ _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simpa only [E, Finset.mem_erase] using hj
    · intros
      exact Nat.zero_le _
  · have H := ts_comp_cover g f x ∅ (by
      intro z hz
      exact False.elim (hn ⟨z, hz⟩))
    simp only [Finset.sum_empty] at H
    exact H.trans (Nat.zero_le _)

theorem ts_product_square {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h : tsProduct f) : blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  have hf (b : Bool) : tsFiber f b ≤ sensitivity f := by
    apply Finset.sup_le
    intro x _
    exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  simpa only [pow_two] using (h x).trans (Nat.mul_le_mul (hf false) (hf true))

structure TsGate where
  vars : Type
  fin : Fintype vars
  run : (vars → Bool) → Bool

def tsLeaf : TsGate := ⟨Unit, inferInstance, fun x => x ()⟩

def tsNode (g : (Fin 4 → Bool) → Bool) (f : Fin 4 → TsGate) : TsGate :=
  letI : ∀ i, Fintype (f i).vars := fun i => (f i).fin
  ⟨Σ i, (f i).vars, inferInstance, tsComp g (fun i => (f i).run)⟩

inductive TsFormula : TsGate → Prop where
  | leaf : TsFormula tsLeaf
  | node (g : (Fin 4 → Bool) → Bool) (hg : Function.Surjective g)
      (f : Fin 4 → TsGate) (sub : ∀ i, TsFormula (f i)) : TsFormula (tsNode g f)

private theorem ts_leaf_product : @tsProduct tsLeaf.vars tsLeaf.fin tsLeaf.run := by
  classical
  let f : (Unit → Bool) → Bool := fun x => x ()
  change tsProduct f
  have hl (b : Bool) : 1 ≤ tsFiber f b := by
    have h := ts_le_fiber f (fun _ => b)
    have he : sensitivityAt f (fun _ => b) = 1 := by
      cases b <;> simp [f, sensitivityAt, flip]
    exact he ▸ h
  intro x
  have hb : blockSensitivityAt f x ≤ 1 := by
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro S _
    split_ifs with hs
    · have hsub : S ⊆ {({()} : Finset Unit)} := by
        intro B hB
        apply Finset.mem_singleton.mpr
        obtain ⟨j, hj⟩ := (hs.2 B hB).1
        cases j
        ext i
        cases i
        simp [hj]
      simpa using Finset.card_le_card hsub
    · decide
  exact hb.trans (by simpa using Nat.mul_le_mul (hl false) (hl true))

theorem ts_formula_product {F : TsGate} (h : TsFormula F) :
    Function.Surjective F.run ∧ @tsProduct F.vars F.fin F.run := by
  induction h with
  | leaf =>
    exact ⟨fun b => ⟨fun _ => b, rfl⟩, ts_leaf_product⟩
  | node g hg f _ ih =>
    letI : ∀ i, Fintype (f i).vars := fun i => (f i).fin
    constructor
    · intro b
      obtain ⟨z, hz⟩ := hg b
      choose rows hrows using fun i => (ih i).1 (z i)
      refine ⟨fun u => rows u.1 u.2, ?_⟩
      change g (fun i => (f i).run (rows i)) = b
      rw [funext hrows, hz]
    · exact ts_product_closed4 g (fun i => (f i).run) (fun i => (ih i).1) (fun i => (ih i).2)

theorem ts_formula_square {F : TsGate} (h : TsFormula F) :
    @blockSensitivity F.vars F.fin F.run ≤ (@sensitivity F.vars F.fin F.run) ^ 2 :=
  @ts_product_square F.vars F.fin F.run (ts_formula_product h).2



end Problem
