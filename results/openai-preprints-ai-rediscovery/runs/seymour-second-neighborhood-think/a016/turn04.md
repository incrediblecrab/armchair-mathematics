```lean
namespace DegreeFive

set_option maxHeartbeats 1000000 in
theorem finite_core_of_bad_minimum {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V) (d : ℕ)
    (hdeg : (firstNeighbors r v).card = d)
    (hmin : ∀ u, d ≤ (firstNeighbors r u).card)
    (hroot : (secondNeighbors r v).card < d)
    (hchild : ∀ u ∈ firstNeighbors r v,
      (secondNeighbors r u).card < (firstNeighbors r u).card) :
    ∃ N : (Fin d ⊕ Fin (d - 1)) → Finset (Fin d ⊕ Fin (d - 1)),
      (∀ x y, y ∈ N x → x ∉ N y) ∧
      ∀ i : Fin d,
        let F := N (Sum.inl i)
        let S := F.biUnion N \ F
        d ≤ F.card ∧ S.card < F.card ∧
          ∀ t ∈ F, S.card + d < F.card + (N t).card := by
  classical
  let A := firstNeighbors r v
  let B := secondNeighbors r v
  let X := Fin d ⊕ Fin (d - 1)
  have hA : A.card = d := hdeg
  have hB : B.card < d := hroot
  let f : Fin d ≃ ↥A := Fintype.equivOfCardEq (by simpa using hA.symm)
  let g : Fin B.card ≃ ↥B := Fintype.equivOfCardEq (by simp)
  let live : X → Prop := Sum.elim (fun _ => True) (fun j => j.val < B.card)
  let p : X → V := Sum.elim (fun i => (f i).val)
    (fun j => if h : j.val < B.card then (g ⟨j.val, h⟩).val else v)
  have fm {x y : V} : y ∈ firstNeighbors r x ↔ r x y := by simp [firstNeighbors]
  have sm {x y : V} : y ∈ secondNeighbors r x ↔
      y ≠ x ∧ ¬ r x y ∧ ∃ k, r x k ∧ r k y := by simp [secondNeighbors]
  have pA (i : Fin d) : r v (p (.inl i)) := fm.mp (f i).property
  have pg (j : Fin (d - 1)) (hj : j.val < B.card) :
      p (.inr j) = (g ⟨j.val, hj⟩).val := dif_pos hj
  have pB (j : Fin (d - 1)) (hj : j.val < B.card) : ¬ r v (p (.inr j)) := by
    rw [pg j hj]
    exact (sm.mp (g ⟨j.val, hj⟩).property).2.1
  have inj {x y : X} (hx : live x) (hy : live y) (he : p x = p y) : x = y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (f.injective (Subtype.ext he))
      | inr j => exact (pB j hy (by rw [← he]; exact pA i)).elim
    | inr i =>
      cases y with
      | inl j => exact (pB i hx (by rw [he]; exact pA j)).elim
      | inr j =>
        rw [pg i hx, pg j hy] at he
        have e : (⟨i.val, hx⟩ : Fin B.card) = ⟨j.val, hy⟩ :=
          g.injective (Subtype.ext he)
        have ev : i.val = j.val := congrArg (fun k : Fin B.card => k.val) e
        exact congrArg Sum.inr (show i = j from Fin.ext ev)
  have represent (z : V) (hz : z ∈ A ∨ z ∈ B) : ∃ q : X, live q ∧ p q = z := by
    rcases hz with h | h
    · refine ⟨.inl (f.symm ⟨z, h⟩), trivial, ?_⟩
      exact congrArg Subtype.val (f.apply_symm_apply ⟨z, h⟩)
    · let k := g.symm ⟨z, h⟩
      have hk : k.val < B.card := k.isLt
      let j : Fin (d - 1) := ⟨k.val, by omega⟩
      have hj : j.val < B.card := hk
      refine ⟨.inr j, hj, ?_⟩
      rw [pg j hj]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨z, h⟩)
  let N (x : X) := Finset.univ.filter fun y : X => live x ∧ live y ∧ r (p x) (p y)
  have edge {x y : X} : y ∈ N x ↔ live x ∧ live y ∧ r (p x) (p y) := by simp [N]
  have count {s : Finset X} (hs : ∀ q ∈ s, live q) : (s.image p).card = s.card := by
    have h : Set.InjOn p (↑s : Set X) :=
      fun _ hx _ hy e => inj (hs _ hx) (hs _ hy) e
    exact Finset.card_image_iff.mpr h
  have liveN (x : X) : ∀ q ∈ N x, live q := fun _ h => (edge.mp h).2.1
  have subN (x : X) : (N x).image p ⊆ firstNeighbors r (p x) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact fm.mpr (edge.mp hq).2.2
  refine ⟨N, fun x y h k => hr.asymmetric (edge.mp h).2.2 (edge.mp k).2.2, ?_⟩
  intro i
  let a : X := Sum.inl i
  let S := (N a).biUnion N \ N a
  change d ≤ (N a).card ∧ S.card < (N a).card ∧
    ∀ t ∈ N a, S.card + d < (N a).card + (N t).card
  have ha : live a := trivial
  have full : (N a).image p = firstNeighbors r (p a) := by
    refine le_antisymm (subN a) ?_
    intro z hz
    have haz := fm.mp hz
    have ball : z ∈ A ∨ z ∈ B := by
      by_cases h : r v z
      · exact Or.inl (fm.mpr h)
      · have hn : z ≠ v := fun e => hr.asymmetric (pA i) (e ▸ haz)
        exact Or.inr (sm.mpr ⟨hn, h, p a, pA i, haz⟩)
    obtain ⟨q, hq, e⟩ := represent z ball
    exact Finset.mem_image.mpr ⟨q, edge.mpr ⟨ha, hq, by rwa [e]⟩, e⟩
  have ca : (N a).card = (firstNeighbors r (p a)).card := by
    rw [← full, count (liveN a)]
  have liveS : ∀ q ∈ S, live q := by
    intro q hq
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq).1
    exact liveN k q hk
  have subS : S.image p ⊆ secondNeighbors r (p a) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpath, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨k, hak, hkq⟩ := Finset.mem_biUnion.mp hpath
    have e₁ := (edge.mp hak).2.2
    have e₂ := (edge.mp hkq).2.2
    exact sm.mpr ⟨fun e => hr.asymmetric e₁ (e ▸ e₂),
      fun h => hn (edge.mpr ⟨ha, liveS q hq, h⟩), p k, e₁, e₂⟩
  have hle := Finset.card_le_card subS
  rw [count liveS] at hle
  have gap : (secondNeighbors r (p a)).card < (N a).card := by
    rw [ca]
    exact hchild _ (fm.mpr (pA i))
  refine ⟨by rw [ca]; exact hmin _, lt_of_le_of_lt hle gap, ?_⟩
  intro t ht
  have rest : firstNeighbors r (p t) \ (N t).image p ⊆
      secondNeighbors r (p a) \ S.image p := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
    have htz := fm.mp hz₁
    have outside (q : X) (hq : live q) : p q ≠ z := by
      intro e
      exact hz₂ (Finset.mem_image.mpr
        ⟨q, edge.mpr ⟨liveN a t ht, hq, by rwa [e]⟩, e⟩)
    refine Finset.mem_sdiff.mpr ⟨sm.mpr ⟨(outside a ha).symm, ?_, p t,
      (edge.mp ht).2.2, htz⟩, ?_⟩
    · intro h
      have hm : z ∈ (N a).image p := by rw [full]; exact fm.mpr h
      obtain ⟨q, hq, e⟩ := Finset.mem_image.mp hm
      exact outside q (liveN a q hq) e
    · intro h
      obtain ⟨q, hq, e⟩ := Finset.mem_image.mp h
      exact outside q (liveS q hq) e
  have hc := Finset.card_le_card rest
  rw [Finset.card_sdiff_of_subset (subN t), Finset.card_sdiff_of_subset subS,
    count (liveN t), count liveS] at hc
  have htmin := hmin (p t)
  omega

namespace FiveCore

abbrev X := Fin 5 ⊕ Fin 4
abbrev E := X → X → Bool

def five (p : Fin 5 → Prop) : Prop := p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4
def four (p : Fin 4 → Prop) : Prop := p 0 ∧ p 1 ∧ p 2 ∧ p 3
def nine (p : X → Prop) : Prop := five (fun i => p (.inl i)) ∧ four (fun j => p (.inr j))

private theorem fiveI {p} (h : ∀ i, p i) : five p := ⟨h _, h _, h _, h _, h _⟩
private theorem fourI {p} (h : ∀ i, p i) : four p := ⟨h _, h _, h _, h _⟩
private theorem nineI {p} (h : ∀ i, p i) : nine p :=
  ⟨fiveI (fun _ => h _), fourI (fun _ => h _)⟩

def addBit (b : Bool) (z : BitVec 9) : BitVec 9 :=
  z ||| (if b then ((z <<< 1) ||| 1) else 0)

def c5 (f : Fin 5 → Bool) : BitVec 9 :=
  addBit (f 4) (addBit (f 3) (addBit (f 2) (addBit (f 1) (addBit (f 0) 0))))

def c9 (f : X → Bool) : BitVec 9 :=
  addBit (f (.inr 3)) (addBit (f (.inr 2)) (addBit (f (.inr 1))
    (addBit (f (.inr 0)) (c5 (fun i => f (.inl i))))))

def mask (n : ℕ) : BitVec 9 := BitVec.ofNat 9 (2^n - 1)

def pack (f : Fin 5 → Bool) : BitVec 5 :=
  BitVec.ofBool (f 0) ++ BitVec.ofBool (f 1) ++ BitVec.ofBool (f 2) ++
  BitVec.ofBool (f 3) ++ BitVec.ofBool (f 4)

def keyA (e : E) (i : Fin 5) : BitVec 27 :=
  (c5 (fun j => e (.inl i) (.inl j)) ++ c5 (fun j => e (.inl j) (.inl i))) ++
    c9 (e (.inl i))

def keyB (e : E) (j : Fin 4) : BitVec 10 :=
  pack (fun i => e (.inl i) (.inr j)) ++ pack (fun i => e (.inr j) (.inl i))

def sorted5 {w : ℕ} (f : Fin 5 → BitVec w) : Prop :=
  f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ f 3 ≤ f 4

def sorted4 {w : ℕ} (f : Fin 4 → BitVec w) : Prop :=
  f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3

def pays (f s t : BitVec 9) : Prop :=
  ((t &&& 16) ≠ 0 ∨ s < (f >>> 1)) ∧
  ((t &&& 8) ≠ 0 ∨ s < (f >>> 2)) ∧
  ((t &&& 4) ≠ 0 ∨ s < (f >>> 3)) ∧
  ((t &&& 2) ≠ 0 ∨ s < (f >>> 4)) ∧
  ((t &&& 1) ≠ 0 ∨ s < (f >>> 5))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sorted_impossible (e : E) (s : Fin 5 → X → Bool)
    (a : sorted5 (keyA e)) (b : sorted4 (keyB e))
    (orient : nine fun i => nine fun j => e i j = true → e j i = false)
    (rows : five fun i =>
      let f := e (.inl i)
      (c9 f &&& 16) ≠ 0 ∧ c9 (s i) < c9 f ∧
      (nine fun j => f j = true → s i j = false ∧
        nine (fun k => e j k = true → (f k || s i k) = true)) ∧
      four (fun j => f (.inr j) = true → pays (c9 f) (c9 (s i)) (c9 (e (.inr j))))) :
    False := by
  simp only [nine, five, four, sorted5, sorted4, keyA, keyB, pack, c9, c5, addBit, pays]
    at a b orient rows
  bv_decide (config := { timeout := 1000 })

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c5_spec : ∀ f : Fin 5 → Bool,
    c5 f = mask ((Finset.univ.filter fun i => f i = true).card) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c9_spec : ∀ f : X → Bool,
    c9 f = mask ((Finset.univ.filter fun i => f i = true).card) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem numeric :
    (∀ f s : Fin 10, 5 ≤ f.val → s.val < f.val →
      (mask f.val &&& 16) ≠ 0 ∧ mask s.val < mask f.val) ∧
    (∀ f s t : Fin 10, s.val + 5 < f.val + t.val →
      pays (mask f.val) (mask s.val) (mask t.val)) := by
  unfold pays
  decide

private theorem invariant {T : Type} [Fintype T] [DecidableEq T]
    (c : (T → Bool) → BitVec 9)
    (hc : ∀ f, c f = mask ((Finset.univ.filter fun i => f i = true).card))
    (p : T ≃ T) (f : T → Bool) : c (fun j => f (p j)) = c f := by
  let t := Finset.univ.filter fun i => f i = true
  have he : (Finset.univ.filter fun j => f (p j) = true) = t.map p.symm.toEmbedding := by
    ext j
    constructor
    · intro h
      have hh := (Finset.mem_filter.mp h).2
      exact Finset.mem_map.mpr ⟨p j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩,
        p.symm_apply_apply _⟩
    · intro h
      obtain ⟨k, hk, ek⟩ := Finset.mem_map.mp h
      change p.symm k = j at ek
      subst j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hk).2⟩
  rw [hc, hc f, he, Finset.card_map]

private theorem sort_exists {n : ℕ} (f : Fin n → ℕ) :
    ∃ a : Equiv.Perm (Fin n), Monotone (fun i => f (a i)) := by
  exact ⟨Tuple.sort f, Tuple.monotone_sort f⟩

private theorem mono5 {w : ℕ} {f : Fin 5 → BitVec w} (h : Monotone fun i => (f i).toNat) :
    sorted5 f :=
  ⟨h (by decide : (0 : Fin 5) ≤ 1), h (by decide : (1 : Fin 5) ≤ 2),
   h (by decide : (2 : Fin 5) ≤ 3), h (by decide : (3 : Fin 5) ≤ 4)⟩

private theorem mono4 {w : ℕ} {f : Fin 4 → BitVec w} (h : Monotone fun i => (f i).toNat) :
    sorted4 f :=
  ⟨h (by decide : (0 : Fin 4) ≤ 1), h (by decide : (1 : Fin 4) ≤ 2),
   h (by decide : (2 : Fin 4) ≤ 3)⟩

set_option maxHeartbeats 2000000 in
theorem no_five_core (N : X → Finset X)
    (ori : ∀ x y, y ∈ N x → x ∉ N y)
    (row : ∀ i : Fin 5,
      let F := N (Sum.inl i)
      let S := F.biUnion N \ F
      5 ≤ F.card ∧ S.card < F.card ∧
        ∀ t ∈ F, S.card + 5 < F.card + (N t).card) : False := by
  let raw : E := fun x y => decide (y ∈ N x)
  obtain ⟨a, ha⟩ := sort_exists fun i => (keyA raw i).toNat
  let p₀ : X ≃ X := Equiv.sumCongr a (Equiv.refl _)
  let e₀ : E := fun x y => raw (p₀ x) (p₀ y)
  obtain ⟨b, hb⟩ := sort_exists fun j => (keyB e₀ j).toNat
  let p : X ≃ X := Equiv.sumCongr a b
  let e : E := fun x y => raw (p x) (p y)
  let T (x : X) := (N x).biUnion N \ N x
  let s (i : Fin 5) (y : X) := decide (p y ∈ T (p (.inl i)))
  have ka (i : Fin 5) : keyA e i = keyA raw (a i) := by
    have h₁ := invariant c5 c5_spec a (fun j => raw (.inl (a i)) (.inl j))
    have h₂ := invariant c5 c5_spec a (fun j => raw (.inl j) (.inl (a i)))
    have h₃ := invariant c9 c9_spec p (raw (.inl (a i)))
    unfold keyA
    change (_ ++ _) ++ _ = (_ ++ _) ++ _
    exact congrArg₂ (fun (l : BitVec 18) (r : BitVec 9) => l ++ r)
      (congrArg₂ (fun (l r : BitVec 9) => l ++ r) h₁ h₂) h₃
  have kb (j : Fin 4) : keyB e j = keyB e₀ (b j) := rfl
  have q (z : Finset X) :
      c9 (fun j => decide (p j ∈ z)) = mask z.card := by
    have hz : (Finset.univ.filter (fun j : X => decide (j ∈ z) = true)) = z := by
      ext j; simp
    calc
      _ = c9 (fun j => decide (j ∈ z)) := invariant c9 c9_spec p _
      _ = mask z.card := by rw [c9_spec, hz]
  let num (z : Finset X) : Fin 10 := ⟨z.card, by
    have h := Finset.card_le_univ z
    have h' : Fintype.card X = 9 := by decide
    omega⟩
  apply sorted_impossible e s
  · apply mono5
    intro i j hij
    simpa only [ka] using (show (keyA raw (a i)).toNat ≤ (keyA raw (a j)).toNat from ha hij)
  · apply mono4
    intro i j hij
    exact hb hij
  · apply nineI
    intro i
    apply nineI
    intro j h
    change decide (p i ∈ N (p j)) = false
    exact decide_eq_false (ori _ _ (of_decide_eq_true h))
  · apply fiveI
    intro i
    let x := p (Sum.inl i)
    have h := row (a i)
    change 5 ≤ (N x).card ∧ (T x).card < (N x).card ∧
      ∀ t ∈ N x, (T x).card + 5 < (N x).card + (N t).card at h
    have hf (u : X) : c9 (e u) = mask (N (p u)).card := q _
    have hs : c9 (s i) = mask (T x).card := q _
    have hn := numeric.1 (num (N x)) (num (T x)) h.1 h.2.1
    dsimp only
    rw [hf, hs]
    refine ⟨hn.1, hn.2, nineI (fun j hj => ?_), fourI (fun j hj => ?_)⟩
    · have hmem : p j ∈ N x := of_decide_eq_true hj
      refine ⟨decide_eq_false (fun hT => (Finset.mem_sdiff.mp hT).2 hmem), nineI ?_⟩
      intro k hk
      have hpath : p k ∈ (N x).biUnion N :=
        Finset.mem_biUnion.mpr ⟨p j, hmem, of_decide_eq_true hk⟩
      by_cases hdir : p k ∈ N x
      · have : e (.inl i) k = true := decide_eq_true hdir
        simp [this]
      · have : s i k = true := decide_eq_true (Finset.mem_sdiff.mpr ⟨hpath, hdir⟩)
        simp [this]
    · rw [hf]
      exact numeric.2 (num (N x)) (num (T x)) (num (N (p (.inr j))))
        (h.2.2 _ (of_decide_eq_true hj))

end FiveCore

/-- If the minimum outdegree is five, every vertex attaining it either
satisfies Seymour's inequality or points to a vertex that does. -/
theorem witness_at_or_next_to_minimum_five {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hdeg : (firstNeighbors r v).card = 5)
    (hmin : ∀ u, 5 ≤ (firstNeighbors r u).card) :
    ∃ w, (w = v ∨ w ∈ firstNeighbors r v) ∧
      (firstNeighbors r w).card ≤ (secondNeighbors r w).card := by
  classical
  by_contra hn
  have bad (w : V) (hw : w = v ∨ w ∈ firstNeighbors r v) :
      (secondNeighbors r w).card < (firstNeighbors r w).card :=
    lt_of_not_ge fun h => hn ⟨w, hw, h⟩
  obtain ⟨N, ho, hrow⟩ := finite_core_of_bad_minimum r hr v 5 hdeg hmin
    (by simpa only [hdeg] using bad v (Or.inl rfl))
    (fun u hu => bad u (Or.inr hu))
  exact FiveCore.no_five_core N ho hrow

end DegreeFive
```
