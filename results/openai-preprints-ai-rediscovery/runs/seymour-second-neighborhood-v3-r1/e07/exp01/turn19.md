```lean
namespace Problem
namespace MinimalInsertion

open Matrix

noncomputable def mat {V : Type} [Fintype V] (r : V → V → Prop) : Matrix V V ℚ :=
  Matrix.of (fun i j => CloneFloor.coeff r i j)

def strict {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i, 0 < ((mat r) *ᵥ x) i

def noBoundary {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x : V → ℚ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
    ¬ (∀ i, 0 < ((mat r) *ᵥ x) i)

def obstruction (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
    Fintype.card V = n ∧ IsOriented r ∧ strict r

theorem minimal_order (hn : ¬ P) :
    ∃ n, obstruction n ∧ ∀ m < n, ¬ obstruction m := by
  classical
  have hex : ∃ n, obstruction n := by
    by_contra! h
    apply hn
    intro V _ _ r hr
    by_contra! bad
    apply h (Fintype.card V)
    refine ⟨V, inferInstance, inferInstance, r, rfl, hr, fun _ => 1,
      fun _ => one_pos, fun i => ?_⟩
    have hz : (0 : ℤ) < ∑ j, signedNeighbor r i j := by
      rw [signedNeighbor_row, sub_pos]
      exact_mod_cast bad i
    change 0 < ∑ j, (signedNeighbor r i j : ℚ) * 1
    simp only [mul_one]
    exact_mod_cast hz
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩

theorem boundary_of_minimal_order {V : Type} [Fintype V] [Nonempty V]
    {r : V → V → Prop} (hr : IsOriented r)
    (hmin : ∀ m < Fintype.card V, ¬ obstruction m) : noBoundary r := by
  classical
  intro x hx hzero hg
  obtain ⟨d,hd⟩ := hzero
  let s := Finset.univ.filter (fun i : V => 0 < x i)
  have mem (i : V) : i ∈ s ↔ 0 < x i := by simp [s]
  have hne : s.Nonempty := by
    by_contra h
    have he (i : V) : x i = 0 := by
      apply le_antisymm _ (hx i)
      exact le_of_not_gt (fun hi => h ⟨i, (mem i).mpr hi⟩)
    have h0 : x = 0 := funext he
    simpa [h0] using hg d
  letI : Nonempty (↥s) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hlt : Fintype.card (↥s) < Fintype.card V := by
    have hss : s ⊂ (Finset.univ : Finset V) := by
      apply lt_of_le_of_ne (Finset.subset_univ s)
      intro he
      have hh := (mem d).mp (he ▸ Finset.mem_univ d)
      exact hh.ne' hd
    simpa using Finset.card_lt_card hss
  let p : (↥s) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let R (a b : ↥s) := r (p a) (p b)
  have hR : IsOriented R :=
    ⟨fun a => hr.loopless (p a), fun {_ _} h => hr.asymmetric h⟩
  apply hmin (Fintype.card (↥s)) hlt
  refine ⟨↥s, inferInstance, inferInstance, R, rfl, hR, fun a => x (p a),
    fun a => (mem _).mp a.property, fun a => ?_⟩
  let f (j : V) := CloneFloor.coeff r (p a) j * x j
  have hcut : (∑ j ∈ s, f j) = ∑ j : V, f j := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro j _ hj
    have h0 : x j = 0 := le_antisymm (le_of_not_gt fun h => hj ((mem j).mpr h)) (hx j)
    simp [f, h0]
  have hattach : (∑ j : ↥s, f (p j)) = ∑ j ∈ s, f j := by
    change (∑ j ∈ s.attach, f j.val) = _
    exact Finset.sum_attach s f
  calc
    0 < ∑ j : V, f j := hg (p a)
    _ = ∑ j : ↥s, f (p j) := hcut.symm.trans hattach.symm
    _ ≤ ((mat R) *ᵥ (fun j => x (p j))) a := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_right _ (hx (p b))
      change (signedNeighbor r (p a) (p b) : ℚ) ≤ (signedNeighbor R a b : ℚ)
      exact_mod_cast PooledGlue.surviving_entry p r R (fun _ _ h => h) a b (fun _ h => h)

def insertArc {V : Type} (r : V → V → Prop) (u v i j : V) : Prop :=
  r i j ∨ i = u ∧ j = v

private theorem insert_oriented {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    {u v : V} (hne : u ≠ v) (hvu : ¬ r v u) : IsOriented (insertArc r u v) := by
  constructor
  · rintro i (h | ⟨ha,hb⟩)
    · exact hr.loopless i h
    · exact hne (ha.symm.trans hb)
  · intro i j hij hji
    rcases hij with hij | ⟨ha,hb⟩ <;> rcases hji with hji | ⟨hc,hd⟩
    · exact hr.asymmetric hij hji
    · exact hvu (by simpa only [hc,hd] using hij)
    · exact hvu (by simpa only [ha,hb] using hji)
    · exact hne (ha.symm.trans hd)

theorem extremal (hn : ¬ P) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      IsOriented r ∧ strict r ∧
      (∀ s : V → V → Prop, IsOriented s → noBoundary s) ∧
      ∀ u v, u ≠ v → ¬ r u v → ¬ r v u → ¬ strict (insertArc r u v) := by
  classical
  obtain ⟨n, ⟨V, inst, inh, r, hnV, hr, hs⟩, hm⟩ := minimal_order hn
  letI : Fintype V := inst
  letI : Nonempty V := inh
  let rel (A : Finset (V × V)) (i j : V) := (i,j) ∈ A
  let G := (Finset.univ : Finset (Finset (V × V))).filter
    (fun A => IsOriented (rel A) ∧ strict (rel A))
  have mem (A : Finset (V × V)) : A ∈ G ↔ IsOriented (rel A) ∧ strict (rel A) := by
    simp [G]
  let A₀ := Finset.univ.filter (fun q : V × V => r q.1 q.2)
  have he₀ : rel A₀ = r := by
    funext i j
    apply propext
    simp [rel, A₀]
  have h₀ : A₀ ∈ G := mem A₀ |>.mpr (by rw [he₀]; exact ⟨hr,hs⟩)
  obtain ⟨A, hA, best⟩ := Finset.exists_max_image G Finset.card ⟨A₀,h₀⟩
  obtain ⟨hO,hS⟩ := (mem A).mp hA
  refine ⟨V, inst, inh, rel A, hO, hS, ?_, ?_⟩
  · intro s h
    apply boundary_of_minimal_order h
    simpa only [hnV] using hm
  · intro u v hne huv hvu hstrict
    let C := insert (u,v) A
    have he : rel C = insertArc (rel A) u v := by
      funext i j
      apply propext
      change (i,j) ∈ insert (u,v) A ↔ (i,j) ∈ A ∨ i = u ∧ j = v
      simp only [Finset.mem_insert, Prod.mk.injEq, or_comm]
    have hc : C ∈ G := (mem C).mpr (by
      rw [he]
      exact ⟨insert_oriented hO hne hvu, hstrict⟩)
    have hnot : (u,v) ∉ A := huv
    have hlt : A.card < C.card := by simp [C, hnot]
    exact hlt.not_ge (best C hc)

private theorem reflect {V : Type} [Fintype V] {r : V → V → Prop}
    (hs : strict r) (hn : noBoundary r) (z : V → ℚ)
    (hz : ∀ i, 0 ≤ ((mat r) *ᵥ z) i) : ∀ i, 0 ≤ z i := by
  obtain ⟨x, hx, hg⟩ := hs
  intro i
  by_contra! hi
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun k => z k / x k) ⟨i, Finset.mem_univ _⟩
  let a := z j / x j
  have ha (k : V) : a ≤ z k / x k := hj k (Finset.mem_univ _)
  have han : a < 0 := (ha i).trans_lt (div_neg_of_neg_of_pos hi (hx i))
  apply hn (z - a • x)
  · intro k
    exact sub_nonneg.mpr ((le_div_iff₀ (hx k)).mp (ha k))
  · refine ⟨j, ?_⟩
    change z j - (z j / x j) * x j = 0
    rw [div_mul_cancel₀ _ (hx j).ne', sub_self]
  · intro k
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos han (hg k)).trans_le (hz k))

theorem inverse_of_strict {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} (hs : strict r) (hn : noBoundary r) :
    ∃ B : Matrix V V ℚ, mat r * B = 1 ∧ B * mat r = 1 ∧ ∀ i j, 0 ≤ B i j := by
  let M := mat r
  let f : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun x => M *ᵥ x
      map_add' := fun x y => by rw [Matrix.mulVec_add]
      map_smul' := fun c x => by simp only [Matrix.mulVec_smul, RingHom.id_apply] }
  have ker (w : V → ℚ) (hw : f w = 0) : w = 0 := by
    change M *ᵥ w = 0 at hw
    have hp := reflect hs hn w (fun i => by change 0 ≤ (M *ᵥ w) i; simp [hw])
    have hm := reflect hs hn (-w) (fun i => by
      change 0 ≤ (M *ᵥ (-w)) i
      simp [Matrix.mulVec_neg, hw])
    exact funext fun i => le_antisymm (neg_nonneg.mp (hm i)) (hp i)
  have hi : Function.Injective f := by
    intro x y h
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub, h, sub_self]))
  have hsur : Function.Surjective f := by
    first
    | exact LinearMap.injective_iff_surjective.mp hi
    | exact (LinearMap.injective_iff_surjective f).mp hi
    | exact?
  choose w hw using (fun j : V => hsur (Pi.single j 1 : V → ℚ))
  let B : Matrix V V ℚ := Matrix.of (fun i j => w j i)
  have hMB : M * B = 1 := by
    ext i j
    have ev := congrFun (hw j) i
    change (∑ k, M i k * w j k) = (Pi.single j 1 : V → ℚ) i at ev
    change (∑ k, M i k * w j k) = (1 : Matrix V V ℚ) i j
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using ev
  refine ⟨B,hMB,?_,?_⟩
  · have hl (j : V) : f ((B*M) *ᵥ (Pi.single j 1)) = f (Pi.single j 1) := by
      change M *ᵥ ((B*M) *ᵥ (Pi.single j 1)) = M *ᵥ (Pi.single j 1)
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMB, Matrix.one_mul]
    ext i j
    have ev := congrFun (hi (hl j)) i
    change (B*M) i ⬝ᵥ (Pi.single j (1 : ℚ)) = (Pi.single j 1 : V → ℚ) i at ev
    rw [dotProduct_single, mul_one] at ev
    simpa [M, Pi.single_apply, Matrix.one_apply, eq_comm] using ev
  · intro i j
    apply reflect hs hn (w j) _ i
    intro k
    change 0 ≤ f (w j) k
    rw [hw j]
    by_cases h : k = j <;> simp [h]

end MinimalInsertion
end Problem
```
