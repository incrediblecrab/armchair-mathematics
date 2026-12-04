```lean
namespace GridResolution

noncomputable def exits {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private def Code {C : Type} (z : C × Bool → Bool) : Prop :=
  ∃ c : C, ∀ e : C × Bool, z e = decide (e.1 = c)

private noncomputable def readGrid {R C : Type}
    (z : R × (C × Bool) → Bool) : Bool :=
  decide (∃ r : R, Code (fun e => z (r, e)))

private theorem read_true {R C : Type} (z : R × (C × Bool) → Bool) :
    readGrid z = true ↔ ∃ r : R, Code (fun e => z (r, e)) := by
  simp [readGrid]

private theorem read_zero (R C : Type) :
    readGrid (fun _ : R × (C × Bool) => false) = false := by
  classical
  have h : ¬ ∃ _r : R, Code (fun _ : C × Bool => false) := by
    rintro ⟨_, c, hc⟩
    simpa using hc (c, false)
  simp [readGrid, h]

private theorem unique_repair {C : Type} (z : C × Bool → Bool)
    {p q : C × Bool}
    (hp : Code (fun e => if e = p then !(z e) else z e))
    (hq : Code (fun e => if e = q then !(z e) else z e)) : p = q := by
  classical
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  have hb : (!p.2) ≠ p.2 := by cases p.2 <;> decide
  have agree (j : C) (hj : j ≠ q.1) : decide (j = c) = decide (j = d) := by
    let e : C × Bool := (j, !p.2)
    have ep : e ≠ p := fun h => hb (congrArg Prod.snd h)
    have eq' : e ≠ q := fun h => hj (congrArg Prod.fst h)
    have h₁ : z e = decide (j = c) := by
      simpa only [if_neg ep] using hc e
    have h₂ : z e = decide (j = d) := by
      simpa only [if_neg eq'] using hd e
    exact h₁.symm.trans h₂
  have hcd : c = d := by
    by_contra h
    by_cases hj : c = q.1
    · have hdq : d ≠ q.1 := fun e => h (hj.trans e.symm)
      simpa [Ne.symm h] using agree d hdq
    · simpa [h] using agree c hj
  subst d
  by_contra hpq
  have h₁ : !(z p) = decide (p.1 = c) := by simpa using hc p
  have h₂ : z p = decide (p.1 = c) := by simpa [hpq] using hd p
  have hh := h₁.trans h₂.symm
  cases h : z p <;> simp [h] at hh

private theorem grid_cost {R C : Type} [Fintype R] [Fintype C]
    (x : R × (C × Bool) → Bool) :
    (exits readGrid x).card ≤
      (if readGrid x then 2 * Fintype.card C else Fintype.card R) := by
  classical
  let T := exits readGrid x
  have keep (k : R × (C × Bool)) (r : R) (hr : r ≠ k.1) :
      (fun e => flip x {k} (r, e)) = (fun e => x (r, e)) := by
    funext e
    have h : (r,e) ≠ k := fun he => hr (congrArg Prod.fst he)
    simp [flip, h]
  have cross (k : T) : readGrid (flip x {k.val}) ≠ readGrid x :=
    (Finset.mem_filter.mp k.property).2
  change T.card ≤ _
  cases hx : readGrid x with
  | false =>
    have repair (k : T) :
        Code (fun e => if e = k.val.2 then !(x (k.val.1,e)) else x (k.val.1,e)) := by
      have hy : readGrid (flip x {k.val}) = true := by simpa [hx] using cross k
      obtain ⟨r, hr⟩ := (read_true _).mp hy
      have he : r = k.val.1 := by
        by_contra h
        rw [keep k.val r h] at hr
        have h' : readGrid x = true := (read_true _).mpr ⟨r, hr⟩
        simp [hx] at h'
      subst r
      rcases k with ⟨⟨r,p⟩,hk⟩
      simpa [flip] using hr
    have inj : Function.Injective (fun k : T => k.val.1) := by
      intro a b hab
      change a.val.1 = b.val.1 at hab
      apply Subtype.ext
      apply Prod.ext hab
      have hb := repair b
      rw [← hab] at hb
      exact unique_repair _ (repair a) hb
    simpa using Fintype.card_le_of_injective _ inj
  | true =>
    obtain ⟨r, hr⟩ := (read_true _).mp hx
    have row (k : T) : k.val.1 = r := by
      by_contra h
      have h' : Code (fun e => flip x {k.val} (r,e)) := by
        rw [keep k.val r (Ne.symm h)]
        exact hr
      have hy : readGrid (flip x {k.val}) = true := (read_true _).mpr ⟨r,h'⟩
      exact cross k (hy.trans hx.symm)
    have inj : Function.Injective (fun k : T => k.val.2) := by
      intro a b hab
      exact Subtype.ext (Prod.ext ((row a).trans (row b).symm) hab)
    simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective _ inj

/-- A coordinate with `u` rows and `v` columns can host `u*v` block
occurrences. Its sensitivity cost is `u` at a decoded zero and `2*v`
at a decoded one. -/
theorem resolve_directed {I A : Type} [Fintype I] [Fintype A]
    (f : (I → Bool) → Bool) (B : A → Finset I)
    (hit : ∀ a, f (flip (fun _ => false) (B a)) ≠ f (fun _ => false))
    (u v : I → ℕ)
    (slot : ∀ i, {a : A // i ∈ B a} ↪ (Fin (u i) × Fin (v i)))
    (s : ℕ)
    (budget : ∀ x, (∑ i ∈ exits f x, (if x i then 2 * v i else u i)) ≤ s) :
    ∃ g : ((Σ i, Fin (u i) × (Fin (v i) × Bool)) → Bool) → Bool,
      sensitivity g ≤ s ∧ Fintype.card A ≤ blockSensitivityAt g (fun _ => false) := by
  classical
  let J := fun i => Fin (u i) × (Fin (v i) × Bool)
  let row (z : Sigma J → Bool) (i : I) := fun p : J i => z ⟨i,p⟩
  let decode (z : Sigma J → Bool) := fun i => readGrid (row z i)
  let g := fun z => f (decode z)
  refine ⟨g, ?_, ?_⟩
  · apply Finset.sup_le
    intro z _
    let T := exits f (decode z)
    let U := fun i => exits readGrid (row z i)
    have sub : exits g z ⊆ T.sigma U := by
      rintro ⟨i,p⟩ hk
      let k : Sigma J := ⟨i,p⟩
      have cross : f (decode (flip z {k})) ≠ f (decode z) :=
        (Finset.mem_filter.mp hk).2
      have at_i : decode (flip z {k}) i = readGrid (flip (row z i) {p}) := by
        apply congrArg readGrid
        funext q
        simp [row, flip, k]
      have away (j : I) (hj : j ≠ i) : decode (flip z {k}) j = decode z j := by
        apply congrArg readGrid
        funext q
        have h : (⟨j,q⟩ : Sigma J) ≠ k := fun e => hj (congrArg Sigma.fst e)
        simp [row, flip, h]
      have ch : readGrid (flip (row z i) {p}) ≠ decode z i := by
        intro he
        apply cross
        apply congrArg f
        funext j
        by_cases hj : j = i
        · subst j; exact at_i.trans he
        · exact away j hj
      have opp : readGrid (flip (row z i) {p}) = !(decode z i) := by
        cases h₁ : readGrid (flip (row z i) {p}) <;> cases h₂ : decode z i <;>
          simp_all
      have move : decode (flip z {k}) = flip (decode z) {i} := by
        funext j
        by_cases hj : j = i
        · subst j; simpa [flip] using at_i.trans opp
        · simpa [flip, hj] using away j hj
      rw [move] at cross
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cross⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch⟩⟩
    change (exits g z).card ≤ s
    calc
      _ ≤ (T.sigma U).card := Finset.card_le_card sub
      _ = ∑ i ∈ T, (U i).card := Finset.card_sigma _ _
      _ ≤ ∑ i ∈ T, (if decode z i then 2 * v i else u i) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [U, decode] using grid_cost (row z i)
      _ ≤ s := budget _
  · let loc (i : I) (a : A) : Option (Fin (u i) × Fin (v i)) :=
      if h : i ∈ B a then some (slot i ⟨a,h⟩) else none
    let W (a : A) : Finset (Sigma J) :=
      Finset.univ.filter fun k => loc k.1 a = some (k.2.1,k.2.2.1)
    let zero := fun _ : Sigma J => false
    have base : decode zero = fun _ => false := by
      funext i
      exact read_zero _ _
    have mark (a : A) (i : I) (p : J i) :
        row (flip zero (W a)) i p = decide (loc i a = some (p.1,p.2.1)) := by
      by_cases h : loc i a = some (p.1,p.2.1) <;> simp [row, flip, W, zero, h]
    have active (a : A) : decode (flip zero (W a)) = flip (fun _ => false) (B a) := by
      funext i
      by_cases h : i ∈ B a
      · have hy : readGrid (row (flip zero (W a)) i) = true := by
          apply (read_true _).mpr
          refine ⟨(slot i ⟨a,h⟩).1, (slot i ⟨a,h⟩).2, ?_⟩
          intro e
          rw [mark]
          simp [loc, h, Prod.ext_iff, eq_comm]
        simpa [decode, flip, h] using hy
      · have hrow : row (flip zero (W a)) i = fun _ => false := by
          funext p
          simp [mark, loc, h]
        change readGrid _ = _
        rw [hrow, read_zero]
        simp [flip,h]
    have hits (a : A) : g (flip zero (W a)) ≠ g zero := by
      change f (decode _) ≠ f (decode _)
      rw [active, base]
      exact hit a
    have ne (a : A) : (W a).Nonempty := by
      by_contra hh
      have he := Finset.not_nonempty_iff_eq_empty.mp hh
      apply hits a
      apply congrArg g
      funext k
      simp [he, flip]
    have sep {a b : A} (h : a ≠ b) : Disjoint (W a) (W b) := by
      apply Finset.disjoint_left.mpr
      intro k ha hb
      have pa := (Finset.mem_filter.mp ha).2
      have pb := (Finset.mem_filter.mp hb).2
      by_cases h₁ : k.1 ∈ B a <;> by_cases h₂ : k.1 ∈ B b
      · have e : slot k.1 ⟨a,h₁⟩ = slot k.1 ⟨b,h₂⟩ := by
          simpa [loc,h₁,h₂] using pa.trans pb.symm
        exact h (congrArg Subtype.val ((slot k.1).injective e))
      · simp [loc,h₂] at pb
      · simp [loc,h₁] at pa
      · simp [loc,h₁] at pa
    have inj : Function.Injective W := by
      intro a b he
      by_contra h
      obtain ⟨k,hk⟩ := ne a
      exact Finset.disjoint_left.mp (sep h) hk (he ▸ hk)
    let family := Finset.univ.image W
    have ok : (∀ X ∈ family, ∀ Y ∈ family, X ≠ Y → Disjoint X Y) ∧
        (∀ X ∈ family, X.Nonempty ∧ g (flip zero X) ≠ g zero) := by
      constructor
      · intro X hX Y hY h
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hY
        exact sep (fun e => h (congrArg W e))
      · intro X hX
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hX
        exact ⟨ne a, hits a⟩
    change Fintype.card A ≤ blockSensitivityAt g zero
    unfold blockSensitivityAt
    apply le_trans _ (Finset.le_sup (Finset.mem_univ family))
    rw [if_pos ok]
    simp [family, Finset.card_image_of_injective _ inj]

theorem resolve_overlaps {I A : Type} [Fintype I] [Fintype A]
    (f : (I → Bool) → Bool) (B : A → Finset I)
    (hit : ∀ a, f (flip (fun _ => false) (B a)) ≠ f (fun _ => false))
    (u v : I → ℕ)
    (slot : ∀ i, {a : A // i ∈ B a} ↪ (Fin (u i) × Fin (v i)))
    (s : ℕ)
    (budget : ∀ x, (∑ i ∈ exits f x, max (u i) (2 * v i)) ≤ s) :
    ∃ g : ((Σ i, Fin (u i) × (Fin (v i) × Bool)) → Bool) → Bool,
      sensitivity g ≤ s ∧ Fintype.card A ≤ blockSensitivityAt g (fun _ => false) := by
  apply resolve_directed f B hit u v slot s
  intro x
  refine le_trans (Finset.sum_le_sum ?_) (budget x)
  intro i _
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

end GridResolution
```
