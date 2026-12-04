```lean
namespace WidthPump

def pull {I J : Type} (p : Equiv.Perm I) (x : I × J → Bool) (z : I × J) : Bool :=
  x (p z.1, z.2)

noncomputable def paint {I J : Type} (x : I × J → Bool) (T : Finset I)
    (r : J → Bool) (z : I × J) : Bool := if z.1 ∈ T then r z.2 else x z

theorem at_le {A : Type} [Fintype A] (f : (A → Bool) → Bool) (x : A → Bool) :
    sensitivityAt f x ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem twin_hop {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (inv : ∀ x p, f (pull p x) = f x)
    (x : I × J → Bool) (a : I) (j : J) (E : Finset I)
    (rows : ∀ i ∈ E, ∀ k, x (a,k) = x (i,k))
    (hit : f (flip x {(a,j)}) ≠ f x) : E.card ≤ sensitivity f := by
  classical
  apply le_trans _ (at_le f x)
  unfold sensitivityAt
  apply Finset.card_le_card_of_injOn (fun i => (i,j))
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    let p := Equiv.swap a i
    have hfix (b : I) (k : J) : x (p b,k) = x (b,k) := by
      by_cases h : b = a
      · subst b
        simpa [p] using (rows i hi k).symm
      · by_cases e : b = i
        · subst b
          simpa [p] using rows i hi k
        · simp [p, Equiv.swap_apply_of_ne_of_ne h e]
    have he (b : I) : p b = a ↔ b = i := by
      constructor
      · intro h
        simpa [p] using congrArg p h
      · rintro rfl
        simp [p]
    have hflip : pull p (flip x {(a,j)}) = flip x {(i,j)} := by
      funext ⟨b,k⟩
      simp [pull, flip, he, hfix]
    rwa [← hflip, inv]
  · intro a _ b _ he
    exact congrArg Prod.fst he

theorem pump_column {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (inv : ∀ x p, f (pull p x) = f x)
    (x : I × J → Bool) (E : Finset I) (r : J → Bool) (j : J)
    (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k) (large : 2 * sensitivity f ≤ E.card) :
    f (paint x E (flip r {j})) = f x := by
  classical
  let X (T : Finset I) := paint x T (flip r {j})
  have step (T : Finset I) (hT : T ⊆ E) (a : I) (ha : a ∈ E) (hn : a ∉ T) :
      f (X (insert a T)) = f (X T) := by
    have e : flip (X T) {(a,j)} = X (insert a T) := by
      funext ⟨b,k⟩
      by_cases h : b = a
      · subst b
        simp [X, paint, flip, hn, rows a ha]
      · simp [X, paint, flip, h]
    have rev : flip (X (insert a T)) {(a,j)} = X T := by
      rw [← e]
      funext z
      by_cases h : z = (a,j) <;> simp [flip, h]
    by_contra bad
    have src := twin_hop f inv (X T) a j (E \ T)
      (fun i hi k => by
        obtain ⟨hei,hni⟩ := Finset.mem_sdiff.mp hi
        simp [X, paint, hn, hni, rows a ha, rows i hei])
      (by rwa [e])
    have dst := twin_hop f inv (X (insert a T)) a j (insert a T)
      (fun i hi k => by simp [X, paint, hi])
      (by rw [rev]; exact Ne.symm bad)
    rw [Finset.card_sdiff_of_subset hT] at src
    rw [Finset.card_insert_of_notMem hn] at dst
    omega
  have allsub (T : Finset I) : T ⊆ E → f (X T) = f x := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have e : X ∅ = x := by funext z; simp [X, paint]
      rw [e]
    | @insert a T hn ih =>
      intro h
      obtain ⟨ha,hT⟩ := Finset.insert_subset_iff.mp h
      exact (step T hT a ha hn).trans (ih hT)
  exact allsub E (by rfl)

theorem pump_rows {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (inv : ∀ x p, f (pull p x) = f x)
    (x : I × J → Bool) (E : Finset I) (r v : J → Bool)
    (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k) (large : 2 * sensitivity f ≤ E.card) :
    f (paint x E v) = f x := by
  classical
  let pat (U : Finset J) (k : J) := if k ∈ U then v k else r k
  have loop (U : Finset J) : f (paint x E (pat U)) = f x := by
    induction U using Finset.induction_on with
    | empty =>
      congr 1
      funext ⟨i,k⟩
      by_cases hi : i ∈ E <;> simp [pat, paint, hi, rows]
    | @insert j U hj ih =>
      by_cases e : r j = v j
      · have ep : pat (insert j U) = pat U := by
          funext k
          by_cases h : k = j <;> simp_all [pat]
        rwa [ep]
      · have en : v j = !(r j) := by cases hr : r j <;> cases hv : v j <;> simp_all
        have ep : pat (insert j U) = flip (pat U) {j} := by
          funext k
          by_cases h : k = j <;> simp [pat, flip, h, hj, en]
        have step := pump_column f inv (paint x E (pat U)) E (pat U) j
          (fun i hi k => by simp [paint, hi]) large
        have merge : paint (paint x E (pat U)) E (flip (pat U) {j}) =
            paint x E (pat (insert j U)) := by
          rw [ep]
          funext ⟨i,k⟩
          by_cases hi : i ∈ E <;> simp [paint, hi]
        rw [merge] at step
        exact step.trans ih
  have ep : pat Finset.univ = v := by funext k; simp [pat]
  simpa only [ep] using loop Finset.univ

theorem symmetric_block_bound {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (inv : ∀ x p, f (pull p x) = f x)
    (x : I × J → Bool) (E : Finset I) (a : I) (ha : a ∈ E) (r v : J → Bool)
    (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k)
    (sensitive : f (paint x {a} v) ≠ f x) : E.card ≤ 2 * sensitivity f := by
  classical
  by_contra! h
  have h₁ := pump_rows f inv x E r v rows h.le
  let y := paint x {a} v
  have h₂ := pump_rows f inv y (E.erase a) r v (fun i hi k => by
    obtain ⟨hn, he⟩ := Finset.mem_erase.mp hi
    simpa [y, paint, hn] using rows i he k)
    (by rw [Finset.card_erase_of_mem ha]; omega)
  have he : paint y (E.erase a) v = paint x E v := by
    funext ⟨i,k⟩
    by_cases hi : i = a
    · subst i
      simp [y, paint, ha]
    · simp [y, paint, hi]
  exact sensitive (h₂.symm.trans ((congrArg f he).trans h₁))

end WidthPump
```
