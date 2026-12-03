```lean
open scoped Classical

private theorem fq_noThree {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (x : I → Bool) (a b c : I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f x = f (flip x {a}) ∨ f x = f (flip x {b}) ∨ f x = f (flip x {c}) := by
  classical
  by_cases ha : f x = f (flip x {a})
  · exact Or.inl ha
  by_cases hb : f x = f (flip x {b})
  · exact Or.inr (Or.inl hb)
  by_cases hc : f x = f (flip x {c})
  · exact Or.inr (Or.inr hc)
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsub : ({a,b,c} : Finset I) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hc⟩
  have hcard : ({a,b,c} : Finset I).card ≤ 2 :=
    (Finset.card_le_card hsub).trans
      ((show sensitivityAt f x ≤ sensitivity f from Finset.le_sup (Finset.mem_univ x)).trans hs)
  simp [hab, hac, hbc] at hcard

private def fqCap (v a b c d e : Bool) : Prop :=
  (v = a ∨ v = b ∨ v = c) ∧ (v = a ∨ v = b ∨ v = d) ∧
  (v = a ∨ v = b ∨ v = e) ∧ (v = a ∨ v = c ∨ v = d) ∧
  (v = a ∨ v = c ∨ v = e) ∧ (v = a ∨ v = d ∨ v = e) ∧
  (v = b ∨ v = c ∨ v = d) ∧ (v = b ∨ v = c ∨ v = e) ∧
  (v = b ∨ v = d ∨ v = e) ∧ (v = c ∨ v = d ∨ v = e)

private theorem fq_capAt {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (p : Fin 4 ↪ I) (j : I) (hj : ∀ k, p k ≠ j)
    (x : I → Bool) :
    fqCap (f x) (f (flip x {p 0})) (f (flip x {p 1})) (f (flip x {p 2}))
      (f (flip x {p 3})) (f (flip x {j})) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply fq_noThree f hs <;> first | exact p.injective.ne (by decide) | exact hj _

private def fqPins (g : Bool → Bool → Bool → Bool → Bool) : Prop :=
  g true false false false = g false false false false ∧
  g false true false false = g false false false false ∧
  g false false true false = g false false false false ∧
  g false false false true = g false false false false ∧
  g true true false false ≠ g false false false false ∧
  g false false true true ≠ g false false false false

private theorem fq_forall (P : Bool → Prop) :
    (∀ b, P b) ↔ P false ∧ P true :=
  ⟨fun h => ⟨h false, h true⟩, fun h b => by cases b <;> first | exact h.1 | exact h.2⟩

-- The two pairs pin the entire four-face, not just its base, across an exterior step.
private theorem fq_parallel (F : Bool → Bool → Bool → Bool → Bool → Bool)
    (hp : fqPins (fun a b c d => F a b c d false))
    (hc : ∀ a b c d t, fqCap (F a b c d t) (F (!a) b c d t) (F a (!b) c d t)
      (F a b (!c) d t) (F a b c (!d) t) (F a b c d (!t))) :
    ∀ a b c d, F a b c d true = F a b c d false := by
  unfold fqPins at hp
  simp only [fq_forall, fqCap, Bool.not_true, Bool.not_false] at hc ⊢
  bv_decide

private noncomputable def fqSw {I : Type} (i : I) (b : Bool) (x : I → Bool) : I → Bool :=
  if b then flip x {i} else x

private theorem fq_comm {I : Type} (x : I → Bool) (i j : I) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  funext k
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem fq_push {I : Type} (i : I) (b : Bool) (x : I → Bool) (j : I) :
    fqSw i b (flip x {j}) = flip (fqSw i b x) {j} := by
  cases b with
  | false => rfl
  | true => exact fq_comm x j i

private theorem fq_not {I : Type} (i : I) (b : Bool) (x : I → Bool) :
    fqSw i (!b) x = flip (fqSw i b x) {i} := by
  cases b with
  | false => rfl
  | true =>
    funext k
    by_cases h : k = i <;> simp [fqSw, flip, h]

private noncomputable def fqV {I : Type} (p : Fin 4 ↪ I) (x : I → Bool)
    (a b c d : Bool) : I → Bool :=
  fqSw (p 3) d (fqSw (p 2) c (fqSw (p 1) b (fqSw (p 0) a x)))

private noncomputable def fqTable {I : Type} (f : (I → Bool) → Bool)
    (p : Fin 4 ↪ I) (x : I → Bool) (a b c d : Bool) := f (fqV p x a b c d)

private theorem fq_step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 2) (p : Fin 4 ↪ I) (x : I → Bool)
    (hp : fqPins (fqTable f p x)) (j : I) (hj : ∀ k, p k ≠ j) :
    fqTable f p (flip x {j}) = fqTable f p x := by
  let F (a b c d t : Bool) := f (fqSw j t (fqV p x a b c d))
  have hc (a b c d t : Bool) : fqCap (F a b c d t) (F (!a) b c d t)
      (F a (!b) c d t) (F a b (!c) d t) (F a b c (!d) t) (F a b c d (!t)) := by
    simp only [F, fqV, fq_not, fq_push]
    exact fq_capAt f hs p j hj _
  funext a b c d
  simp only [fqTable, fqV, fq_push]
  exact fq_parallel F hp hc a b c d

private theorem fq_insert {I : Type} (x : I → Bool) (B : Finset I) (i : I)
    (hi : i ∉ B) : flip x (insert i B) = flip (flip x B) {i} := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, h]

private theorem fq_off {I : Type} (i : I) (b : Bool) (x : I → Bool) (j : I)
    (hj : j ≠ i) : fqSw i b x j = x j := by
  cases b <;> simp [fqSw, flip, hj]

private theorem fq_on {I : Type} (i : I) (b : Bool) (x : I → Bool) :
    fqSw i b x i = (if b then !(x i) else x i) := by
  cases b <;> simp [fqSw, flip]

theorem two_disjoint_minimal_pairs_force_four_junta {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 2)
    (x : I → Bool) (p : Fin 4 ↪ I)
    (h1 : ∀ k, f (flip x {p k}) = f x)
    (h01 : f (flip x {p 0, p 1}) ≠ f x)
    (h23 : f (flip x {p 2, p 3}) ≠ f x) :
    ∀ y z : I → Bool, (∀ k, y (p k) = z (p k)) → f y = f z := by
  classical
  have pair (i j : I) (h : i ≠ j) :
      flip (flip x {i}) {j} = flip x {i,j} := by
    funext k
    by_cases he : k = j
    · subst k
      simp [flip, Ne.symm h]
    · simp [flip, he]
  have pins : fqPins (fqTable f p x) := by
    refine ⟨h1 0, h1 1, h1 2, h1 3, ?_, ?_⟩
    · change f (flip (flip x {p 0}) {p 1}) ≠ f x
      rwa [pair _ _ (p.injective.ne (by decide))]
    · change f (flip (flip x {p 2}) {p 3}) ≠ f x
      rwa [pair _ _ (p.injective.ne (by decide))]
  have liftTail : ∀ B : Finset I, (∀ k, p k ∉ B) →
      fqTable f p (flip x B) = fqTable f p x := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      have h : flip x (∅ : Finset I) = x := by funext i; simp [flip]
      rw [h]
    | @insert j B hj ih =>
      intro h
      have hB : ∀ k, p k ∉ B := fun k hk => h k (Finset.mem_insert_of_mem hk)
      have hJ : ∀ k, p k ≠ j := by
        intro k he
        exact h k (he ▸ Finset.mem_insert_self j B)
      have hT := ih hB
      have hP : fqPins (fqTable f p (flip x B)) := by rwa [hT]
      rw [fq_insert x B j hj, fq_step f hs p _ hP j hJ, hT]
  let tail (y : I → Bool) := Finset.univ.filter fun i =>
    (∀ k, p k ≠ i) ∧ x i ≠ y i
  let bit (y : I → Bool) (k : Fin 4) : Bool := decide (x (p k) ≠ y (p k))
  have htail (y : I → Bool) (k : Fin 4) : p k ∉ tail y :=
    fun h => ((Finset.mem_filter.mp h).2.1 k) rfl
  have rep (y : I → Bool) :
      fqV p (flip x (tail y)) (bit y 0) (bit y 1) (bit y 2) (bit y 3) = y := by
    funext i
    by_cases hm : ∃ k, p k = i
    · obtain ⟨k, rfl⟩ := hm
      have hg (l : Fin 4) : flip x (tail y) (p l) = x (p l) := by
        simp [flip, htail]
      have hv : (if bit y k then !(x (p k)) else x (p k)) = y (p k) := by
        dsimp only [bit]
        cases hx : x (p k) <;> cases hy : y (p k) <;> simp [hx, hy]
      fin_cases k <;>
        simp (disch := exact p.injective.ne (by decide)) only [fqV, fq_off, fq_on, hg] <;>
        exact hv
    · have he (k : Fin 4) : p k ≠ i := fun h => hm ⟨k,h⟩
      have he' (k : Fin 4) : i ≠ p k := Ne.symm (he k)
      simp (disch := apply he') only [fqV, fq_off]
      cases hx : x i <;> cases hy : y i <;> simp [tail, flip, he, hx, hy]
  have evalFace (y : I → Bool) :
      f y = fqTable f p x (bit y 0) (bit y 1) (bit y 2) (bit y 3) := by
    calc
      f y = fqTable f p (flip x (tail y)) (bit y 0) (bit y 1) (bit y 2) (bit y 3) :=
        congrArg f (rep y).symm
      _ = _ := by rw [liftTail _ (htail y)]
  intro y z hyz
  have he : bit y = bit z := by
    funext k
    simp only [bit, hyz k]
  rw [evalFace y, evalFace z, he]
```
