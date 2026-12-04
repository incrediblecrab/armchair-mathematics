```lean
namespace PairRefit

open scoped Classical BigOperators

noncomputable def load {I J : Type} [Fintype J]
    (x : I → Bool) (E : J → I → Bool) (i : I) : ℕ :=
  (Finset.univ.filter fun j => E j i ≠ x i).card

/-- Refit an opposite endpoint inside its `(a,b)`-square, pinning `S` to
the proposed new base. -/
def canPin {I : Type} (f : (I → Bool) → Bool) (z e : I → Bool)
    (a b : I) (S : Finset I) : Prop :=
  ∃ v : I → Bool, f v ≠ f z ∧
    (∀ t, t ≠ a → t ≠ b → v t = e t) ∧ ∀ t ∈ S, v t = z t

noncomputable def forced {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (z : I → Bool) (E : J → I → Bool)
    (a b t : I) : Finset J :=
  Finset.univ.filter fun j => ¬ canPin f z (E j) a b {t}

noncomputable def flexible {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (z : I → Bool) (E : J → I → Bool)
    (a b : I) : Finset J :=
  Finset.univ.filter fun j =>
    canPin f z (E j) a b {a} ∧ canPin f z (E j) a b {b} ∧
      ¬ canPin f z (E j) a b {a, b}

/-- Simultaneous two-coordinate compression, with arbitrary coordinate
capacities. A row forced in both directions is counted twice; a row that
needs one direction but can use either is counted only once. The same
packing satisfies the cut for every pair and every same-color base on
that square. Taking `cap = 1` gives disjoint sensitive blocks; constant
larger capacities allow integer multiplicities. -/
theorem stable_pair_cuts {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (initial : J → I → Bool)
    (cap : I → ℕ) (hopp : ∀ j, f (initial j) ≠ f x)
    (hcap : ∀ t, load x initial t ≤ cap t) :
    ∃ (y : I → Bool) (E : J → I → Bool),
      f y = f x ∧ (∀ j, f (E j) ≠ f y) ∧ (∀ t, load y E t ≤ cap t) ∧
      ∀ a b : I, a ≠ b → ∀ z : I → Bool, f z = f y →
        (∀ t, t ≠ a → t ≠ b → z t = y t) →
        (forced f z E a b a).card ≤ cap a →
        (forced f z E a b b).card ≤ cap b →
        load y E a + load y E b ≤
          (forced f z E a b a).card + (forced f z E a b b).card +
            (flexible f z E a b).card := by
  classical
  let feasible (n : ℕ) : Prop :=
    ∃ (y : I → Bool) (E : J → I → Bool), f y = f x ∧
      (∀ j, f (E j) ≠ f y) ∧ (∀ t, load y E t ≤ cap t) ∧
        (∑ t, load y E t) = n
  have hex : ∃ n, feasible n := ⟨_, x, initial, rfl, hopp, hcap, rfl⟩
  obtain ⟨y, E, hy, he, hc, hvol⟩ := (Nat.find_spec hex : feasible (Nat.find hex))
  refine ⟨y, E, hy, he, hc, ?_⟩
  intro a b hab z hz hagree
  let A := forced f z E a b a
  let B := forced f z E a b b
  let F := flexible f z E a b
  change A.card ≤ cap a → B.card ≤ cap b →
    load y E a + load y E b ≤ A.card + B.card + F.card
  intro hA hB
  by_contra! hsmall
  let m := min F.card (cap a - A.card)
  have hm : m ≤ F.card := Nat.min_le_left _ _
  obtain ⟨S, hSF, hSc⟩ := Finset.exists_subset_card_eq hm
  let T := F \ S
  have hTc : T.card = F.card - m := by
    change (F \ S).card = _
    rw [Finset.card_sdiff_of_subset hSF, hSc]
  have hAS : A.card + S.card ≤ cap a := by
    have hm' : m ≤ cap a - A.card := Nat.min_le_right _ _
    omega
  have hBT : B.card + T.card ≤ cap b := by
    have ha := hc a
    have hb := hc b
    rcases le_total F.card (cap a - A.card) with h | h
    · have h' : m = F.card := Nat.min_eq_left h
      omega
    · have h' : m = cap a - A.card := Nat.min_eq_right h
      omega
  have get (j : J) : ∃ v : I → Bool, f v ≠ f z ∧
      (∀ t, t ≠ a → t ≠ b → v t = E j t) ∧
      (j ∉ A ∪ S → v a = z a) ∧ (j ∉ B ∪ T → v b = z b) := by
    by_cases hp : j ∈ A ∪ S
    · by_cases hq : j ∈ B ∪ T
      · exact ⟨E j, by simpa only [hz] using he j, fun _ _ _ => rfl,
          fun hn => (hn hp).elim, fun hn => (hn hq).elim⟩
      · have hn : j ∉ B := fun h => hq (Finset.mem_union_left _ h)
        have hk : canPin f z (E j) a b {b} := by simpa [B, forced] using hn
        obtain ⟨v, hv, ho, hpins⟩ := hk
        exact ⟨v, hv, ho, fun hn => (hn hp).elim, fun _ => hpins b (by simp)⟩
    · have hn : j ∉ A := fun h => hp (Finset.mem_union_left _ h)
      have hka : canPin f z (E j) a b {a} := by simpa [A, forced] using hn
      by_cases hq : j ∈ B ∪ T
      · obtain ⟨v, hv, ho, hpins⟩ := hka
        exact ⟨v, hv, ho, fun _ => hpins a (by simp), fun hn => (hn hq).elim⟩
      · have hn' : j ∉ B := fun h => hq (Finset.mem_union_left _ h)
        have hkb : canPin f z (E j) a b {b} := by simpa [B, forced] using hn'
        have hnf : j ∉ F := by
          intro hj
          by_cases hs : j ∈ S
          · exact hp (Finset.mem_union_right _ hs)
          · exact hq (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hs⟩))
        have hk : canPin f z (E j) a b {a, b} := by
          by_contra h
          exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb, h⟩)
        obtain ⟨v, hv, ho, hpins⟩ := hk
        exact ⟨v, hv, ho, fun _ => hpins a (by simp), fun _ => hpins b (by simp)⟩
  choose V hV hVo hVa hVb using get
  have hout (t : I) (hta : t ≠ a) (htb : t ≠ b) :
      load z V t = load y E t := by
    unfold load
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hVo j t hta htb,
      hagree t hta htb]
  have hla : load z V a ≤ A.card + S.card := by
    calc
      load z V a ≤ (A ∪ S).card := by
        apply Finset.card_le_card
        intro j hj
        by_contra h
        exact (Finset.mem_filter.mp hj).2 (hVa j h)
      _ ≤ _ := Finset.card_union_le _ _
  have hlb : load z V b ≤ B.card + T.card := by
    calc
      load z V b ≤ (B ∪ T).card := by
        apply Finset.card_le_card
        intro j hj
        by_contra h
        exact (Finset.mem_filter.mp hj).2 (hVb j h)
      _ ≤ _ := Finset.card_union_le _ _
  have hcV (t : I) : load z V t ≤ cap t := by
    by_cases h : t = a
    · subst t
      exact hla.trans hAS
    by_cases h' : t = b
    · subst t
      exact hlb.trans hBT
    rw [hout t h h']
    exact hc t
  have hnew : feasible (∑ t, load z V t) :=
    ⟨z, V, hz.trans hy, hV, hcV, rfl⟩
  have hmin : (∑ t, load y E t) ≤ ∑ t, load z V t :=
    hvol.trans_le (Nat.find_min' hex hnew)
  let U : Finset I := (Finset.univ.erase a).erase b
  have hba : b ∈ (Finset.univ : Finset I).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have decomp (g : I → ℕ) : (∑ t, g t) = (∑ t ∈ U, g t) + g b + g a := by
    dsimp only [U]
    rw [Finset.sum_erase_add _ _ hba, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have hrest : (∑ t ∈ U, load z V t) = ∑ t ∈ U, load y E t := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_erase.mp ht
    exact hout t (Finset.mem_erase.mp ht'.2).1 ht'.1
  rw [decomp (load y E), decomp (load z V), hrest] at hmin
  omega

end PairRefit
```
