```lean
open scoped Classical

private noncomputable def cgSel {α : Type} (S : Finset α) (p : α → Prop) : Finset α :=
  S.filter p

private theorem cgMem {α : Type} {S : Finset α} {p : α → Prop} {a : α} :
    a ∈ cgSel S p ↔ a ∈ S ∧ p a := by
  unfold cgSel
  exact Finset.mem_filter

private theorem cgMono {α : Type} {S U : Finset α} (h : U ⊆ S) (p : α → Prop) :
    (cgSel U p).card ≤ (cgSel S p).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hu, hp⟩ := cgMem.mp ha
  exact cgMem.mpr ⟨h hu, hp⟩

private noncomputable def cgBit (p : Prop) : ℕ := if p then 1 else 0

private theorem cgCount {α : Type} (S : Finset α) (p : α → Prop) :
    (cgSel S p).card = ∑ a ∈ S, cgBit (p a) := by
  calc
    (cgSel S p).card = ∑ _a ∈ cgSel S p, (1 : ℕ) := by simp
    _ = _ := by simp only [cgSel, cgBit, Finset.sum_filter]

private theorem cgIncoming {α : Type} (U : Finset α) (hu : U.Nonempty)
    (e : α → α → Prop) (n : ℕ) (hout : ∀ a ∈ U, (cgSel U (e a)).card ≤ n) :
    ∃ a ∈ U, (cgSel U fun b => e b a).card ≤ n := by
  by_contra! h
  have lo : (∑ _a ∈ U, n + 1) ≤ ∑ a ∈ U, (cgSel U fun b => e b a).card :=
    Finset.sum_le_sum fun a ha => h a ha
  have tr : (∑ a ∈ U, (cgSel U fun b => e b a).card) =
      ∑ b ∈ U, (cgSel U (e b)).card := by
    simp only [cgCount]
    rw [Finset.sum_comm]
  rw [tr] at lo
  have hi : (∑ b ∈ U, (cgSel U (e b)).card) ≤ ∑ _b ∈ U, n :=
    Finset.sum_le_sum hout
  have hh : U.card * (n + 1) ≤ U.card * n := by simpa using lo.trans hi
  rw [Nat.mul_add, Nat.mul_one] at hh
  have hp := Finset.card_pos.mpr hu
  omega

private def cgHit {I : Type} (A B : Finset I) : Prop := ∃ i ∈ A, i ∈ B

private theorem cgHitBound {I α : Type} (S : Finset α) (D : α → Finset I)
    (T : Finset I) (d : ℕ) (h : ∀ i ∈ T, (cgSel S fun a => i ∈ D a).card ≤ d) :
    (cgSel S fun a => cgHit T (D a)).card ≤ T.card * d := by
  classical
  let L (i : I) := cgSel S fun a => i ∈ D a
  calc
    _ ≤ (T.biUnion L).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨hs, i, hi, hd⟩ := cgMem.mp ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, cgMem.mpr ⟨hs, hd⟩⟩
    _ ≤ ∑ i ∈ T, (L i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, d := Finset.sum_le_sum h
    _ = _ := by simp

theorem congestion_le_of_base_certificate {I α : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset α) (B : α → Finset I)
    (d : ℕ) (load : ∀ i, (S.filter fun a => i ∈ B a).card ≤ d)
    (sens : ∀ a ∈ S, f (flip x (B a)) ≠ f x)
    (T : Finset I) (cert : ∀ y : I → Bool, (∀ i ∈ T, y i = x i) → f y = f x) :
    S.card ≤ T.card * d := by
  classical
  have hit (a : α) (ha : a ∈ S) : cgHit T (B a) := by
    by_contra hn
    apply sens a ha
    apply cert
    intro i hi
    have hni : i ∉ B a := fun h => hn ⟨i, hi, h⟩
    simp [flip, hni]
  calc
    S.card ≤ (cgSel S fun a => cgHit T (B a)).card :=
      Finset.card_le_card fun a ha => cgMem.mpr ⟨ha, hit a ha⟩
    _ ≤ T.card * d := by
      apply cgHitBound
      intro i _
      apply (Finset.card_le_card ?_).trans (load i)
      intro a ha
      exact Finset.mem_filter.mpr (cgMem.mp ha)

-- Greedily extract mutually compatible certificates. An incoming conflict
-- not already counted as outgoing is charged to a smaller relation e.
private theorem cgGreedy {α : Type} (S : Finset α) (r e : α → α → Prop) (M N : ℕ)
    (refl : ∀ a ∈ S, r a a)
    (rev : ∀ a ∈ S, ∀ b ∈ S, r b a → r a b ∨ e b a)
    (big : ∀ a ∈ S, (cgSel S (r a)).card ≤ M)
    (small : ∀ a ∈ S, (cgSel S (e a)).card ≤ N) :
    ∃ G ⊆ S, (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ¬ r a b) ∧ S.card ≤ (M + N) * G.card := by
  classical
  suffices aux : ∀ U : Finset α, U ⊆ S →
      ∃ G ⊆ U, (∀ a ∈ G, ∀ b ∈ G, a ≠ b → ¬ r a b) ∧ U.card ≤ (M + N) * G.card by
    exact aux S (fun _ h => h)
  intro U
  induction U using Finset.strongInductionOn
  rename_i U ih
  intro hU
  by_cases hn : U.Nonempty
  · obtain ⟨a, ha, hin⟩ := cgIncoming U hn e N (fun b hb =>
      (cgMono hU (e b)).trans (small b (hU hb)))
    let K := cgSel U fun b => ¬ r a b ∧ ¬ r b a
    let O := cgSel U (r a)
    let J := cgSel U fun b => e b a
    have hKU : K ⊆ U := fun _ h => (cgMem.mp h).1
    have hna : a ∉ K := fun h => (cgMem.mp h).2.1 (refl a (hU ha))
    have hlt : K ⊂ U :=
      lt_of_le_of_ne hKU (fun eq => hna (by simpa only [eq] using ha))
    obtain ⟨G, hGK, hsep, hsize⟩ := ih K hlt (hKU.trans hU)
    have cover : U ⊆ K ∪ (O ∪ J) := by
      intro b hb
      by_cases hab : r a b
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (cgMem.mpr ⟨hb, hab⟩))))
      · by_cases hba : r b a
        · have hh := (rev a (hU ha) b (hU hb) hba).resolve_left hab
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
            (Or.inr (cgMem.mpr ⟨hb, hh⟩))))
        · exact Finset.mem_union.mpr (Or.inl (cgMem.mpr ⟨hb, hab, hba⟩))
    have hO : O.card ≤ M := (cgMono hU (r a)).trans (big a (hU ha))
    have hJ : J.card ≤ N := hin
    have used : U.card ≤ K.card + (M + N) := calc
      _ ≤ (K ∪ (O ∪ J)).card := Finset.card_le_card cover
      _ ≤ K.card + (O ∪ J).card := by apply Finset.card_union_le
      _ ≤ K.card + (O.card + J.card) := by
        apply Nat.add_le_add_left
        apply Finset.card_union_le
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add hO hJ) _
    have hag : a ∉ G := fun h => hna (hGK h)
    refine ⟨insert a G, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with eq | hg
      · simpa only [eq] using ha
      · exact hKU (hGK hg)
    · intro b hb c hc hbc
      rcases Finset.mem_insert.mp hb with eq | hb
      · subst b
        rcases Finset.mem_insert.mp hc with eq | hc
        · exact (hbc eq.symm).elim
        · exact (cgMem.mp (hGK hc)).2.1
      · rcases Finset.mem_insert.mp hc with eq | hc
        · subst c
          exact (cgMem.mp (hGK hb)).2.2
        · exact hsep b hb c hc hbc
    · simpa [hag, Nat.mul_add] using used.trans (Nat.add_le_add_right hsize (M + N))
  · have hz : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst U
    exact ⟨∅, by simp, by simp, by simp⟩

private theorem cgCompatible {I α : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (G : Finset α) (C D : α → Finset I) (s : ℕ)
    (ds : ∀ a ∈ G, D a ⊆ C a)
    (sep : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → ¬ cgHit (C a) (D b))
    (force : ∀ a ∈ G, ∀ V : Finset I, (∀ i ∈ C a, i ∈ V ↔ i ∈ D a) →
      f (flip x V) ≠ f x)
    (cap : ∀ y, f y = f x → sensitivityAt f y ≤ s) : G.card ≤ s := by
  classical
  let U := G.biUnion D
  let F := U.powerset.filter fun V => f (flip x V) = f x
  have emptyFlip : flip x (∅ : Finset I) = x := by funext i; simp [flip]
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), congrArg f emptyFlip⟩
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image F (fun V => V.card) ⟨_, h0⟩
  have hvu : V ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
  have same : f (flip x V) = f x := (Finset.mem_filter.mp hV).2
  have missing (a : ↥G) : ∃ i ∈ D a.val, i ∉ V := by
    by_contra! hall
    apply force a.val a.property V ?_ same
    intro i hi
    constructor
    · intro hv
      obtain ⟨b, hb, hid⟩ := Finset.mem_biUnion.mp (hvu hv)
      by_cases eq : a.val = b
      · simpa only [eq] using hid
      · exact (sep _ a.property _ hb eq ⟨i, hi, hid⟩).elim
    · exact hall i
  choose dir hd hn using missing
  have inj : Function.Injective dir := by
    intro a b eq
    by_contra hne
    have hv : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    exact sep _ a.property _ b.property hv ⟨dir a, ds _ a.property (hd a),
      by simpa only [eq] using hd b⟩
  have sensitive (a : ↥G) : f (flip (flip x V) {dir a}) ≠ f (flip x V) := by
    have he : flip (flip x V) {dir a} = flip x (insert (dir a) V) := by
      funext i
      by_cases e : i = dir a
      · subst i
        simp [flip, hn a]
      · simp [flip, e]
    rw [he, same]
    intro h
    have hh : insert (dir a) V ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, h⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with eq | hv
      · subst i
        exact Finset.mem_biUnion.mpr ⟨a.val, a.property, hd a⟩
      · exact hvu hv
    have hbad := hmax _ hh
    simpa [hn a] using hbad
  let H := cgSel (Finset.univ : Finset I) fun i =>
    f (flip (flip x V) {i}) ≠ f (flip x V)
  let g : ↥G → ↥H := fun a => ⟨dir a, cgMem.mpr ⟨Finset.mem_univ _, sensitive a⟩⟩
  have hg : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  calc
    G.card ≤ H.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
    _ ≤ sensitivityAt f (flip x V) := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cgMem.mp hi).2⟩
    _ ≤ s := cap _ same

theorem congestion_le_of_opposite_certificates {I α : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset α) (B C : α → Finset I)
    (d t s : ℕ) (load : ∀ i, (S.filter fun a => i ∈ B a).card ≤ d)
    (width : ∀ a ∈ S, (C a).card ≤ t)
    (cert : ∀ a ∈ S, ∀ y : I → Bool, (∀ i ∈ C a, y i = flip x (B a) i) → f y ≠ f x)
    (cap : ∀ y, f y = f x → sensitivityAt f y ≤ s) :
    S.card ≤ d * (t + (t - 1)) * s := by
  classical
  let D (a : α) := C a ∩ B a
  have ds (a : α) : D a ⊆ C a := fun _ h => (Finset.mem_inter.mp h).1
  have force (a : α) (ha : a ∈ S) (V : Finset I)
      (h : ∀ i ∈ C a, i ∈ V ↔ i ∈ D a) : f (flip x V) ≠ f x := by
    apply cert a ha
    intro i hi
    have hh : i ∈ V ↔ i ∈ B a := by simpa [D, hi] using h i hi
    by_cases hv : i ∈ V
    · simp [flip, hv, hh.mp hv]
    · have hb : i ∉ B a := fun h => hv (hh.mpr h)
      simp [flip, hv, hb]
  have dne (a : α) (ha : a ∈ S) : (D a).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have bad := force a ha ∅ (fun i _ => by simp [hz])
    apply bad
    exact congrArg f (by funext i; simp [flip])
  let r (a b : α) := cgHit (C a) (D b)
  let e (a b : α) := cgHit (C a \ D a) (D b)
  have refl (a : α) (ha : a ∈ S) : r a a := by
    obtain ⟨i, hi⟩ := dne a ha
    exact ⟨i, ds a hi, hi⟩
  have rev (a : α) (_ : a ∈ S) (b : α) (_ : b ∈ S) (h : r b a) : r a b ∨ e b a := by
    obtain ⟨i, hi, hd⟩ := h
    by_cases hb : i ∈ D b
    · exact Or.inl ⟨i, ds a hd, hb⟩
    · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hb⟩, hd⟩
  have ld (i : I) : (cgSel S fun a => i ∈ D a).card ≤ d := by
    apply (Finset.card_le_card ?_).trans (load i)
    intro a ha
    obtain ⟨hs, hi⟩ := cgMem.mp ha
    exact Finset.mem_filter.mpr ⟨hs, (Finset.mem_inter.mp hi).2⟩
  have row (a : α) (ha : a ∈ S) : (cgSel S (r a)).card ≤ t * d :=
    (cgHitBound S D (C a) d fun i _ => ld i).trans (Nat.mul_le_mul_right d (width a ha))
  have short (a : α) (ha : a ∈ S) : (cgSel S (e a)).card ≤ (t - 1) * d := by
    apply (cgHitBound S D (C a \ D a) d fun i _ => ld i).trans
    apply Nat.mul_le_mul_right
    rw [Finset.card_sdiff_of_subset (ds a)]
    have hp := Finset.card_pos.mpr (dne a ha)
    have hw := width a ha
    omega
  obtain ⟨G, hGS, hsep, hcount⟩ :=
    cgGreedy S r e (t * d) ((t - 1) * d) refl rev row short
  have hg : G.card ≤ s := cgCompatible f x G C D s (fun a _ => ds a) hsep
    (fun a ha => force a (hGS ha)) cap
  calc
    S.card ≤ (t * d + (t - 1) * d) * G.card := hcount
    _ ≤ (t * d + (t - 1) * d) * s := Nat.mul_le_mul_left _ hg
    _ = _ := by ring
```
