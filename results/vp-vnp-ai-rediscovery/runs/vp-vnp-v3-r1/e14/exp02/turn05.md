```lean
namespace WireSchedule

open Multiset

inductive Run {α : Type} [Add α] [Mul α] :
    Multiset α → Multiset α → ℕ → ℕ → Prop where
  | refl (S) : Run S S 0 0
  | copy (p : α) (S) : Run (p ::ₘ S) (p ::ₘ p ::ₘ S) 1 0
  | plus (p q : α) (S) : Run (p ::ₘ q ::ₘ S) ((p + q) ::ₘ S) 0 1
  | times (p q : α) (S) : Run (p ::ₘ q ::ₘ S) ((p * q) ::ₘ S) 0 1
  | carry {S T k g} (h : Run S T k g) (p : α) :
      Run (p ::ₘ S) (p ::ₘ T) k g
  | seq {S T U k g k' g'} (h : Run S T k g) (h' : Run T U k' g') :
      Run S U (k + k') (g + g')

theorem Run.balance {α : Type} [Add α] [Mul α] {S T : Multiset α} {k g}
    (h : Run S T k g) : k + S.card = g + T.card := by
  induction h <;> (try simp_all only [Multiset.card_cons]) <;> omega

private def pack {I α : Type} (f : I → α) (s : Finset I) : Multiset α :=
  s.val.map f

private theorem fresh {I α : Type} [DecidableEq I] (f : I → α) (i : I)
    (s : Finset I) (hi : i ∉ s) :
    pack f (insert i s) = f i ::ₘ pack f s := by
  simp [pack, Finset.insert_val_of_notMem hi]

private theorem split_existing {I α : Type} [DecidableEq I] (f : I → α)
    (i : I) (s : Finset I) (hi : i ∈ s) :
    pack f s = f i ::ₘ pack f (s.erase i) := by
  simpa only [Finset.insert_erase hi] using
    fresh f i (s.erase i) (Finset.notMem_erase i s)

private theorem expose {I α : Type} [DecidableEq I] [Add α] [Mul α]
    (f : I → α) (i : I) (s : Finset I) :
    ∃ k, Run (pack f (insert i s)) (f i ::ₘ pack f s) k 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, split_existing f i s hi]
    exact ⟨1, .copy _ _⟩
  · rw [fresh f i s hi]
    exact ⟨0, .refl _⟩

variable {V F : Type} [CommSemiring F]
private abbrev Poly (V F : Type) [CommSemiring F] := MvPolynomial V F

def IsLeaf (p : MvPolynomial V F) : Prop :=
  (∃ v : V, p = X v) ∨ ∃ a : F, p = C a

private def Legal (l : ℕ → Poly V F) (s : ℕ) : Prop :=
  ∀ i < s, (∃ v : V, l i = X v) ∨ (∃ a : F, l i = C a) ∨
    (∃ u < i, ∃ v < i, l i = l u + l v) ∨
    (∃ u < i, ∃ v < i, l i = l u * l v)

private def Trimmed (l : ℕ → Poly V F) (s : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (L : Finset (Poly V F)) (k g : ℕ), (∀ p ∈ L, IsLeaf p) ∧
    Run (pack id L) (pack l T) k g ∧ g + L.card ≤ s

private theorem trim (l : ℕ → Poly V F) :
    ∀ s, Legal l s → ∀ T : Finset ℕ, (∀ j ∈ T, j < s) → Trimmed l s T := by
  classical
  intro s
  induction s with
  | zero =>
    intro _ T ht
    have hT : T = ∅ := by
      ext i
      constructor
      · intro hi
        exact ((Nat.not_lt_zero i) (ht i hi)).elim
      · simp
    subst T
    exact ⟨∅, 0, 0, by simp, by
      simpa [pack] using (Run.refl (0 : Multiset (Poly V F))), by simp⟩
  | succ n ih =>
    intro hl T ht
    have hl' : Legal l n := fun i hi => hl i (by omega)
    by_cases hn : n ∈ T
    · let t := T.erase n
      have ht' : ∀ i ∈ t, i < n := by
        intro i hi
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        have := ht i him
        omega
      have hout : pack l T = l n ::ₘ pack l t := split_existing l n T hn
      have leaf (hleaf : IsLeaf (l n)) : Trimmed l (n+1) T := by
        obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' t ht'
        obtain ⟨c, hc⟩ := expose id (l n) L
        refine ⟨insert (l n) L, c+k, g, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hleaf
          · exact hL _ hp
        · rw [hout]
          simpa using hc.seq (hrun.carry (l n))
        · have hh := Finset.card_insert_le (l n) L
          omega
      have binary (i j : ℕ) (hi : i < n) (hj : j < n)
          (op : ∀ S, Run (l i ::ₘ l j ::ₘ S) (l n ::ₘ S) 0 1) :
          Trimmed l (n+1) T := by
        have hreq : ∀ a ∈ insert i (insert j t), a < n := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hi
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hj
          · exact ht' _ ha
        obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' _ hreq
        obtain ⟨ci, hci⟩ := expose l i (insert j t)
        obtain ⟨cj, hcj⟩ := expose l j t
        have hlast := ((hrun.seq hci).seq (hcj.carry (l i))).seq (op (pack l t))
        refine ⟨L, k+ci+cj, g+1, hL, ?_, by omega⟩
        rw [hout]
        simpa using hlast
      rcases hl n (Nat.lt_succ_self n) with hv | hc | ⟨i, hi, j, hj, he⟩ |
          ⟨i, hi, j, hj, he⟩
      · exact leaf (Or.inl hv)
      · exact leaf (Or.inr hc)
      · exact binary i j hi hj (fun S => by rw [he]; exact Run.plus _ _ S)
      · exact binary i j hi hj (fun S => by rw [he]; exact Run.times _ _ S)
    · have hsmall : ∀ i ∈ T, i < n := by
        intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        have := ht i hi
        omega
      obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' T hsmall
      exact ⟨L, k, g, hL, hrun, by omega⟩

theorem of_computes {p : MvPolynomial V F} {m : ℕ} (h : Computes p m) :
    ∃ (L : Finset (MvPolynomial V F)) (k g : ℕ), (∀ q ∈ L, IsLeaf q) ∧
      Run L.val {p} k g ∧ g + L.card ≤ m ∧
      k + L.card = g + 1 ∧ k + 2 * L.card ≤ m + 1 := by
  classical
  obtain ⟨l, hl, j, hj, he⟩ := h
  obtain ⟨L, k, g, hL, hrun, hbound⟩ :=
    trim l m hl {j} (by simpa using hj)
  have hh : Run L.val {p} k g := by simpa [pack, he] using hrun
  have hb : k + L.card = g + 1 := by simpa using hh.balance
  exact ⟨L, k, g, hL, hh, hbound, hb, by omega⟩

private def All {α : Type} (Q : α → Prop) (S : Multiset α) : Prop :=
  ∀ x ∈ S, Q x

private theorem all_cons {α : Type} (Q : α → Prop) (x : α) (S : Multiset α) :
    All Q (x ::ₘ S) ↔ Q x ∧ All Q S := by
  simp [All]

private theorem preserve {α : Type} [Add α] [Mul α] {S T : Multiset α} {k g}
    (h : Run S T k g) (Q : α → Prop)
    (ha : ∀ x y, Q x → Q y → Q (x+y)) (hm : ∀ x y, Q x → Q y → Q (x*y)) :
    All Q S → All Q T := by
  induction h with
  | refl => exact id
  | copy => simp only [all_cons]; tauto
  | plus => simp only [all_cons]; exact fun ⟨hp,hq,hs⟩ => ⟨ha _ _ hp hq,hs⟩
  | times => simp only [all_cons]; exact fun ⟨hp,hq,hs⟩ => ⟨hm _ _ hp hq,hs⟩
  | carry _ _ ih => simp only [all_cons]; exact fun ⟨hp,hs⟩ => ⟨hp,ih hs⟩
  | seq _ _ ih ih' => exact ih' ∘ ih

private theorem preserved {α : Type} [Add α] [Mul α] {L : Finset α} {x : α} {k g}
    (h : Run L.val {x} k g) (Q : α → Prop)
    (ha : ∀ u v, Q u → Q v → Q (u+v)) (hm : ∀ u v, Q u → Q v → Q (u*v))
    (hl : ∀ u ∈ L, Q u) : Q x :=
  (preserve h Q ha hm hl) x (by simp)

variable {r : ℕ}
private abbrev BitPoly (V : Type) (r : ℕ) := MvPolynomial (V ⊕ Fin r) (ZMod 2)

private theorem missing_bit {L : Finset (BitPoly V r)} {p : BitPoly V r} {k g}
    (h : Run L.val {p} k g) (hl : ∀ q ∈ L, IsLeaf q)
    (i : Fin r) (hi : X (.inr i) ∉ L) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  let flip (e : Fin r → Bool) := Function.update e i (!e i)
  apply Finset.sum_ninvolution flip
  · intro e
    have he : plugBits (flip e) p = plugBits e p := by
      apply preserved h (fun q => plugBits (flip e) q = plugBits e q)
      · intro u v hu hv
        simpa only [map_add, hu, hv]
      · intro u v hu hv
        simpa only [map_mul, hu, hv]
      · intro q hq
        rcases hl q hq with ⟨v,rfl⟩ | ⟨c,rfl⟩
        · cases v with
          | inl v => simp [plugBits]
          | inr j =>
            by_cases hji : j = i
            · subst j
              exact (hi hq).elim
            · simp [plugBits, flip, Function.update_of_ne hji]
        · simp [plugBits]
    rw [he, CharTwo.add_self_eq_zero]
  · intro e _ hh
    have he := congrFun hh i
    cases hb : e i <;> simp [flip, hb] at he
  · simp
  · intro e
    funext j
    by_cases hji : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne hji]

private theorem missing_visible {L : Finset (BitPoly V r)} {p : BitPoly V r} {k g}
    (h : Run L.val {p} k g) (hl : ∀ q ∈ L, IsLeaf q)
    (v : V) (hv : X (.inl v) ∉ L) :
    v ∉ (∑ e : Fin r → Bool, plugBits e p).vars := by
  classical
  have add {a b : MvPolynomial V (ZMod 2)} (ha : v ∉ a.vars) (hb : v ∉ b.vars) :
      v ∉ (a+b).vars := by
    intro hin
    have hs : (a+b).vars ⊆ a.vars ∪ b.vars := by
      first | exact vars_add_subset _ _ | exact vars_add _ _ | exact?
    simpa [ha,hb] using hs hin
  have mul {a b : MvPolynomial V (ZMod 2)} (ha : v ∉ a.vars) (hb : v ∉ b.vars) :
      v ∉ (a*b).vars := by
    intro hin
    have hs : (a*b).vars ⊆ a.vars ∪ b.vars := by
      first | exact vars_mul_subset _ _ | exact vars_mul _ _ | exact?
    simpa [ha,hb] using hs hin
  have bit (e : Fin r → Bool) : v ∉ (plugBits e p).vars := by
    apply preserved h (fun q => v ∉ (plugBits e q).vars)
    · intro a b ha hb
      simpa only [map_add] using add ha hb
    · intro a b ha hb
      simpa only [map_mul] using mul ha hb
    · intro q hq
      rcases hl q hq with ⟨w,rfl⟩ | ⟨c,rfl⟩
      · cases w with
        | inl j =>
          have hne : v ≠ j := by rintro rfl; exact hv hq
          simp [plugBits, hne]
        | inr i => cases he : e i <;> simp [plugBits, he]
      · simp [plugBits]
  have sub (t : Finset (Fin r → Bool)) : v ∉ (∑ e ∈ t, plugBits e p).vars := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert e t he ih =>
      rw [Finset.sum_insert he]
      exact add (bit e) ih
  exact sub Finset.univ

theorem bounded_copies {p : BitPoly V r} {m : ℕ} (hp : Computes p m)
    (hne : (∑ e : Fin r → Bool, plugBits e p) ≠ 0) :
    ∃ (L : Finset (BitPoly V r)) (k g : ℕ), (∀ q ∈ L, IsLeaf q) ∧
      Run L.val {p} k g ∧ g + L.card ≤ m ∧
      k + 2 * (r + (∑ e : Fin r → Bool, plugBits e p).vars.card) ≤ m+1 := by
  classical
  obtain ⟨L,k,g,hl,hr,hbudget,_,hk⟩ := of_computes hp
  let w := (∑ e : Fin r → Bool, plugBits e p).vars
  let inputs := w.disjSum (Finset.univ : Finset (Fin r))
  have hs : inputs.image (X : V ⊕ Fin r → BitPoly V r) ⊆ L := by
    rintro _ hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    by_contra hn
    cases j with
    | inl j =>
      apply missing_visible hr hl j hn
      simpa [inputs,w] using hj
    | inr i => exact hne (missing_bit hr hl i hn)
  have hinj : Function.Injective (X : V ⊕ Fin r → BitPoly V r) := by
    first | exact MvPolynomial.X_injective | exact MvPolynomial.X_injective _ | exact?
  have hc : w.card + r ≤ L.card := by
    simpa [inputs,Finset.card_image_of_injective _ hinj] using Finset.card_le_card hs
  refine ⟨L,k,g,hl,hr,hbudget,?_⟩
  change k + 2*(r+w.card) ≤ m+1
  omega

end WireSchedule
```
