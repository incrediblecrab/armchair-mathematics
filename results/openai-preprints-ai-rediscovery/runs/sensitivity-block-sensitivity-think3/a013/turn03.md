```lean
namespace GateNetwork

noncomputable def cost {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (w : I → ℕ) (x : I → Bool) : ℕ :=
  ∑ i, if f (flip x {i}) ≠ f x then w i else 0

def rows {I K : Type} (g : I → (K → Bool) → Bool)
    (x : I × K → Bool) (i : I) : Bool := g i (fun k => x (i,k))

private theorem count_edges {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) :
    sensitivityAt f x = ∑ i, if f (flip x {i}) ≠ f x then 1 else 0 := by
  classical
  simp only [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem chain {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : I → (K → Bool) → Bool) (x : I × K → Bool) :
    sensitivityAt (fun z => f (rows g z)) x =
      cost f (fun i => sensitivityAt (g i) (fun k => x (i,k))) (rows g x) := by
  classical
  let v := rows g x
  let r (i : I) (k : K) := x (i,k)
  have opp {a b : Bool} (h : a ≠ b) : a = !b := by
    cases a <;> cases b <;> simp_all
  have edge (i : I) (k : K) :
      f (rows g (flip x {(i,k)})) ≠ f v ↔
      f (flip v {i}) ≠ f v ∧ g i (flip (r i) {k}) ≠ g i (r i) := by
    have here : rows g (flip x {(i,k)}) i = g i (flip (r i) {k}) := by
      apply congrArg (g i)
      funext l
      simp [flip, r]
    have away (j : I) (hj : j ≠ i) : rows g (flip x {(i,k)}) j = v j := by
      apply congrArg (g j)
      funext l
      simp [flip, hj]
    by_cases h : g i (flip (r i) {k}) = g i (r i)
    · have e : rows g (flip x {(i,k)}) = v := by
        funext j
        by_cases hj : j = i
        · subst j
          exact here.trans h
        · exact away j hj
      simp [e, h]
    · have e : rows g (flip x {(i,k)}) = flip v {i} := by
        funext j
        by_cases hj : j = i
        · subst j
          have t : g i (flip (r i) {k}) = !(v i) := opp h
          simpa [flip] using here.trans t
        · simpa [flip, hj] using away j hj
      simp [e, h]
  rw [count_edges, Fintype.sum_prod_type]
  change (∑ i, ∑ k, if f (rows g (flip x {(i,k)})) ≠ f v then 1 else 0) =
    ∑ i, if f (flip v {i}) ≠ f v then sensitivityAt (g i) (r i) else 0
  apply Finset.sum_congr rfl
  intro i _
  simp only [edge]
  by_cases h : f (flip v {i}) ≠ f v <;> simp [h, count_edges]

/-- At each gate, `tag` assigns distinct inner packing slots to the outer
occurrences using a given child. Different children can have different types. -/
structure Plan (T I : Type) [Fintype I] (p q : T → ℕ) (s b : ℕ) where
  gate : T → (I → Bool) → Bool
  kind : T → I → T
  zero : ∀ a, gate a (fun _ => false) = false
  budget : ∀ a x, cost (gate a) (fun i => p (kind a i)) x ≤ s * p a
  useRow : (a : T) → Fin b × Fin (q a) → Finset I
  hit : ∀ a j, gate a (flip (fun _ => false) (useRow a j)) ≠ gate a (fun _ => false)
  tag : (a : T) → (i : I) → Fin b × Fin (q a) → Fin (q (kind a i))
  uniqueTag : ∀ a i j l, i ∈ useRow a j → i ∈ useRow a l →
    tag a i j = tag a i l → j = l

structure Layer (T K U : Type) [Fintype K] (p q : T → ℕ) (D : ℕ) where
  fn : T → (K → Bool) → Bool
  zero : ∀ a, fn a (fun _ => false) = false
  budget : ∀ a, sensitivity (fn a) ≤ D * p a
  block : (a : T) → U × Fin (q a) → Finset K
  hit : ∀ a j, fn a (flip (fun _ => false) (block a j)) ≠ fn a (fun _ => false)
  sep : ∀ a, Pairwise fun j l => Disjoint (block a j) (block a l)

private noncomputable def advance {T I K U : Type} [Fintype I] [Fintype K]
    {p q : T → ℕ} {s b D : ℕ} (P : Plan T I p q s b) (R : Layer T K U p q D) :
    Layer T (I × K) (Fin b × U) p q (D*s) := by
  classical
  let g (a : T) (i : I) := R.fn (P.kind a i)
  let root (a : T) (x : I × K → Bool) := P.gate a (rows (g a) x)
  let occ (a : T) (j : (Fin b × U) × Fin (q a)) : Fin b × Fin (q a) := (j.1.1,j.2)
  let key (a : T) (i : I) (j : (Fin b × U) × Fin (q a)) :
      U × Fin (q (P.kind a i)) := (j.1.2, P.tag a i (occ a j))
  let B (a : T) (j : (Fin b × U) × Fin (q a)) : Finset (I × K) :=
    Finset.univ.filter fun v =>
      v.1 ∈ P.useRow a (occ a j) ∧ v.2 ∈ R.block (P.kind a v.1) (key a v.1 j)
  have rz (a : T) : rows (g a) (fun _ => false) = fun _ => false := by
    funext i
    exact R.zero _
  refine ⟨root, fun a => ?_, fun a => ?_, B, fun a j => ?_, fun a => ?_⟩
  · change P.gate a (rows (g a) (fun _ => false)) = false
    rw [rz, P.zero]
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    let v := rows (g a) x
    calc
      sensitivityAt (root a) x =
          cost (P.gate a) (fun i => sensitivityAt (g a i) (fun k => x (i,k))) v :=
        chain _ _ _
      _ ≤ D * cost (P.gate a) (fun i => p (P.kind a i)) v := by
        unfold cost
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        by_cases h : P.gate a (flip v {i}) ≠ P.gate a v
        · simp only [if_pos h]
          exact le_trans (Finset.le_sup (f := sensitivityAt (g a i)) (Finset.mem_univ _))
            (R.budget (P.kind a i))
        · simp [h]
      _ ≤ D * (s * p a) := Nat.mul_le_mul_left D (P.budget a v)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  · have eff : rows (g a) (flip (fun _ => false) (B a j)) =
        flip (fun _ => false) (P.useRow a (occ a j)) := by
      funext i
      by_cases hi : i ∈ P.useRow a (occ a j)
      · have rowEq : (fun k => flip (fun _ => false) (B a j) (i,k)) =
            flip (fun _ => false) (R.block (P.kind a i) (key a i j)) := by
          funext k
          simp [flip, B, hi]
        change R.fn (P.kind a i) _ = _
        rw [rowEq]
        have hn := R.hit (P.kind a i) (key a i j)
        rw [R.zero] at hn
        have bt (t : Bool) (h : t ≠ false) : t = true := by cases t <;> simp_all
        simpa [flip, hi] using bt _ hn
      · have rowEq : (fun k => flip (fun _ => false) (B a j) (i,k)) =
            fun _ => false := by
          funext k
          simp [flip, B, hi]
        change R.fn (P.kind a i) _ = _
        rw [rowEq, R.zero]
        simp [flip, hi]
    change P.gate a (rows (g a) _) ≠ P.gate a (rows (g a) _)
    rw [eff, rz]
    exact P.hit a _
  · intro j l hn
    apply Finset.disjoint_left.mpr
    rintro ⟨i,k⟩ hj hl
    have hj' : i ∈ P.useRow a (occ a j) ∧ k ∈ R.block (P.kind a i) (key a i j) := by
      simpa [B] using hj
    have hl' : i ∈ P.useRow a (occ a l) ∧ k ∈ R.block (P.kind a i) (key a i l) := by
      simpa [B] using hl
    have diff : key a i j ≠ key a i l := by
      intro he
      have t := P.uniqueTag a i (occ a j) (occ a l) hj'.1 hl'.1 (congrArg Prod.snd he)
      exact hn (Prod.ext (Prod.ext (congrArg Prod.fst t) (congrArg Prod.fst he))
        (congrArg Prod.snd t))
    exact Finset.disjoint_left.mp (R.sep _ diff) hj'.2 hl'.2

private noncomputable def initial {T : Type} (p q : T → ℕ) (Q : ℕ)
    (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q) : Layer T (Fin Q) Unit p q Q := by
  classical
  let pos (a : T) (j : Fin (q a)) : Fin Q := ⟨j.val, lt_of_lt_of_le j.isLt (hq a)⟩
  let f (_ : T) (x : Fin Q → Bool) := decide (∃ i, x i = true)
  refine ⟨f, ?_, ?_, fun a j => {pos a j.2}, ?_, ?_⟩
  · intro a
    simp [f]
  · intro a
    unfold sensitivity
    apply Finset.sup_le
    intro x _
    have h : sensitivityAt (f a) x ≤ Q := by
      unfold sensitivityAt
      exact (Finset.card_le_univ _).trans (by simp)
    exact h.trans (by simpa using Nat.mul_le_mul_left Q (hp a))
  · intro a j
    have he : ∃ i, flip (fun _ : Fin Q => false) {pos a j.2} i = true :=
      ⟨pos a j.2, by simp [flip]⟩
    simp [f, he]
  · intro a j l hn
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have e := (Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)
    exact hn (Prod.ext (Subsingleton.elim _ _) (Fin.ext (congrArg Fin.val e)))

/-- A finite typed gate plan gives actual Boolean tables at every depth, not
just feasible marginal profiles. Type `a` has `b^n * q a` disjoint sensitive
blocks at zero and sensitivity at most `Q * s^n * p a`. -/
theorem network_growth {T I : Type} [Fintype I] {p q : T → ℕ} {s b : ℕ}
    (P : Plan T I p q s b) (Q : ℕ) (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q)
    (n : ℕ) :
    ∃ (K U : Type) (fk : Fintype K) (fu : Fintype U),
      @Fintype.card U fu = b^n ∧ Nonempty (@Layer T K U fk p q (Q*s^n)) := by
  induction n with
  | zero =>
    refine ⟨Fin Q, Unit, inferInstance, inferInstance, by simp, ?_⟩
    simpa using (show Nonempty (Layer T (Fin Q) Unit p q Q) from
      ⟨initial p q Q hp hq⟩)
  | succ n ih =>
    obtain ⟨K,U,fk,fu,hU,⟨r⟩⟩ := ih
    letI : Fintype K := fk
    letI : Fintype U := fu
    refine ⟨I × K, Fin b × U, inferInstance, inferInstance, ?_, ?_⟩
    · simp [Fintype.card_prod, hU, pow_succ, Nat.mul_comm]
    · simpa only [pow_succ, Nat.mul_assoc] using
        (show Nonempty (Layer T (I × K) (Fin b × U) p q ((Q*s^n)*s)) from
          ⟨advance P r⟩)

end GateNetwork
```
