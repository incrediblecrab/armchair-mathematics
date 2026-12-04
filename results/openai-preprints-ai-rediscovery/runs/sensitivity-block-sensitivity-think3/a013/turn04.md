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
      have tg := congrArg (fun z : U × Fin (q (P.kind a i)) => z.2) he
      have t := P.uniqueTag a i (occ a j) (occ a l) hj'.1 hl'.1 tg
      have h₁ := congrArg (fun z : Fin b × Fin (q a) => z.1) t
      have h₂ := congrArg (fun z : U × Fin (q (P.kind a i)) => z.1) he
      have h₃ := congrArg (fun z : Fin b × Fin (q a) => z.2) t
      exact hn (Prod.ext (Prod.ext h₁ h₂) h₃)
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
    have hval := congrArg (fun z : Fin Q => z.val) e
    exact hn (Prod.ext (Subsingleton.elim _ _) (Fin.ext hval))

theorem network_growth {T I : Type} [Fintype I] {p q : T → ℕ} {s b : ℕ}
    (H : Plan T I p q s b) (Q : ℕ) (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q)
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
          ⟨advance H r⟩)

private theorem indexed_le {J K : Type} [Fintype J] [Fintype K]
    (f : (K → Bool) → Bool) (x : K → Bool) (B : J → Finset K)
    (hit : ∀ j, f (flip x (B j)) ≠ f x)
    (sep : Pairwise fun j l => Disjoint (B j) (B l)) :
    Fintype.card J ≤ blockSensitivity f := by
  classical
  have ne (j : J) : (B j).Nonempty := by
    by_contra hn
    apply hit j
    apply congrArg f
    funext k
    exact if_neg (fun hk => hn ⟨k,hk⟩)
  have inj : Function.Injective B := by
    intro j l he
    by_contra h
    obtain ⟨i,hi⟩ := ne j
    have hl : i ∈ B l := he ▸ hi
    exact Finset.disjoint_left.mp (sep h) hi hl
  let C := Finset.univ.image B
  have good :
      (∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D) ∧
        (∀ A ∈ C, A.Nonempty ∧ f (flip x A) ≠ f x) := by
    constructor
    · intro A hA D hD h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hD
      exact sep (fun he => h (congrArg B he))
    · intro A hA
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨ne j, hit j⟩
  have size : C.card = Fintype.card J := by
    simp [C, Finset.card_image_of_injective _ inj]
  refine le_trans ?_ (Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x))
  rw [← size]
  unfold blockSensitivityAt
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ C))
  split_ifs with h
  · exact le_rfl
  · exact False.elim (h good)

private theorem fin_realize {J K : Type} [Fintype J] [Fintype K]
    (f : (K → Bool) → Bool) (B : J → Finset K)
    (hit : ∀ j, f (flip (fun _ => false) (B j)) ≠ f (fun _ => false))
    (sep : Pairwise fun j l => Disjoint (B j) (B l)) :
    ∃ g : (Fin (Fintype.card K) → Bool) → Bool,
      sensitivity g ≤ sensitivity f ∧ Fintype.card J ≤ blockSensitivity g := by
  classical
  let e := Fintype.equivFin K
  let g (x : Fin (Fintype.card K) → Bool) := f (fun i => x (e i))
  refine ⟨g, ?_, ?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    refine le_trans ?_ (Finset.le_sup (f := sensitivityAt f)
      (Finset.mem_univ (fun i => x (e i))))
    rw [count_edges g x, count_edges f]
    let d (u : Fin (Fintype.card K)) : ℕ := if g (flip x {u}) ≠ g x then 1 else 0
    calc
      (∑ u, d u) = ∑ i : K, d (e i) := (e.sum_comp d).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have tr : (fun l => flip x {e i} (e l)) = flip (fun l => x (e l)) {i} := by
          funext l
          by_cases h : l = i
          · subst l
            simp [flip]
          · have hn : e l ≠ e i := fun he => h (e.injective he)
            simp [flip, h, hn]
        simp only [d, g, tr]
  · let D (j : J) := (B j).map e.toEmbedding
    have memD (i : K) (j : J) : e i ∈ D j ↔ i ∈ B j := by
      constructor
      · intro h
        obtain ⟨k,hk,he⟩ := Finset.mem_map.mp h
        have hki : k = i := e.injective he
        exact hki ▸ hk
      · intro hi
        exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
    apply indexed_le g (fun _ => false) D
    · intro j
      have tr : (fun k => flip (fun _ => false) (D j) (e k)) =
          flip (fun _ => false) (B j) := by
        funext k
        simp only [flip, memD]
      change f (fun k => flip (fun _ => false) (D j) (e k)) ≠ f (fun _ => false)
      rw [tr]
      exact hit j
    · intro j l h
      apply Finset.disjoint_left.mpr
      intro u hj hl
      obtain ⟨i,rfl⟩ := e.surjective u
      exact Finset.disjoint_left.mp (sep h) ((memD i j).mp hj) ((memD i l).mp hl)

private theorem escape {t b : ℕ} (ht : t < b) (A : ℕ) :
    ∃ n : ℕ, A * t^n < b^n := by
  by_cases hz : t = 0
  · subst t
    exact ⟨1, by simpa using ht⟩
  have gain (n : ℕ) : (t+n) * t^n ≤ t * b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (t+(n+1))*t ≤ (t+n)*b := calc
        (t+(n+1))*t ≤ (t+n)*(t+1) := by nlinarith only [Nat.zero_le n]
        _ ≤ (t+n)*b := Nat.mul_le_mul_left _ ht
      have h₁ := Nat.mul_le_mul_right (t^n) h
      have h₂ := Nat.mul_le_mul_right b ih
      simp only [pow_succ]
      nlinarith only [h₁,h₂]
  let n := t*A
  refine ⟨n, ?_⟩
  by_contra! h
  have h₁ := gain n
  have h₂ := Nat.mul_le_mul_left t h
  have gap : t*A < t+n := by dsimp [n]; omega
  have h₃ := mul_lt_mul_of_pos_right gap (pow_pos (Nat.pos_of_ne_zero hz) n)
  nlinarith only [h₁,h₂,h₃]

/-- A plan whose packing grows faster than the square of its sensitivity
refutes the uniform real bound, even if its gates have different types. -/
theorem notP_of_plan {T I : Type} [Fintype I] {p q : T → ℕ} {s b : ℕ}
    (H : Plan T I p q s b) (Q : ℕ) (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q)
    (a : T) (ha : 0 < q a) (growth : s^2 < b) : ¬ P := by
  classical
  rintro ⟨C,hC⟩
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have bound (n : ℕ) : b^n ≤ (M*(Q*p a)^2)*(s^2)^n := by
    obtain ⟨K,U,fk,fu,hU,⟨r⟩⟩ := network_growth H Q hp hq n
    letI : Fintype K := fk
    letI : Fintype U := fu
    obtain ⟨g,gs,gb⟩ := fin_realize (r.fn a) (r.block a) (r.hit a) (r.sep a)
    have low : b^n * q a ≤ blockSensitivity g := by
      simpa [Fintype.card_prod, hU] using gb
    have hs : sensitivity g ≤ Q*s^n*p a := gs.trans (r.budget a)
    have hm : (blockSensitivity g : ℝ) ≤ (M : ℝ) * (sensitivity g : ℝ)^2 :=
      (hC _ g).trans (mul_le_mul_of_nonneg_right hM.le (sq_nonneg _))
    have ht : blockSensitivity g ≤ M*(sensitivity g)^2 := by exact_mod_cast hm
    have he : (s^2)^n = (s^n)^2 := calc
      (s^2)^n = s^(2*n) := (pow_mul _ _ _).symm
      _ = s^(n*2) := by rw [Nat.mul_comm 2 n]
      _ = (s^n)^2 := pow_mul _ _ _
    calc
      b^n = b^n * 1 := (Nat.mul_one _).symm
      _ ≤ b^n * q a := Nat.mul_le_mul_left _ ha
      _ ≤ blockSensitivity g := low
      _ ≤ M*(sensitivity g)^2 := ht
      _ ≤ M*(Q*s^n*p a)^2 := by gcongr
      _ = _ := by rw [he]; ring
  obtain ⟨n,hn⟩ := escape growth (M*(Q*p a)^2)
  exact (not_lt_of_ge (bound n)) hn

end GateNetwork
```
