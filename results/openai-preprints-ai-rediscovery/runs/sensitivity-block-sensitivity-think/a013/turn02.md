```lean
namespace MixedGrid

noncomputable def hit {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : ℕ := by
  classical
  exact if f (flip x {i}) = f x then 0 else 1

noncomputable def charge {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (w : I → ℕ) (u : Bool → ℕ) (x : I → Bool) : ℕ :=
  ∑ i, hit f x i * w i * u (x i)

noncomputable def mark {I : Type} (B : Finset I) : I → Bool := by
  classical
  exact fun i => decide (i ∈ B)

noncomputable def users {I J : Type} [Fintype J] (B : J → Finset I)
    (i : I) : Finset J := by
  classical
  exact Finset.univ.filter fun j => i ∈ B j

structure Seed (I J : Type) [Fintype I] [Fintype J] (u : Bool → ℕ) (s : ℕ) where
  table : (I → Bool) → Bool
  price : I → ℕ
  block : J → Finset I
  base : table (fun _ => false) = false
  accept : ∀ j, table (mark (block j)) = true
  cap : ∀ i, (users block i).card ≤ (price i) ^ 2
  budget : ∀ x, charge table price u x ≤ s * u (table x)

private def rows {I K : Type} (g : (K → Bool) → Bool)
    (x : I × K → Bool) : I → Bool :=
  fun i => g (fun k => x (i,k))

private def plug {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (x : I × K → Bool) : Bool :=
  f (rows g x)

private theorem opposite {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem hit_plug {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (x : I × K → Bool) (i : I) (k : K) :
    hit (plug f g) x (i,k) =
      hit f (rows g x) i * hit g (fun j => x (i,j)) k := by
  classical
  let r : K → Bool := fun j => x (i,j)
  change hit (plug f g) x (i,k) = hit f (rows g x) i * hit g r k
  have hr : (fun j => flip x {(i,k)} (i,j)) = flip r {k} := by
    funext j
    by_cases hj : j = k <;> simp [flip, r, hj]
  have hy : rows g (flip x {(i,k)}) i = g (flip r {k}) := congrArg g hr
  have other (a : I) (ha : a ≠ i) :
      rows g (flip x {(i,k)}) a = rows g x a := by
    apply congrArg g
    funext j
    simp [flip, ha]
  by_cases he : g (flip r {k}) = g r
  · have e : rows g (flip x {(i,k)}) = rows g x := by
      funext a
      by_cases ha : a = i
      · subst a
        exact hy.trans he
      · exact other a ha
    simp [hit, plug, e, he]
  · have e : rows g (flip x {(i,k)}) = flip (rows g x) {i} := by
      funext a
      by_cases ha : a = i
      · subst a
        calc
          rows g (flip x {(i,k)}) i = !(g r) := hy.trans (opposite he)
          _ = flip (rows g x) {i} i := by simp [flip, rows, r]
      · simpa [flip, ha] using (other a ha)
    simp [hit, plug, e, he]

private theorem charge_plug {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool)
    (w : I → ℕ) (z : K → ℕ) (u : Bool → ℕ) (x : I × K → Bool) :
    charge (plug f g) (fun v => w v.1 * z v.2) u x =
      ∑ i, (hit f (rows g x) i * w i) * charge g z u (fun k => x (i,k)) := by
  classical
  unfold charge
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hit_plug]
  change
    (hit f (rows g x) i * hit g (fun j => x (i,j)) k) *
        (w i * z k) * u (x (i,k)) =
      (hit f (rows g x) i * w i) *
        (hit g (fun j => x (i,j)) k * z k * u (x (i,k)))
  ac_rfl

private noncomputable def tensor {I J K T : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype T]
    {u : Bool → ℕ} {a b : ℕ} (A : Seed I J u a) (B : Seed K T u b) :
    Seed (I × K) (J × T) u (a*b) := by
  classical
  let rectangles : J × T → Finset (I × K) :=
    fun v => (A.block v.1).product (B.block v.2)
  refine ⟨plug A.table B.table, fun v => A.price v.1 * B.price v.2,
    rectangles, ?_, ?_, ?_, ?_⟩
  · have e : rows B.table (fun _ : I × K => false) = (fun _ => false) := by
      funext i
      exact B.base
    exact (congrArg A.table e).trans A.base
  · rintro ⟨j,t⟩
    have e : rows B.table (mark (rectangles (j,t))) = mark (A.block j) := by
      funext i
      change B.table (fun k => mark (rectangles (j,t)) (i,k)) = mark (A.block j) i
      by_cases hi : i ∈ A.block j
      · have r : (fun k => mark (rectangles (j,t)) (i,k)) = mark (B.block t) := by
          funext k
          simp [mark, rectangles, hi]
        rw [r, B.accept t] <;> simp [mark, hi]
      · have r : (fun k => mark (rectangles (j,t)) (i,k)) = (fun _ => false) := by
          funext k
          simp [mark, rectangles, hi]
        rw [r, B.base] <;> simp [mark, hi]
    exact (congrArg A.table e).trans (A.accept j)
  · rintro ⟨i,k⟩
    have e : users rectangles (i,k) = (users A.block i).product (users B.block k) := by
      apply Finset.ext
      rintro ⟨j,t⟩
      simp [users, rectangles]
    rw [e]
    calc
      ((users A.block i).product (users B.block k)).card =
          (users A.block i).card * (users B.block k).card := by
            first | exact Finset.card_product _ _ | exact Finset.card_product
      _ ≤ (A.price i)^2 * (B.price k)^2 := Nat.mul_le_mul (A.cap i) (B.cap k)
      _ = _ := (mul_pow _ _ _).symm
  · intro x
    rw [charge_plug]
    calc
      _ ≤ ∑ i, (hit A.table (rows B.table x) i * A.price i) *
            (b * u (rows B.table x i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ (B.budget (fun k => x (i,k)))
      _ = b * charge A.table A.price u (rows B.table x) := by
        rw [charge, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
      _ ≤ b * (a * u (A.table (rows B.table x))) :=
        Nat.mul_le_mul_left _ (A.budget _)
      _ = (a*b) * u (plug A.table B.table x) := by
        unfold plug
        ac_rfl

private theorem iterate_seed {I J : Type} [Fintype I] [Fintype J]
    {u : Bool → ℕ} {s : ℕ} (A : Seed I J u s) (k : ℕ) :
    ∃ (X Y : Type) (fx : Fintype X) (fy : Fintype Y),
      @Fintype.card Y fy = (Fintype.card J)^(k+1) ∧
      Nonempty (@Seed X Y fx fy u (s^(k+1))) := by
  induction k with
  | zero =>
    refine ⟨I, J, inferInstance, inferInstance, by simp, ?_⟩
    simpa using (show Nonempty (Seed I J u s) from ⟨A⟩)
  | succ k ih =>
    obtain ⟨X,Y,fx,fy,hc,⟨B⟩⟩ := ih
    letI : Fintype X := fx
    letI : Fintype Y := fy
    refine ⟨X × I, Y × J, inferInstance, inferInstance, ?_, ?_⟩
    · rw [Fintype.card_prod, hc, pow_succ (Fintype.card J) (k+1)]
    · rw [pow_succ s (k+1)]
      exact ⟨tensor B A⟩

private theorem strict_power (q m : ℕ) (hm : q < m) (D : ℕ) :
    ∃ k : ℕ, D * q^(k+1) < m^(k+1) := by
  by_cases hq : q = 0
  · subst q
    exact ⟨0, by simpa using hm⟩
  have grow (k : ℕ) : (q+(k+1))*q^k ≤ m^(k+1) := by
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      calc
        (q+(k+1+1))*q^(k+1) ≤ (q+(k+1+1))*q^(k+1)+(k+1)*q^k :=
          Nat.le_add_right _ _
        _ = ((q+(k+1))*q^k)*(q+1) := by rw [pow_succ q k]; ring
        _ ≤ m^(k+1)*m := Nat.mul_le_mul ih hm
        _ = m^(k+1+1) := (pow_succ _ _).symm
  let k := D*q
  refine ⟨k, lt_of_lt_of_le ?_ (grow k)⟩
  calc
    D*q^(k+1) = k*q^k := by rw [pow_succ]; dsimp [k]; ring
    _ < (q+(k+1))*q^k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega : 0 < q) _)

/-- Tensor powers remove the side prices at arbitrarily large prescribed excess,
while preserving the squared coordinate-load constraint. -/
theorem forget_side_prices {I J : Type} [Fintype I] [Fintype J]
    {u : Bool → ℕ} {s : ℕ} (A : Seed I J u s)
    (hu : ∀ c, 0 < u c) (excess : s^2 < Fintype.card J) (R : ℕ) :
    ∃ (X Y : Type) (fx : Fintype X) (fy : Fintype Y) (t : ℕ),
      R*t^2 < @Fintype.card Y fy ∧
      Nonempty (@Seed X Y fx fy (fun _ => 1) t) := by
  let D := u false + u true
  have top (c : Bool) : u c ≤ D := by cases c <;> dsimp [D] <;> omega
  obtain ⟨k,hk⟩ := strict_power (s^2) (Fintype.card J) excess (R*D^2)
  obtain ⟨X,Y,fx,fy,hc,⟨B⟩⟩ := iterate_seed A k
  letI : Fintype X := fx
  letI : Fintype Y := fy
  refine ⟨X,Y,fx,fy,s^(k+1)*D,?_,?_⟩
  · have e : (s^(k+1))^2 = (s^2)^(k+1) := by
      calc
        (s^(k+1))^2 = s^((k+1)*2) := (pow_mul _ _ _).symm
        _ = s^(2*(k+1)) := by rw [Nat.mul_comm (k+1) 2]
        _ = (s^2)^(k+1) := pow_mul _ _ _
    calc
      R*(s^(k+1)*D)^2 = (R*D^2)*(s^2)^(k+1) := by rw [mul_pow, e]; ring
      _ < (Fintype.card J)^(k+1) := hk
      _ = @Fintype.card Y fy := hc.symm
  · refine ⟨⟨B.table, B.price, B.block, B.base, B.accept, B.cap, ?_⟩⟩
    intro x
    simp only [Nat.mul_one]
    calc
      charge B.table B.price (fun _ => 1) x ≤ charge B.table B.price u x := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ (hu (x i))
      _ ≤ s^(k+1)*u (B.table x) := B.budget x
      _ ≤ s^(k+1)*D := Nat.mul_le_mul_left _ (top _)

end MixedGrid
```
