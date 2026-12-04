```lean
namespace JointPort

noncomputable section

structure Gate where
  Axis : Type
  Key : Type
  [axes : Fintype Axis]
  [keys : Fintype Key]
  table : (Axis → Bool) → Bool
  word : Key → Axis → Bool
  price : Axis → ℕ
  zero : table (fun _ => false) = false
  hit : ∀ a, table (word a) = true
  load : ∀ i, (Finset.univ.filter (fun a => word a i = true)).card ≤ price i ^ 2

attribute [instance] Gate.axes Gate.keys

private def cost {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (p : I → ℕ) (w : Bool → ℕ) (x : I → Bool) : ℕ :=
  ∑ i, if f (flip x {i}) ≠ f x then p i * w (x i) else 0

def Budget (A : Gate) (w : Bool → ℕ) (L : ℕ) : Prop :=
  ∀ x, cost A.table A.price w x ≤ L * w (A.table x)

private def rows {I J : Type} (g : (J → Bool) → Bool)
    (z : I × J → Bool) : I → Bool :=
  fun i => g (fun j => z (i,j))

private theorem rows_rectangle {I J : Type} (g : (J → Bool) → Bool)
    (x : I → Bool) (y : J → Bool)
    (hz : g (fun _ => false) = false) (hy : g y = true) :
    rows g (fun ij => x ij.1 && y ij.2) = x := by
  funext i
  cases h : x i <;> simp [rows, h, hz, hy]

private def tensor (A B : Gate) : Gate where
  Axis := A.Axis × B.Axis
  Key := A.Key × B.Key
  axes := inferInstance
  keys := inferInstance
  table := fun z => A.table (rows B.table z)
  word := fun ab ij => A.word ab.1 ij.1 && B.word ab.2 ij.2
  price := fun ij => A.price ij.1 * B.price ij.2
  zero := by
    have e : rows B.table (fun _ : A.Axis × B.Axis => false) =
        (fun _ : A.Axis => false) := by
      funext i
      exact B.zero
    exact (congrArg A.table e).trans A.zero
  hit := by
    intro ab
    rw [rows_rectangle B.table (A.word ab.1) (B.word ab.2) B.zero (B.hit _)]
    exact A.hit _
  load := by
    classical
    rintro ⟨i,j⟩
    let S := Finset.univ.filter (fun a => A.word a i = true)
    let T := Finset.univ.filter (fun b => B.word b j = true)
    have e : (Finset.univ.filter (fun ab : A.Key × B.Key =>
        (A.word ab.1 i && B.word ab.2 j) = true)) = S.product T := by
      ext ab
      simp [S, T]
    change (Finset.univ.filter (fun ab : A.Key × B.Key =>
      (A.word ab.1 i && B.word ab.2 j) = true)).card ≤ (A.price i * B.price j)^2
    rw [e]
    calc
      (S.product T).card = S.card * T.card := by
        first
        | exact Finset.card_product S T
        | exact Finset.card_product
        | change (S ×ˢ T).card = _; rw [Finset.card_product]
      _ ≤ A.price i ^ 2 * B.price j ^ 2 := Nat.mul_le_mul (A.load i) (B.load j)
      _ = _ := (mul_pow _ _ 2).symm

private theorem other_bit {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem rows_toggle {I J : Type} (g : (J → Bool) → Bool)
    (z : I × J → Bool) (i : I) (j : J) :
    rows g (flip z {(i,j)}) =
      if g (flip (fun b => z (i,b)) {j}) = g (fun b => z (i,b))
      then rows g z else flip (rows g z) {i} := by
  classical
  funext a
  have coord :
      rows g (flip z {(i,j)}) a =
        if a = i then g (flip (fun b => z (i,b)) {j}) else rows g z a := by
    by_cases ha : a = i
    · subst a
      rw [if_pos rfl]
      apply congrArg g
      funext b
      simp [flip]
    · rw [if_neg ha]
      apply congrArg g
      funext b
      simp [flip, ha]
  rw [coord]
  by_cases h : g (flip (fun b => z (i,b)) {j}) = g (fun b => z (i,b))
  · rw [if_pos h]
    by_cases ha : a = i
    · subst a
      simp [rows, h]
    · rw [if_neg ha]
  · rw [if_neg h]
    by_cases ha : a = i
    · subst a; simpa [flip, rows] using other_bit h
    · simp [flip, ha]

private theorem tensor_cost (A B : Gate) (w : Bool → ℕ)
    (z : A.Axis × B.Axis → Bool) :
    cost (tensor A B).table (tensor A B).price w z =
      ∑ i, if A.table (flip (rows B.table z) {i}) ≠ A.table (rows B.table z)
        then A.price i * cost B.table B.price w (fun j => z (i,j)) else 0 := by
  classical
  unfold cost
  change (∑ ij : A.Axis × B.Axis,
    if A.table (rows B.table (flip z {ij})) ≠ A.table (rows B.table z)
    then (A.price ij.1 * B.price ij.2) * w (z ij) else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ho : A.table (flip (rows B.table z) {i}) ≠ A.table (rows B.table z)
  · rw [if_pos ho, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [rows_toggle]
    by_cases hi : B.table (flip (fun b => z (i,b)) {j}) = B.table (fun b => z (i,b))
    · simp [hi]
    · simp [hi, ho, mul_assoc]
  · rw [if_neg ho]
    apply Finset.sum_eq_zero
    intro j _
    rw [rows_toggle]
    by_cases hi : B.table (flip (fun b => z (i,b)) {j}) = B.table (fun b => z (i,b))
    · simp [hi]
    · simp [hi, ho]

private theorem tensor_budget (A B : Gate) (w : Bool → ℕ) {L M : ℕ}
    (hA : Budget A w L) (hB : Budget B w M) :
    Budget (tensor A B) w (L*M) := by
  classical
  intro z
  let y : A.Axis → Bool := rows B.table z
  calc
    _ = ∑ i, if A.table (flip y {i}) ≠ A.table y
        then A.price i * cost B.table B.price w (fun j => z (i,j)) else 0 :=
      tensor_cost A B w z
    _ ≤ ∑ i, if A.table (flip y {i}) ≠ A.table y
        then A.price i * (M * w (y i)) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : A.table (flip y {i}) ≠ A.table y
      · simpa only [if_pos h] using
          Nat.mul_le_mul_left (A.price i) (hB (fun j => z (i,j)))
      · simp [h]
    _ = M * cost A.table A.price w y := by
      rw [cost, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ ≤ M * (L * w (A.table y)) := Nat.mul_le_mul_left _ (hA y)
    _ = _ := by change _ = L*M*w (A.table y); ring

private def tower (A : Gate) : ℕ → Gate
  | 0 => A
  | k+1 => tensor A (tower A k)

private theorem tower_keys (A : Gate) (k : ℕ) :
    Fintype.card (tower A k).Key = (Fintype.card A.Key)^(k+1) := by
  induction k with
  | zero =>
    calc
      _ = Fintype.card A.Key :=
        Fintype.card_congr (show (tower A 0).Key ≃ A.Key from Equiv.refl _)
      _ = _ := (pow_one _).symm
  | succ k ih =>
    change Fintype.card (A.Key × (tower A k).Key) = _
    rw [Fintype.card_prod, ih, pow_succ' (Fintype.card A.Key) (k+1)]

private theorem tower_budget (A : Gate) (w : Bool → ℕ) {L : ℕ}
    (h : Budget A w L) (k : ℕ) : Budget (tower A k) w (L^(k+1)) := by
  induction k with
  | zero => simpa [tower] using h
  | succ k ih =>
    rw [tower, pow_succ' L (k+1)]
    exact tensor_budget _ _ _ h ih

private theorem forget_weights (A : Gate) (w : Bool → ℕ) {L : ℕ}
    (hw : ∀ b, 0 < w b) (h : Budget A w L) :
    Budget A (fun _ => 1) (L * (w false + w true)) := by
  classical
  intro x
  calc
    _ ≤ cost A.table A.price w x := by
      unfold cost
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact Nat.mul_le_mul_left _ (hw (x i))
      · rfl
    _ ≤ L * w (A.table x) := h x
    _ ≤ L * (w false + w true) := by
      apply Nat.mul_le_mul_left
      cases A.table x <;> omega
    _ = _ := (Nat.mul_one _).symm

private theorem overtake (a b c : ℕ) (hab : a < b) :
    ∃ k : ℕ, c * a^(k+1) < b^(k+1) := by
  by_cases ha : a = 0
  · exact ⟨0, by simpa [ha] using hab⟩
  have grow (k : ℕ) : (a+k+1)*a^k ≤ (a+1)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = ((a+(k+1)+1)*a)*a^k := by rw [pow_succ a k]; ring
        _ ≤ ((a+k+1)*(a+1))*a^k := by
          apply Nat.mul_le_mul_right
          nlinarith
        _ = ((a+k+1)*a^k)*(a+1) := by ring
        _ ≤ (a+1)^(k+1)*(a+1) := Nat.mul_le_mul_right _ ih
        _ = _ := (pow_succ _ _).symm
  let k := c*a
  refine ⟨k, ?_⟩
  calc
    c * a^(k+1) = (c*a)*a^k := by rw [pow_succ]; ring
    _ < (a+k+1)*a^k := by
      apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero ha) _)
      dsimp [k]
      omega
    _ ≤ (a+1)^(k+1) := grow k
    _ ≤ b^(k+1) := by gcongr <;> omega

/-- A tensor power converts a strict joint port-and-colour seed into a strict
port-only seed. The colour-weight loss is paid once, not at every level. -/
theorem remove_colour_weights (A : Gate) (w : Bool → ℕ) (L : ℕ)
    (hw : ∀ b, 0 < w b) (budget : Budget A w L)
    (gap : L^2 < Fintype.card A.Key) :
    ∃ G : Gate, ∃ D : ℕ, D^2 < Fintype.card G.Key ∧ Budget G (fun _ => 1) D := by
  let c := w false + w true
  obtain ⟨k, hk⟩ := overtake (L^2) (Fintype.card A.Key) (c^2) gap
  refine ⟨tower A k, L^(k+1)*c, ?_,
    forget_weights _ w hw (tower_budget A w budget k)⟩
  calc
    (L^(k+1)*c)^2 = c^2*(L^2)^(k+1) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k+1) 2]
      exact Nat.mul_comm _ _
    _ < (Fintype.card A.Key)^(k+1) := hk
    _ = Fintype.card (tower A k).Key := (tower_keys A k).symm

end
end JointPort
```
