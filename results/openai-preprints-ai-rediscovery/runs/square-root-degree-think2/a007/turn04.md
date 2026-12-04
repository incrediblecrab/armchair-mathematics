```lean
namespace PivotShell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def raw (f : Cube ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ x, f x * character s x

private theorem normalized {κ : Type*} [Fintype κ] [J : Fintype (Cube κ)]
    (f : Cube κ → ℝ) (s : Finset κ) :
    fourierCoeff f s = @average _ J (fun x => f x * character s x) := by
  have swap (I : Fintype (Cube κ)) :
      @average _ I (fun x => f x * character s x) =
      @average _ J (fun x => f x * character s x) := by
    rw [Subsingleton.elim I J]
  unfold fourierCoeff
  exact swap _

private theorem raw_test (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s ≠ 0 ↔ raw f s ≠ 0 := by
  rw [normalized (J := (inferInstance : Fintype (Cube ι))), average]
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  simp [raw, hc]

private theorem raw_le (f : Cube ι → ℝ) (s : Finset ι) (h : raw f s ≠ 0) :
    s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (raw_test f s).2 h⟩

private def move (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

private theorem move_card (i : ι) (s : Finset ι) : s.card ≤ (move i s).card + 1 := by
  by_cases h : i ∈ s
  · simp only [move, if_pos h, Finset.card_erase_of_mem h]
    omega
  · simp [move, h]

private theorem move_character (i : ι) (s : Finset ι) (x : Cube ι) :
    sign (x i) * character s x = character (move i s) x := by
  by_cases h : i ∈ s
  · have eqn : character s x = sign (x i) * character (s.erase i) x := by
      calc
        _ = character (insert i (s.erase i)) x := by rw [Finset.insert_erase h]
        _ = _ := by simp [character]
    rw [move, if_pos h, eqn, ← mul_assoc]
    cases e : x i <;> simp [sign]
  · simp [move, h, character]

private noncomputable def aff (a : ℝ × (ι → ℝ)) (x : Cube ι) : ℝ :=
  a.1 + ∑ i, a.2 i * sign (x i)

private theorem affine_raw (f : Cube ι → ℝ) (a : ℝ × (ι → ℝ)) (s : Finset ι) :
    raw (fun x => f x * aff a x) s =
      a.1 * raw f s + ∑ i, a.2 i * raw f (move i s) := by
  classical
  calc
    _ = ∑ x : Cube ι, (a.1 * (f x * character s x) +
        ∑ i, a.2 i * (f x * character (move i s) x)) := by
      unfold raw
      apply Finset.sum_congr rfl
      intro x _
      simp only [aff, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
        ← move_character, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by
      unfold raw
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]

private theorem affine_degree (f : Cube ι → ℝ) (a : ℝ × (ι → ℝ)) :
    fourierDegree (fun x => f x * aff a x) ≤ fourierDegree f + 1 := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn := (raw_test _ s).1 (Finset.mem_filter.mp hs).2
  by_contra! bad
  have vanish (t : Finset ι) (ht : fourierDegree f < t.card) : raw f t = 0 := by
    by_contra h
    exact ht.not_ge (raw_le f t h)
  have vs := vanish s (by omega)
  have vm (i : ι) := vanish (move i s) (by have H := move_card i s; omega)
  exact hn (by rw [affine_raw]; simp [vs, vm])

private theorem affine_product_degree {β : Type*} (T : Finset β)
    (A : β → ℝ × (ι → ℝ)) (f : Cube ι → ℝ) :
    fourierDegree (fun x => f x * ∏ j ∈ T, aff (A j) x) ≤ fourierDegree f + T.card := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j T hj ih =>
    have h := (ih (fun x => f x * aff (A j) x)).trans
      (Nat.add_le_add_right (affine_degree f (A j)) T.card)
    simpa [hj, mul_assoc, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using h

def ones (x : Cube ι) : Finset ι := Finset.univ.filter (fun i => x i = true)

def rank (x : Cube ι) : ℕ := (ones x).card

private noncomputable def rootForm (r : ℝ) : ℝ × (ι → ℝ) :=
  ((Fintype.card ι : ℝ) / 2 - r, fun _ => -(1 / 2))

private theorem root_eval (r : ℝ) (x : Cube ι) :
    aff (rootForm r) x = (rank x : ℝ) - r := by
  classical
  have bit (i : ι) : (-(1/2) : ℝ) * sign (x i) =
      (if x i = true then (1 : ℝ) else 0) - 1/2 := by
    cases h : x i <;> norm_num [sign]
  have count : (∑ i, if x i = true then (1 : ℝ) else 0) = (rank x : ℝ) := by
    rw [← Finset.sum_filter]
    simp [rank, ones]
  simp only [aff, rootForm, bit, Finset.sum_sub_distrib, count, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

private theorem parity (x : Cube ι) :
    character Finset.univ x = (-1 : ℝ) ^ rank x := by
  classical
  change (∏ i, if x i = true then (-1 : ℝ) else 1) = _
  rw [Finset.prod_ite]
  simp [rank, ones]

noncomputable def shellMass (f : Cube ι → ℝ) (k : ℕ) : ℝ :=
  ∑ x, if rank x = k then f x else 0

noncomputable def live (f : Cube ι → ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card ι + 1)).filter (fun k => shellMass f k ≠ 0)

private theorem by_shell (f : Cube ι → ℝ) (H : ℕ → ℝ) :
    (∑ x, f x * H (rank x)) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), shellMass f k * H k := by
  classical
  symm
  simp only [shellMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hx : rank x ∈ Finset.range (Fintype.card ι + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ (ones x)))
  rw [Finset.sum_eq_single (rank x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => (h hx).elim

noncomputable def pinned (f : Cube ι → ℝ) (x : Cube ι) (S : Finset ι)
    (y : Cube ι) : ℝ := by
  classical
  exact if ∀ i, i ∉ S → y i = x i then f y else 0

private noncomputable def pin (j : ι) (b : Bool) : ℝ × (ι → ℝ) :=
  (1/2, fun i => if i = j then sign b / 2 else 0)

private theorem pin_eval (j : ι) (b : Bool) (y : Cube ι) :
    aff (pin j b) y = if y j = b then 1 else 0 := by
  classical
  cases b <;> cases h : y j <;> norm_num [aff, pin, ite_mul, sign, h]

private theorem pinned_degree (f : Cube ι → ℝ) (x : Cube ι) (S : Finset ι) :
    fourierDegree (pinned f x S) ≤ fourierDegree f + Sᶜ.card := by
  classical
  let A (j : ι) := pin j (x j)
  have eqn : pinned f x S = fun y => f y * ∏ j ∈ Sᶜ, aff (A j) y := by
    funext y
    by_cases h : ∀ i, i ∉ S → y i = x i
    · have hp : (∏ j ∈ Sᶜ, aff (A j) y) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        exact (pin_eval j (x j) y).trans (if_pos (h j (Finset.mem_compl.mp hj)))
      simp [pinned, h, hp]
    · have bad := h
      push_neg at bad
      obtain ⟨j, hj, he⟩ := bad
      have hp : (∏ j ∈ Sᶜ, aff (A j) y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hj)
          ((pin_eval j (x j) y).trans (if_neg he))
      simp [pinned, h, hp]
  rw [eqn]
  exact affine_product_degree Sᶜ A f

theorem face_shell_orthogonality {β : Type*} (f : Cube ι → ℝ) (x : Cube ι)
    (S : Finset ι) (T : Finset β) (r : β → ℝ)
    (small : fourierDegree f + T.card < S.card) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1), shellMass (pinned f x S) k *
      ((∏ j ∈ T, ((k : ℝ) - r j)) * (-1 : ℝ)^k)) = 0 := by
  classical
  let F := pinned f x S
  let A (j : β) := rootForm (ι := ι) (r j)
  let g (y : Cube ι) := F y * ∏ j ∈ T, aff (A j) y
  have eqn : raw g Finset.univ =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), shellMass F k *
        ((∏ j ∈ T, ((k : ℝ) - r j)) * (-1 : ℝ)^k) := by
    calc
      _ = ∑ y, F y * ((∏ j ∈ T, ((rank y : ℝ) - r j)) * (-1 : ℝ)^rank y) := by
        simp only [raw, g, A, root_eval, parity, mul_assoc]
      _ = _ := by_shell F _
  change (∑ k ∈ Finset.range (Fintype.card ι + 1), shellMass F k * _) = 0
  rw [← eqn]
  by_contra hn
  have hl := raw_le g Finset.univ hn
  have h₁ : fourierDegree g ≤ fourierDegree F + T.card := affine_product_degree T A F
  have h₂ : fourierDegree F ≤ fourierDegree f + (Fintype.card ι - S.card) := by
    simpa only [Finset.card_compl] using pinned_degree f x S
  have hc := Finset.card_le_univ S
  rw [Finset.card_univ] at hl
  omega

theorem face_shell_count (f : Cube ι → ℝ) (x : Cube ι) (S : Finset ι)
    (has : (live (pinned f x S)).Nonempty) :
    S.card + 1 ≤ fourierDegree f + (live (pinned f x S)).card := by
  classical
  let F := pinned f x S
  obtain ⟨k, hk⟩ := has
  change k ∈ live F at hk
  let T := (live F).erase k
  let p (j : ℕ) : ℝ := ∏ l ∈ T, ((j : ℝ) - l)
  have hkT : T.card = (live F).card - 1 := Finset.card_erase_of_mem hk
  have pos := Finset.card_pos.mpr (show (live F).Nonempty from ⟨k, hk⟩)
  by_contra! bad
  change fourierDegree f + (live F).card < S.card + 1 at bad
  have small : fourierDegree f + T.card < S.card := by omega
  have hz := face_shell_orthogonality f x S T (fun j : ℕ => (j : ℝ)) small
  change (∑ j ∈ Finset.range (Fintype.card ι + 1), shellMass F j * (p j * (-1 : ℝ)^j)) = 0 at hz
  have he : (∑ j ∈ Finset.range (Fintype.card ι + 1),
      shellMass F j * (p j * (-1 : ℝ)^j)) = shellMass F k * (p k * (-1 : ℝ)^k) := by
    apply Finset.sum_eq_single k
    · intro j hj hjk
      by_cases h : shellMass F j = 0
      · simp [h]
      · have hT : j ∈ T := Finset.mem_erase.mpr ⟨hjk, Finset.mem_filter.mpr ⟨hj, h⟩⟩
        have hp : p j = 0 := Finset.prod_eq_zero hT (sub_self (j : ℝ))
        simp [hp]
    · intro h
      exact (h (Finset.mem_filter.mp hk).1).elim
  have hp : p k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have h : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact sub_ne_zero.mpr (by exact_mod_cast h)
  exact (mul_ne_zero (Finset.mem_filter.mp hk).2 (mul_ne_zero hp (pow_ne_zero _ (by norm_num))))
    (he.symm.trans hz)

private theorem chain_eq {x y : Cube ι} (h : ones x ⊆ ones y) (e : rank x = rank y) :
    x = y := by
  have he : ones x = ones y := Finset.eq_of_subset_of_card_le h (le_of_eq e.symm)
  funext i
  have h' : i ∈ ones x ↔ i ∈ ones y := by rw [he]
  have eqn : x i = true ↔ y i = true := by simpa [ones] using h'
  cases hx : x i <;> cases hy : y i <;> simp_all

private theorem endpoint_live (f : Cube ι → ℝ) (x : Cube ι) (S : Finset ι) (hx : f x ≠ 0)
    (unique : ∀ y : Cube ι, (∀ i, i ∉ S → y i = x i) → rank y = rank x → y = x) :
    (live (pinned f x S)).Nonempty := by
  classical
  have eqn : shellMass (pinned f x S) (rank x) = f x := by
    unfold shellMass
    rw [Finset.sum_eq_single x]
    · simp [pinned]
    · intro y _ hy
      by_cases e : rank y = rank x
      · have hn : ¬ ∀ i, i ∉ S → y i = x i := fun h => hy (unique y h e)
        simp [pinned, hn, e]
      · simp [e]
    · simp
  exact ⟨rank x, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ (ones x))), eqn ▸ hx⟩⟩

-- u and v bound the numbers of additional nonzero signed shell masses
-- above and below each support point, respectively. Neither bound requires
-- the support to be an antichain or the point values to have one sign.
theorem comparable_shell_degree (f : Cube ι → ℝ) (mass : (∑ x, f x) ≠ 0)
    (u v : ℕ)
    (up : ∀ x, f x ≠ 0 → (live (pinned f x (ones x)ᶜ)).card ≤ u + 1)
    (down : ∀ x, f x ≠ 0 → (live (pinned f x (ones x))).card ≤ v + 1) :
    2 * Fintype.card ι ≤ 3 * fourierDegree f + u + v := by
  classical
  have has : (live f).Nonempty := by
    by_contra hn
    apply mass
    have H := by_shell f (fun _ => 1)
    simp only [mul_one] at H
    rw [H]
    apply Finset.sum_eq_zero
    intro k hk
    by_contra h
    exact hn ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩⟩
  let z : Cube ι := fun _ => false
  have whole : pinned f z Finset.univ = f := by funext y; simp [pinned]
  have total := face_shell_count f z Finset.univ (by rw [whole]; exact has)
  rw [whole, Finset.card_univ] at total
  have inc : live f ⊆ Finset.Icc (Fintype.card ι - (fourierDegree f + u))
      (fourierDegree f + v) := by
    intro k hk
    obtain ⟨x, hx, hr⟩ : ∃ x, f x ≠ 0 ∧ rank x = k := by
      by_contra hn
      apply (Finset.mem_filter.mp hk).2
      unfold shellMass
      apply Finset.sum_eq_zero
      intro y _
      split_ifs with h
      · by_contra hy
        exact hn ⟨y, hy, h⟩
      · rfl
    have hu := face_shell_count f x (ones x)ᶜ (endpoint_live f x _ hx (by
      intro y fixed e
      apply Eq.symm
      apply chain_eq _ e.symm
      intro i hi
      have he := fixed i (by simpa using hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans (Finset.mem_filter.mp hi).2⟩))
    have hd := face_shell_count f x (ones x) (endpoint_live f x _ hx (by
      intro y fixed e
      apply chain_eq _ e
      intro i hi
      by_contra hn
      have he := fixed i hn
      exact hn (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he.symm.trans (Finset.mem_filter.mp hi).2⟩)))
    have U := up x hx
    have V := down x hx
    rw [Finset.card_compl] at hu
    change Fintype.card ι - rank x + 1 ≤ _ at hu
    change rank x + 1 ≤ _ at hd
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have cap := Finset.card_le_card inc
  rw [Nat.card_Icc] at cap
  have pos := Finset.card_pos.mpr has
  omega

end PivotShell
```
