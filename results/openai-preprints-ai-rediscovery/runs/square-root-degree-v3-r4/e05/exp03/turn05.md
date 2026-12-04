```lean
namespace OrbitReduction
open Classical
noncomputable section

private def splitCube (I J : Type*) : Cube (I ⊕ J) ≃ Cube I × Cube J where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

private theorem avg_inst {α : Type*} (i j : Fintype α) (g : α → ℝ) :
    @average α i g = @average α j g := by
  rw [Subsingleton.elim i j]

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) :
    average (fun x => g (e x)) = average g := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem avg_pair {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β → ℝ) :
    average (fun p : α × β => g p.1 p.2) = average (fun b => average (fun a => g a b)) := by
  unfold average
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  ring

private theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, hn]

private theorem avg_split {I J : Type*} [Fintype I] [Fintype J]
    (g : Cube I → Cube J → ℝ) :
    average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      average (fun u => average (fun y => g y u)) :=
  (avg_equiv (splitCube I J) (fun p => g p.1 p.2)).trans (avg_pair g)

private theorem coeff_eq {I : Type*} [Fintype I] (j : Fintype (Cube I))
    (f : Cube I → ℝ) (s : Finset I) :
    fourierCoeff f s = @average _ j (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact avg_inst _ _ _

private def permCube {I K : Type*} (e : I ≃ K) : Cube K ≃ Cube I where
  toFun y := y ∘ e
  invFun y := y ∘ e.symm
  left_inv y := by funext i; simp [Function.comp]
  right_inv y := by funext i; simp [Function.comp]

private theorem char_map {I K : Type*} (e : I ≃ K) (s : Finset I) (x : Cube K) :
    character (s.map e.toEmbedding) x = character s (x ∘ e) := by
  simp [character, Function.comp]

theorem coeff_perm {I K : Type*} [Fintype I] [Fintype K] (e : I ≃ K)
    (f : Cube I → ℝ) (s : Finset K) :
    fourierCoeff (fun x => f (x ∘ e)) s =
      fourierCoeff f (s.map e.symm.toEmbedding) := by
  rw [coeff_eq (inferInstance : Fintype (Cube K)), coeff_eq (inferInstance : Fintype (Cube I))]
  let h := fun y : Cube I => f y * character (s.map e.symm.toEmbedding) y
  calc
    _ = average (fun x => h (permCube e x)) := by
          congr 1
          funext x
          dsimp only [h]
          rw [char_map]
          simp [permCube, Function.comp_def]
    _ = _ := avg_equiv (permCube e) h

private theorem coeff_zero {I : Type*} [Fintype I] (f : Cube I → ℝ) (s : Finset I)
    (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  by_contra hn
  exact (not_le_of_gt h) (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

theorem degree_perm_le {I K : Type*} [Fintype I] [Fintype K] (e : I ≃ K)
    (f : Cube I → ℝ) : fourierDegree (fun x => f (x ∘ e)) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [coeff_perm] at hn
  by_contra! h
  exact hn (coeff_zero _ _ (by simpa using h))

theorem sum_perm {I K : Type*} [Fintype I] [Fintype K] (e : I ≃ K)
    (f : Cube I → ℝ) : singletonSum (fun x => f (x ∘ e)) = singletonSum f := by
  unfold singletonSum
  simp_rw [coeff_perm, Finset.map_singleton]
  exact e.symm.sum_comp (fun j => fourierCoeff f {j})

def route {I J : Type*} (f : Cube I → ℝ) (p : Cube J → Equiv.Perm I)
    (x : Cube (I ⊕ J)) : ℝ := f ((x ∘ Sum.inl) ∘ p (x ∘ Sum.inr))

theorem route_coeff {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (s : Finset I) (t : Finset J) :
    fourierCoeff (route f p) (s.disjSum t) =
      average (fun u => fourierCoeff f (s.map (p u).symm.toEmbedding) * character t u) := by
  let g := fun (y : Cube I) (u : Cube J) => (f (y ∘ p u) * character s y) * character t u
  calc
    _ = average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
      rw [coeff_eq (inferInstance : Fintype (Cube (I ⊕ J)))]
      congr 1
      funext x
      simp only [g, route, character, Finset.prod_disjSum, Function.comp_apply, mul_assoc]
    _ = _ := (avg_split g).trans (by
      congr 1
      funext u
      rw [← coeff_perm (p u) f s, coeff_eq (inferInstance : Fintype (Cube I))]
      simp only [g, average, Finset.sum_mul, mul_assoc])

theorem route_data {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (i : I) :
    fourierCoeff (route f p) {Sum.inl i} =
      average (fun u => fourierCoeff f {(p u).symm i}) := by
  have hs : ({i} : Finset I).disjSum (∅ : Finset J) = {Sum.inl i} := by
    ext a; cases a <;> simp
  rw [← hs, route_coeff]
  simp [character]

private theorem route_flat_data {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I)
    (hu : ∀ (i : I) (j : Fintype (Cube J)) (g : I → ℝ),
      @average _ j (fun u => g ((p u).symm i)) = average g) (i : I) :
    fourierCoeff (route f p) {Sum.inl i} = (Fintype.card I : ℝ)⁻¹ * singletonSum f := by
  calc
    _ = average (fun u => fourierCoeff f {(p u).symm i}) := route_data f p i
    _ = average (fun k : I => fourierCoeff f {k}) := hu i _ (fun k => fourierCoeff f {k})
    _ = _ := rfl

theorem route_degree {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) :
    fourierDegree (route f p) ≤ fourierDegree f + Fintype.card J := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! h
  have hcard := Finset.card_disjSum s.toLeft s.toRight
  rw [Finset.toLeft_disjSum_toRight] at hcard
  have hb := Finset.card_le_univ s.toRight
  have hl : fourierDegree f < s.toLeft.card := by omega
  apply hn
  rw [← Finset.toLeft_disjSum_toRight (u := s), route_coeff]
  have hz (u : Cube J) : fourierCoeff f (s.toLeft.map (p u).symm.toEmbedding) = 0 :=
    coeff_zero _ _ (by simpa using hl)
  simp [hz, average]

def shift {M : Type*} (v : Cube M) : Equiv.Perm (Cube M) where
  toFun i a := Bool.xor (i a) (v a)
  invFun i a := Bool.xor (i a) (v a)
  left_inv i := by funext a; dsimp; cases i a <;> cases v a <;> rfl
  right_inv i := by funext a; dsimp; cases i a <;> cases v a <;> rfl

def delta {M : Type*} (u : Cube (Option M)) : Cube M :=
  fun a => Bool.xor (u (some a)) (u none)

def gadget {M : Type*} (f : Cube (Cube M) → ℝ) :=
  route f (fun u => shift (delta u))

private def addrEquiv {M : Type*} (i : Cube M) : Cube (Option M) ≃ Cube M × Bool where
  toFun u := ((shift (delta u)).symm i, u none)
  invFun z := fun a => match a with
    | none => z.2
    | some b => Bool.xor (Bool.xor (i b) (z.1 b)) z.2
  left_inv u := by
    funext a
    cases a with
    | none => rfl
    | some b =>
      change Bool.xor (Bool.xor (i b) (Bool.xor (i b) (Bool.xor (u (some b)) (u none)))) (u none) = _
      cases i b <;> cases u (some b) <;> cases u none <;> rfl
  right_inv z := by
    refine Prod.ext ?_ ?_
    · funext b
      change Bool.xor (i b) (Bool.xor (Bool.xor (Bool.xor (i b) (z.1 b)) z.2) z.2) = z.1 b
      cases i b <;> cases z.1 b <;> cases z.2 <;> rfl
    · rfl

private theorem addr_average {M : Type*} [Fintype M] (i : Cube M) (g : Cube M → ℝ) :
    average (fun u : Cube (Option M) => g ((shift (delta u)).symm i)) = average g := by
  calc
    _ = average (fun z : Cube M × Bool => g z.1) :=
      avg_equiv (addrEquiv i) (fun z : Cube M × Bool => g z.1)
    _ = average (fun _ : Bool => average g) := avg_pair (fun j (_ : Bool) => g j)
    _ = _ := avg_const (average g)

private theorem addr_average_any {M : Type*} [Fintype M] (i : Cube M)
    (j : Fintype (Cube (Option M))) (k : Fintype (Cube M)) (g : Cube M → ℝ) :
    @average _ j (fun u => g ((shift (delta u)).symm i)) = @average _ k g := by
  calc
    _ = average (fun u : Cube (Option M) => g ((shift (delta u)).symm i)) := avg_inst _ _ _
    _ = average g := addr_average i g
    _ = _ := avg_inst _ _ _

set_option maxHeartbeats 2000000 in
theorem gadget_data {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) (i : Cube M) :
    fourierCoeff (gadget f) {Sum.inl i} =
      (Fintype.card (Cube M) : ℝ)⁻¹ * singletonSum f := by
  unfold gadget
  exact route_flat_data (I := Cube M) (J := Option M) f (fun u => shift (delta u))
    (fun k j g => addr_average_any k j (inferInstance : Fintype (Cube M)) g) i

theorem gadget_degree {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) :
    fourierDegree (gadget f) ≤ fourierDegree f + Fintype.card M + 1 := by
  simpa [gadget, Nat.add_assoc] using route_degree f (fun u => shift (delta u))

private theorem sign_not (b : Bool) : sign (!b) = - sign b := by cases b <;> simp [sign]

private def flipAt {J : Type*} (j : J) : Equiv.Perm (Cube J) where
  toFun u k := if k = j then !(u k) else u k
  invFun u k := if k = j then !(u k) else u k
  left_inv u := by funext k; by_cases h : k = j <;> simp [h]
  right_inv u := by funext k; by_cases h : k = j <;> simp [h]

private theorem avg_char_zero {J : Type*} [Fintype J] (t : Finset J) (ht : t.Nonempty)
    (a : ℝ) : average (fun u => a * character t u) = 0 := by
  obtain ⟨j, hj⟩ := ht
  have hprod (u : Cube J) :
      character t u = sign (u j) * ∏ k ∈ t.erase j, sign (u k) := by
    calc
      _ = character (insert j (t.erase j)) u := by rw [Finset.insert_erase hj]
      _ = _ := by
        unfold character
        rw [Finset.prod_insert (by simp : j ∉ t.erase j)]
  have hc (u : Cube J) : character t (flipAt j u) = -character t u := by
    have hp : (∏ k ∈ t.erase j, sign (flipAt j u k)) = ∏ k ∈ t.erase j, sign (u k) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [flipAt, (Finset.mem_erase.mp hk).1]
    rw [hprod (flipAt j u), hprod u, hp]
    simp [flipAt, sign_not]
  let g := fun u : Cube J => a * character t u
  have hh := avg_equiv (flipAt j) g
  have hn : (fun u => g (flipAt j u)) = fun u => -g u := by
    funext u
    simp [g, hc]
  rw [hn] at hh
  change average g = 0
  simp only [average, Finset.sum_neg_distrib, mul_neg] at hh ⊢
  linarith only [hh]

theorem route_address {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (j : J) : fourierCoeff (route f p) {Sum.inr j} = 0 := by
  have hs : (∅ : Finset I).disjSum {j} = {Sum.inr j} := by ext a; cases a <;> simp
  rw [← hs, route_coeff]
  simp only [Finset.map_empty]
  exact avg_char_zero {j} (Finset.singleton_nonempty j) _

theorem gadget_sum {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) :
    singletonSum (gadget f) = singletonSum f := by
  unfold singletonSum
  rw [Fintype.sum_sum_type]
  simp_rw [gadget_data, show ∀ j : Option M, fourierCoeff (gadget f) {Sum.inr j} = 0 from
    route_address _ _]
  have hn : (Fintype.card (Cube M) : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, ← mul_assoc, hn, singletonSum]

def Antipodal {I : Type*} (f : Cube I → ℝ) := ∀ x, f (fun i => !(x i)) = - f x

theorem gadget_boolean {M : Type*} {f : Cube (Cube M) → ℝ} (hf : IsBoolean f) :
    IsBoolean (gadget f) := fun _ => hf _

private theorem delta_not {M : Type*} (u : Cube (Option M)) :
    delta (fun j => !(u j)) = delta u := by
  funext a
  change Bool.xor (!(u (some a))) (!(u none)) = Bool.xor (u (some a)) (u none)
  cases u (some a) <;> cases u none <;> rfl

theorem gadget_antipodal {M : Type*} {f : Cube (Cube M) → ℝ} (hf : Antipodal f) :
    Antipodal (gadget f) := by
  intro x
  let u : Cube (Option M) := x ∘ Sum.inr
  change f (fun i => !(x (.inl (shift (delta (fun j => !(u j))) i)))) =
    - f (fun i => x (.inl (shift (delta u) i)))
  rw [delta_not u]
  exact hf _

def toggle {M : Type*} (b : Cube M) (u : Cube (Option M)) : Cube (Option M)
  | none => u none
  | some a => u (some a) ^^ b a

def move {M : Type*} (b : Cube M) (x : Cube (Cube M ⊕ Option M)) :
    Cube (Cube M ⊕ Option M) :=
  Sum.elim (fun i => x (.inl (shift b i))) (toggle b (x ∘ Sum.inr))

theorem move_twice {M : Type*} (b : Cube M) (x : Cube (Cube M ⊕ Option M)) :
    move b (move b x) = x := by
  funext a
  cases a with
  | inl i =>
    change x (.inl (shift b (shift b i))) = x (.inl i)
    rw [show shift b (shift b i) = i from (shift b).left_inv i]
  | inr j =>
    cases j with
    | none => rfl
    | some a =>
      change ((x (.inr (some a)) ^^ b a) ^^ b a) = x (.inr (some a))
      cases x (Sum.inr (some a)) <;> cases b a <;> rfl

theorem move_preserves {M : Type*} (f : Cube (Cube M) → ℝ) (b : Cube M)
    (x : Cube (Cube M ⊕ Option M)) : gadget f (move b x) = gadget f x := by
  apply congrArg f
  funext i
  apply congrArg (fun j => x (Sum.inl j))
  funext a
  change ((i a ^^ ((x (.inr (some a)) ^^ b a) ^^ x (.inr none))) ^^ b a) =
    (i a ^^ (x (.inr (some a)) ^^ x (.inr none)))
  cases i a <;> cases x (Sum.inr (some a)) <;> cases b a <;> cases x (Sum.inr none) <;> rfl

theorem move_transitive {M : Type*} (i j : Cube M) :
    ∃ b : Cube M, ∀ x, move b x (.inl i) = x (.inl j) := by
  let b := fun a => i a ^^ j a
  refine ⟨b, fun x => ?_⟩
  have he : shift b i = j := by
    funext a
    change (i a ^^ (i a ^^ j a)) = j a
    cases i a <;> cases j a <;> rfl
  exact congrArg (fun k => x (Sum.inl k)) he

def pad {I J : Type*} (f : Cube I → ℝ) (x : Cube (I ⊕ J)) : ℝ := f (x ∘ Sum.inl)

theorem pad_coeff {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (s : Finset I) (t : Finset J) :
    fourierCoeff (pad f) (s.disjSum t) = if t = ∅ then fourierCoeff f s else 0 := by
  change fourierCoeff (route f (fun _ : Cube J => Equiv.refl I)) _ = _
  rw [route_coeff]
  have he : s.map (Equiv.refl I).symm.toEmbedding = s := by ext i; simp
  simp only [he]
  by_cases ht : t = ∅
  · subst t
    simp [character, avg_const]
  · rw [if_neg ht]
    exact avg_char_zero t (Finset.nonempty_iff_ne_empty.mpr ht) _

theorem pad_degree {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ) :
    fourierDegree (pad (J := J) f) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [← Finset.toLeft_disjSum_toRight (u := s), pad_coeff] at hn
  split_ifs at hn with ht
  · have hc := Finset.card_disjSum s.toLeft s.toRight
    rw [Finset.toLeft_disjSum_toRight, ht, Finset.card_empty, Nat.add_zero] at hc
    by_contra! h
    exact hn (coeff_zero _ _ (by omega))
  · exact (hn rfl).elim

theorem pad_sum {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ) :
    singletonSum (pad (J := J) f) = singletonSum f := by
  have hd (i : I) : fourierCoeff (pad (J := J) f) {Sum.inl i} = fourierCoeff f {i} := by
    change fourierCoeff (route f (fun _ : Cube J => Equiv.refl I)) _ = _
    rw [route_data]
    exact avg_const _
  have ha (j : J) : fourierCoeff (pad (J := J) f) {Sum.inr j} = 0 :=
    route_address f (fun _ : Cube J => Equiv.refl I) j
  unfold singletonSum
  rw [Fintype.sum_sum_type]
  simp [hd, ha]

theorem round_to_cube {M I : Type*} [Fintype M] [Fintype I]
    (hsize : Fintype.card I ≤ Fintype.card (Cube M))
    (f : Cube I → ℝ) (hB : IsBoolean f) (hA : Antipodal f) :
    ∃ g : Cube (Cube M) → ℝ, IsBoolean (gadget g) ∧ Antipodal (gadget g) ∧
      singletonSum (gadget g) = singletonSum f ∧
      fourierDegree (gadget g) ≤ fourierDegree f + Fintype.card M + 1 := by
  let J := Fin (Fintype.card (Cube M) - Fintype.card I)
  have hc : Fintype.card (I ⊕ J) = Fintype.card (Cube M) := by
    simp only [Fintype.card_sum, J, Fintype.card_fin]
    omega
  let e : I ⊕ J ≃ Cube M := Fintype.equivOfCardEq hc
  let q : Cube (I ⊕ J) → ℝ := pad f
  let g : Cube (Cube M) → ℝ := fun x => q (x ∘ e)
  have hBg : IsBoolean g := fun x => hB (fun i => x (e (.inl i)))
  have hAg : Antipodal g := fun x => hA (fun i => x (e (.inl i)))
  refine ⟨g, gadget_boolean hBg, gadget_antipodal hAg, ?_, ?_⟩
  · exact (gadget_sum g).trans ((sum_perm e q).trans (pad_sum (J := J) f))
  · have hd : fourierDegree g ≤ fourierDegree f :=
      (degree_perm_le e q).trans (pad_degree (J := J) f)
    exact (gadget_degree g).trans (Nat.add_le_add_right (Nat.add_le_add_right hd _) _)

end
end OrbitReduction
```
