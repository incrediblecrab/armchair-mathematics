```lean
namespace PortScale

noncomputable def star {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => g (flip x {i}) ≠ g x

@[simp] theorem mem_star {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {x : I → Bool} {i : I} :
    i ∈ star g x ↔ g (flip x {i}) ≠ g x := by
  classical
  simp [star]

theorem composite_star {I : Type} [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (h : (i : I) → (J i → Bool) → Bool)
    (x : Sigma J → Bool) :
    star (fun y => g (fun i => h i (fun v => y ⟨i,v⟩))) x ⊆
      (star g (fun i => h i (fun v => x ⟨i,v⟩))).sigma
        (fun i => star (h i) (fun v => x ⟨i,v⟩)) := by
  classical
  rintro ⟨i,u⟩ hu
  let a (j : I) := h j (fun v => x ⟨j,v⟩)
  let b (j : I) := h j (fun v => flip x {⟨i,u⟩} ⟨j,v⟩)
  have diff : g b ≠ g a := mem_star.mp hu
  have off (j : I) (hj : j ≠ i) : b j = a j := by
    apply congrArg (h j)
    funext v
    have ne : (Sigma.mk j v : Sigma J) ≠ ⟨i,u⟩ :=
      fun e => hj (congrArg Sigma.fst e)
    simp [flip, ne]
  have on : b i = h i (flip (fun v => x ⟨i,v⟩) {u}) := by
    apply congrArg (h i)
    funext v
    by_cases hv : v = u
    · subst v
      simp [flip]
    · have ne : (Sigma.mk i v : Sigma J) ≠ ⟨i,u⟩ := by simpa using hv
      simp [flip, ne, hv]
  have hit : b i ≠ a i := by
    intro hi
    apply diff
    apply congrArg g
    funext j
    by_cases hj : j = i
    · subst j
      exact hi
    · exact off j hj
  have eq : b = flip a {i} := by
    funext j
    by_cases hj : j = i
    · subst j
      have aux {v w : Bool} (ne : v ≠ w) : v = !w := by
        cases v <;> cases w <;> simp_all
      simpa [flip] using aux hit
    · simpa [flip, hj] using off j hj
  exact Finset.mem_sigma.mpr
    ⟨mem_star.mpr (fun e => diff ((congrArg g eq).trans e)),
     mem_star.mpr (fun e => hit (on.trans e))⟩

abbrev Site (q : ℕ) := Fin q × Fin q × Fin 3

private def strip {q : ℕ} (x : Site q → Bool) (a : Fin q) :
    Fin q × Fin 3 → Bool := fun j => x (a,j)

private def tag {q : ℕ} (b : Fin q) (j : Fin q × Fin 3) : Bool :=
  decide (j.1 = b)

noncomputable def decode {q : ℕ} (x : Site q → Bool) : Bool := by
  classical
  exact decide (∃ a b : Fin q, strip x a = tag b)

private theorem decode_iff {q : ℕ} {x : Site q → Bool} :
    decode x = true ↔ ∃ a b : Fin q, strip x a = tag b := by
  classical
  simp [decode]

private theorem decode_zero (q : ℕ) : decode (fun _ : Site q => false) = false := by
  cases he : decode (fun _ : Site q => false) with
  | false => rfl
  | true =>
    obtain ⟨a,b,h⟩ := decode_iff.mp he
    have bad := congrFun h (b,0)
    simp [strip, tag] at bad

private def signal {q : ℕ} (ab : Fin q × Fin q) (u : Site q) : Bool :=
  decide (u.1 = ab.1 ∧ u.2.1 = ab.2)

private theorem decode_signal {q : ℕ} (ab : Fin q × Fin q) :
    decode (signal ab) = true := by
  apply decode_iff.mpr
  refine ⟨ab.1, ab.2, ?_⟩
  funext j
  simp [strip, signal, tag]

private theorem strip_other {q : ℕ} (x : Site q → Bool) (a : Fin q)
    (u : Fin q × Fin 3) {d : Fin q} (hd : d ≠ a) :
    strip (flip x {(a,u)}) d = strip x d := by
  funext j
  have ne : (d,j) ≠ (a,u) := fun e => hd (congrArg Prod.fst e)
  simp [strip, flip, ne]

private theorem strip_here {q : ℕ} (x : Site q → Bool) (a : Fin q)
    (u : Fin q × Fin 3) :
    strip (flip x {(a,u)}) a = flip (strip x a) {u} := by
  funext j
  by_cases hj : j = u <;> simp [strip, flip, hj]

private theorem unique_correction {q : ℕ} {x : Fin q × Fin 3 → Bool}
    {u v : Fin q × Fin 3} {b c : Fin q}
    (hu : flip x {u} = tag b) (hv : flip x {v} = tag c) : u = v := by
  have third : ∀ a d : Fin 3, ∃ l : Fin 3, l ≠ a ∧ l ≠ d := by decide
  obtain ⟨l,lu,lv⟩ := third u.2 v.2
  have nu : (b,l) ≠ u := fun e => lu (congrArg Prod.snd e)
  have nv : (b,l) ≠ v := fun e => lv (congrArg Prod.snd e)
  have bc : b = c := by
    by_contra ne
    have h₁ : x (b,l) = true := by
      simpa [flip, tag, nu] using congrFun hu (b,l)
    have h₂ : x (b,l) = false := by
      simpa [flip, tag, nv, ne] using congrFun hv (b,l)
    simp_all
  subst c
  by_contra ne
  have h := congrFun (hu.trans hv.symm) u
  cases hx : x u <;> simp [flip, ne, hx] at h

private theorem decode_cost {q : ℕ} (x : Site q → Bool) :
    (star decode x).card ≤ 3*q := by
  classical
  cases hx : decode x with
  | false =>
    have enter (a : Fin q) (u : Fin q × Fin 3) (hu : (a,u) ∈ star decode x) :
        ∃ b, flip (strip x a) {u} = tag b := by
      have ne := mem_star.mp hu
      have on : decode (flip x {(a,u)}) = true := by
        cases e : decode (flip x {(a,u)}) with
        | false => exact False.elim (ne (e.trans hx.symm))
        | true => rfl
      obtain ⟨d,b,hd⟩ := decode_iff.mp on
      by_cases da : d = a
      · subst d
        exact ⟨b, (strip_here x a u).symm.trans hd⟩
      · rw [strip_other x a u da] at hd
        have bad := decode_iff.mpr ⟨d,b,hd⟩
        simp_all
    have bound : Fintype.card ↥(star decode x) ≤ Fintype.card (Fin q) := by
      apply Fintype.card_le_of_injective (fun t : ↥(star decode x) => t.val.1)
      rintro ⟨⟨a,u⟩,hu⟩ ⟨⟨d,v⟩,hv⟩ he
      change a = d at he
      subst d
      obtain ⟨b,hb⟩ := enter a u hu
      obtain ⟨c,hc⟩ := enter a v hv
      have eq := unique_correction hb hc
      subst v
      rfl
    have small : (star decode x).card ≤ q := by simpa using bound
    omega
  | true =>
    obtain ⟨a,b,hab⟩ := decode_iff.mp hx
    have confined (t : Site q) (ht : t ∈ star decode x) : t.1 = a := by
      by_contra ne
      have keep : decode (flip x {t}) = true :=
        decode_iff.mpr ⟨a,b,(strip_other x t.1 t.2 (Ne.symm ne)).trans hab⟩
      exact (mem_star.mp ht) (keep.trans hx.symm)
    have bound : Fintype.card ↥(star decode x) ≤ Fintype.card (Fin q × Fin 3) := by
      apply Fintype.card_le_of_injective (fun t : ↥(star decode x) => t.val.2)
      intro u v he
      exact Subtype.ext (Prod.ext
        ((confined u.val u.property).trans (confined v.val v.property).symm) he)
    simpa [Nat.mul_comm] using bound

abbrev Pins {I : Type} (p : I → ℕ) := (i : I) × Site (p i)

noncomputable def plug {I : Type} (p : I → ℕ) (g : (I → Bool) → Bool)
    (x : Pins p → Bool) : Bool :=
  g (fun i => decode (fun v => x ⟨i,v⟩))

/-- Compile integer port prices into an ordinary total Boolean table. Each
coordinate of price `p i` supplies `p i * p i` independently routable blocks.
The sensitivity overhead is a single absolute factor, not a factor per port. -/
theorem homogenize {I K : Type} [Fintype I] [Fintype K]
    (p : I → ℕ) (g : (I → Bool) → Bool) (B : K → I → Bool) (L : ℕ)
    (zero : g (fun _ => false) = false) (wins : ∀ a, g (B a) = true)
    (addr : (i : I) → {a : K // B a i = true} ↪ (Fin (p i) × Fin (p i)))
    (budget : ∀ x, (∑ i ∈ star g x, p i) ≤ L) :
    Fintype.card K ≤ blockSensitivityAt (plug p g) (fun _ => false) ∧
      sensitivity (plug p g) ≤ 3*L := by
  classical
  let w (a : K) (z : Pins p) : Bool :=
    if h : B a z.1 = true then signal (addr z.1 ⟨a,h⟩) z.2 else false
  have win (a : K) : plug p g (w a) = true := by
    have eq : (fun i => decode (fun v : Site (p i) => w a ⟨i,v⟩)) = B a := by
      funext i
      by_cases e : B a i = true
      · simpa only [w, dif_pos e, decode_signal] using e.symm
      · have ef : B a i = false := by cases he : B a i <;> simp_all
        simpa only [w, dif_neg e, decode_zero] using ef.symm
    exact (congrArg g eq).trans (wins a)
  have z0 : plug p g (fun _ => false) = false := by
    simpa only [plug, decode_zero] using zero
  let E (a : K) : Finset (Pins p) := Finset.univ.filter fun z => w a z = true
  have ev (a : K) : plug p g (flip (fun _ => false) (E a)) = true := by
    have eq : flip (fun _ => false) (E a) = w a := by
      funext z
      cases h : w a z <;> simp [flip, E, h]
    rw [eq]
    exact win a
  have enon (a : K) : (E a).Nonempty := by
    by_contra hn
    have he : E a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have ee : flip (fun _ : Pins p => false) ∅ = (fun _ => false) := by
      funext j
      simp [flip]
    simpa only [he, ee, z0, Bool.false_eq_true] using ev a
  have alone {a c : K} {z : Pins p} (ha : z ∈ E a) (hc : z ∈ E c) : a = c := by
    obtain ⟨i,u⟩ := z
    have h₁ : w a ⟨i,u⟩ = true := (Finset.mem_filter.mp ha).2
    have h₂ : w c ⟨i,u⟩ = true := (Finset.mem_filter.mp hc).2
    by_cases ea : B a i = true
    · by_cases ec : B c i = true
      · have aa : u.1 = (addr i ⟨a,ea⟩).1 ∧ u.2.1 = (addr i ⟨a,ea⟩).2 := by
          simpa [w, ea, signal] using h₁
        have cc : u.1 = (addr i ⟨c,ec⟩).1 ∧ u.2.1 = (addr i ⟨c,ec⟩).2 := by
          simpa [w, ec, signal] using h₂
        have eq := (addr i).injective
          (Prod.ext (aa.1.symm.trans cc.1) (aa.2.symm.trans cc.2))
        exact congrArg Subtype.val eq
      · simp [w, ec] at h₂
    · simp [w, ea] at h₁
  constructor
  · let F := Finset.univ.image E
    have inj : Function.Injective E := by
      intro a c eq
      obtain ⟨i,hi⟩ := enon a
      exact alone hi (eq ▸ hi)
    have card : F.card = Fintype.card K := by
      dsimp only [F]
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    have sep : ∀ A ∈ F, ∀ D ∈ F, A ≠ D → Disjoint A D := by
      intro A hA D hD ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hD
      exact Finset.disjoint_left.mpr fun _ ha hc => ne (congrArg E (alone ha hc))
    have valid : ∀ A ∈ F, A.Nonempty ∧
        plug p g (flip (fun _ => false) A) ≠ plug p g (fun _ => false) := by
      intro A hA
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨enon a, by rw [ev a, z0] <;> decide⟩
    rw [← card]
    unfold blockSensitivityAt
    apply Finset.le_sup_of_le (Finset.mem_univ F)
    simp only [if_pos (And.intro sep valid), le_refl]
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    let y (i : I) := decode (fun v : Site (p i) => x ⟨i,v⟩)
    let T (i : I) := star decode (fun v : Site (p i) => x ⟨i,v⟩)
    have sub : star (plug p g) x ⊆ (star g y).sigma T :=
      composite_star g (fun i => @decode (p i)) x
    change (star (plug p g) x).card ≤ 3*L
    calc
      _ ≤ ((star g y).sigma T).card := Finset.card_le_card sub
      _ = ∑ i ∈ star g y, (T i).card := by simp only [Finset.card_sigma]
      _ ≤ ∑ i ∈ star g y, 3*p i :=
        Finset.sum_le_sum fun i _ => decode_cost (fun v : Site (p i) => x ⟨i,v⟩)
      _ = 3 * ∑ i ∈ star g y, p i := (Finset.mul_sum ..).symm
      _ ≤ 3*L := Nat.mul_le_mul_left 3 (budget y)

end PortScale
```
