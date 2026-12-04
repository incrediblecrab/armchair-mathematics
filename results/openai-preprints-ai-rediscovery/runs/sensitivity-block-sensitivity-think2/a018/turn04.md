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
    have small : (star decode x).card ≤ q := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using bound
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
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm q 3]
      using bound

abbrev Pins {I : Type} (p : I → ℕ) := (i : I) × Site (p i)

noncomputable def plug {I : Type} (p : I → ℕ) (g : (I → Bool) → Bool)
    (x : Pins p → Bool) : Bool :=
  g (fun i => decode (fun v => x ⟨i,v⟩))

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
      · simpa only [w, dif_pos e] using ((decode_signal (addr i ⟨a,e⟩)).trans e.symm)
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
      exact ⟨enon a, by rw [ev a, z0]; decide⟩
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

structure Gate where
  I : Type
  K : Type
  [instI : Fintype I]
  [instK : Fintype K]
  p : I → ℕ
  g : (I → Bool) → Bool
  B : K → I → Bool
  L : ℕ
  zero : g (fun _ => false) = false
  wins : ∀ a, g (B a) = true
  addr : (i : I) → {a : K // B a i = true} ↪ (Fin (p i) × Fin (p i))
  budget : ∀ x, (∑ i ∈ star g x, p i) ≤ L

attribute [instance] Gate.instI Gate.instK

private def crossSlots {m n : ℕ} :
    (Fin m × Fin m) × (Fin n × Fin n) ↪ Fin (m*n) × Fin (m*n) where
  toFun z := (finProdFinEquiv (z.1.1,z.2.1), finProdFinEquiv (z.1.2,z.2.2))
  inj' := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ e
    have h₁ : (a,c) = (a',c') := finProdFinEquiv.injective (congrArg Prod.fst e)
    have h₂ : (b,d) = (b',d') := finProdFinEquiv.injective (congrArg Prod.snd e)
    cases h₁
    cases h₂
    rfl

private def productAddr (S T : Gate) (i : S.I) (j : T.I) :
    {a : S.K × T.K // (S.B a.1 i && T.B a.2 j) = true} ↪
      Fin (S.p i * T.p j) × Fin (S.p i * T.p j) := by
  let split (a : {a : S.K × T.K // (S.B a.1 i && T.B a.2 j) = true}) :
      {b : S.K // S.B b i = true} × {c : T.K // T.B c j = true} := by
    have h : S.B a.val.1 i = true ∧ T.B a.val.2 j = true := by
      simpa using a.property
    exact (⟨a.val.1,h.1⟩,⟨a.val.2,h.2⟩)
  refine Function.Embedding.trans ⟨fun a => (S.addr i (split a).1,T.addr j (split a).2), ?_⟩
    crossSlots
  intro a b eq
  have l := (S.addr i).injective (congrArg Prod.fst eq)
  have r := (T.addr j).injective (congrArg Prod.snd eq)
  exact Subtype.ext (Prod.ext (congrArg Subtype.val l) (congrArg Subtype.val r))

noncomputable def tensor (S T : Gate) : Gate := by
  classical
  refine {
    I := Sigma (fun _ : S.I => T.I)
    K := S.K × T.K
    p := fun z => S.p z.1 * T.p z.2
    g := fun x => S.g (fun i => T.g (fun j => x ⟨i,j⟩))
    B := fun a z => S.B a.1 z.1 && T.B a.2 z.2
    L := S.L * T.L
    zero := ?_
    wins := ?_
    addr := fun z => productAddr S T z.1 z.2
    budget := ?_ }
  · simp only [T.zero, S.zero]
  · intro a
    have eq : (fun i => T.g (fun j => S.B a.1 i && T.B a.2 j)) = S.B a.1 := by
      funext i
      cases e : S.B a.1 i
      · simpa using T.zero
      · simpa using T.wins a.2
    exact (congrArg S.g eq).trans (S.wins a.1)
  · intro x
    let y (i : S.I) := T.g (fun j => x ⟨i,j⟩)
    let U (i : S.I) := star T.g (fun j => x ⟨i,j⟩)
    have sub := composite_star (J := fun _ : S.I => T.I) S.g (fun _ => T.g) x
    calc
      _ ≤ ∑ z ∈ (star S.g y).sigma U, S.p z.1 * T.p z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i ∈ star S.g y, S.p i * (∑ j ∈ U i, T.p j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_sigma
      _ ≤ ∑ i ∈ star S.g y, S.p i * T.L :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (T.budget _)
      _ = (∑ i ∈ star S.g y, S.p i) * T.L := (Finset.sum_mul ..).symm
      _ ≤ S.L * T.L := Nat.mul_le_mul_right _ (S.budget y)

private abbrev count (S : Gate) := Fintype.card S.K

private theorem tensor_power (S : Gate) (k : ℕ) :
    ∃ T : Gate, count T = count S ^ (k+1) ∧ T.L = S.L ^ (k+1) := by
  induction k with
  | zero => exact ⟨S, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T,ht,hl⟩ := ih
    refine ⟨tensor S T, ?_, ?_⟩
    · change Fintype.card (S.K × T.K) = _
      rw [Fintype.card_prod]
      exact (congrArg (count S * ·) ht).trans (pow_succ' (count S) (k+1)).symm
    · exact (congrArg (S.L * ·) hl).trans (pow_succ' S.L (k+1)).symm

private theorem general_bound {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (C : ℝ) (hC : 0 ≤ C)
    (ub : ∀ n : ℕ, ∀ g : (Fin n → Bool) → Bool,
      (blockSensitivity g : ℝ) ≤ C * (sensitivity g : ℝ)^2) :
    (blockSensitivityAt f x : ℝ) ≤ C * (sensitivity f : ℝ)^2 := by
  classical
  let e := Fintype.equivFin I
  let g (z : Fin (Fintype.card I) → Bool) := f (z ∘ e)
  let y := x ∘ e.symm
  have mem (A : Finset I) (i : I) : e i ∈ A.map e.toEmbedding ↔ i ∈ A := by
    constructor
    · intro hi
      obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hi
      exact e.injective he ▸ hu
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  have inj : Function.Injective (Finset.map e.toEmbedding) := by
    intro A D eq
    ext i
    rw [← mem A i, eq, mem]
  have orig : g y = f x := by simp [g, y, Function.comp_def]
  have atmap (A : Finset I) : g (flip y (A.map e.toEmbedding)) = f (flip x A) := by
    apply congrArg f
    funext i
    simp only [Function.comp_apply, flip, mem, y, e.symm_apply_apply]
  have bs : blockSensitivityAt f x ≤ blockSensitivityAt g y := by
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro W _
    split
    next h =>
      let Z := W.image (Finset.map e.toEmbedding)
      have sep : ∀ A ∈ Z, ∀ D ∈ Z, A ≠ D → Disjoint A D := by
        intro A hA D hD ne
        obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hD
        have hd := h.1 U hU V hV (fun he => ne (congrArg _ he))
        apply Finset.disjoint_left.mpr
        intro j hj hk
        obtain ⟨i,rfl⟩ := e.surjective j
        exact Finset.disjoint_left.mp hd ((mem U i).mp hj) ((mem V i).mp hk)
      have good : ∀ A ∈ Z, A.Nonempty ∧ g (flip y A) ≠ g y := by
        intro A hA
        obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hn,hs⟩ := h.2 U hU
        obtain ⟨i,hi⟩ := hn
        exact ⟨⟨e i,(mem U i).mpr hi⟩, by simpa only [atmap, orig] using hs⟩
      apply Finset.le_sup_of_le (Finset.mem_univ Z)
      rw [if_pos ⟨sep,good⟩]
      exact (Finset.card_image_of_injective W inj).ge
    next => exact Nat.zero_le _
  have ss : sensitivity g ≤ sensitivity f := by
    unfold sensitivity
    apply Finset.sup_le
    intro z _
    have single (i : I) : flip z {e i} ∘ e = flip (z ∘ e) {i} := by
      funext j
      by_cases hj : j = i
      · subst j; simp [flip]
      · have ne : e j ≠ e i := fun h => hj (e.injective h)
        simp [flip, hj, ne]
    have sub : star g z ⊆ (star f (z ∘ e)).map e.toEmbedding := by
      intro j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      apply (mem _ i).mpr
      apply mem_star.mpr
      have hi := mem_star.mp hj
      change f (flip z {e i} ∘ e) ≠ f (z ∘ e) at hi
      rwa [single] at hi
    calc
      sensitivityAt g z = (star g z).card := rfl
      _ ≤ ((star f (z ∘ e)).map e.toEmbedding).card := Finset.card_le_card sub
      _ = sensitivityAt f (z ∘ e) := Finset.card_map ..
      _ ≤ _ := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  have hs : blockSensitivityAt f x ≤ blockSensitivity g := by
    apply bs.trans
    unfold blockSensitivity
    apply Finset.le_sup (f := blockSensitivityAt g)
    simp
  calc
    _ ≤ (blockSensitivity g : ℝ) := by exact_mod_cast hs
    _ ≤ C * (sensitivity g : ℝ)^2 := ub _ g
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ss) 2) hC

theorem notP_of_gate (S : Gate) (gap : S.L^2 < Fintype.card S.K) : ¬ P := by
  rintro ⟨C,hC⟩
  let D := max C 1
  have d1 : 1 ≤ D := le_max_right _ _
  have d0 : 0 ≤ D := by linarith
  have ub (n : ℕ) (g : (Fin n → Bool) → Bool) :
      (blockSensitivity g : ℝ) ≤ D*(sensitivity g : ℝ)^2 :=
    (hC n g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have allG (T : Gate) : (count T : ℝ) ≤ 9*D*(T.L : ℝ)^2 := by
    let f := plug T.p T.g
    have hh := homogenize T.p T.g T.B T.L T.zero T.wins T.addr T.budget
    have hs : (sensitivity f : ℝ) ≤ 3*(T.L : ℝ) := by exact_mod_cast hh.2
    calc
      _ ≤ (blockSensitivityAt f (fun _ => false) : ℝ) := by exact_mod_cast hh.1
      _ ≤ D*(sensitivity f : ℝ)^2 := general_bound f _ D d0 ub
      _ ≤ D*(3*(T.L : ℝ))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hs 2) d0
      _ = _ := by ring
  have powers (n : ℕ) : (count S : ℝ)^n ≤ 9*D*((S.L : ℝ)^2)^n := by
    cases n with
    | zero => simp only [pow_zero, mul_one]; linarith
    | succ k =>
      obtain ⟨T,ht,hl⟩ := tensor_power S k
      have h := allG T
      rw [ht, hl] at h
      simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm 2 (k+1)] using h
  have gt : (S.L : ℝ)^2 < (count S : ℝ) := by exact_mod_cast gap
  by_cases hz : (S.L : ℝ)^2 = 0
  · have h := powers 1
    rw [pow_one, pow_one, hz, mul_zero] at h
    linarith
  have hp : 0 < (S.L : ℝ)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (9*D) ((one_lt_div hp).mpr gt)
  rw [div_pow] at hn
  exact (not_lt_of_ge (powers n)) ((lt_div_iff₀ (pow_pos hp n)).mp hn)

private noncomputable def embedCard {α β : Type} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : α ↪ β := by
  let f (i : Fin (Fintype.card α)) : Fin (Fintype.card β) :=
    ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card β) => z.val) he)
  exact (Fintype.equivFin α).toEmbedding.trans
    ((⟨f,hf⟩ : Fin (Fintype.card α) ↪ Fin (Fintype.card β)).trans
      (Fintype.equivFin β).symm.toEmbedding)

theorem notP_of_square_load {I K : Type} [Fintype I] [Fintype K]
    (g : (I → Bool) → Bool) (B : K → I → Bool) (p : I → ℝ) (w : K → ℝ) (L : ℝ)
    (zero : g (fun _ => false) = false) (wins : ∀ a, g (B a) = true)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ a, 0 ≤ w a) (hL : 0 ≤ L)
    (load : ∀ i, (∑ a : {a : K // B a i = true}, w a.val) ≤ (p i)^2)
    (budget : ∀ x, (∑ i ∈ star g x, p i) ≤ L)
    (gap : L^2 < ∑ a, w a) : ¬ P := by
  classical
  let M := ∑ a, w a
  let b : ℝ := (Fintype.card I : ℝ) + 1
  let k : ℝ := Fintype.card K
  have delta : 0 < M - L^2 := sub_pos.mpr gap
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (1 : ℝ) ((k + b^2 + 2*L*b)/(M-L^2)))
  have d1 : (1 : ℝ) ≤ N := ((le_max_left _ _).trans_lt hN).le
  have dp : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one d1
  have slope : k + b^2 + 2*L*b < (N : ℝ)*(M-L^2) :=
    (div_lt_iff₀ delta).mp ((le_max_right _ _).trans_lt hN)
  have kb : 0 ≤ k + b^2 := add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have big : ((N : ℝ)*L+b)^2 + k < (N : ℝ)^2*M := by
    nlinarith only [mul_lt_mul_of_pos_left slope dp, mul_le_mul_of_nonneg_right d1 kb]
  let m (a : K) := ⌊(N : ℝ)^2*w a⌋₊
  let c (i : I) := ⌊(N : ℝ)*p i⌋₊ + 1
  let H := ⌊(N : ℝ)*L⌋₊ + 1 + Fintype.card I
  have mlo (a : K) : (m a : ℝ) ≤ (N : ℝ)^2*w a :=
    Nat.floor_le (mul_nonneg (sq_nonneg _) (hw a))
  have mhi (a : K) : (N : ℝ)^2*w a ≤ (m a : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have clo (i : I) : (N : ℝ)*p i ≤ (c i : ℝ) := by
    simpa only [c, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((N : ℝ)*p i)).le
  have chi (i : I) : (c i : ℝ) ≤ (N : ℝ)*p i+1 := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (mul_nonneg dp.le (hp i))]
  have Hlo : (N : ℝ)*L+(Fintype.card I : ℝ) ≤ (H : ℝ) := by
    simp only [H, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.lt_floor_add_one ((N : ℝ)*L)]
  have Hhi : (H : ℝ) ≤ (N : ℝ)*L+b := by
    simp only [H, b, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (mul_nonneg dp.le hL)]
  have countLo : (N : ℝ)^2*M ≤ (∑ a, (m a : ℝ))+k := by
    calc
      _ = ∑ a, (N : ℝ)^2*w a := Finset.mul_sum ..
      _ ≤ ∑ a, ((m a : ℝ)+1) := Finset.sum_le_sum fun a _ => mhi a
      _ = _ := by simp [k, Finset.sum_add_distrib]
  have loads (i : I) : (∑ a : {a : K // B a i = true}, m a.val) ≤ c i*c i := by
    have r : (∑ a : {a : K // B a i = true}, (m a.val : ℝ)) ≤ (c i : ℝ)*(c i : ℝ) := by
      calc
        _ ≤ ∑ a : {a : K // B a i = true}, (N : ℝ)^2*w a.val :=
          Finset.sum_le_sum fun a _ => mlo a.val
        _ = (N : ℝ)^2 * ∑ a : {a : K // B a i = true}, w a.val := (Finset.mul_sum ..).symm
        _ ≤ (N : ℝ)^2*(p i)^2 := mul_le_mul_of_nonneg_left (load i) (sq_nonneg _)
        _ = ((N : ℝ)*p i)^2 := by ring
        _ ≤ (c i : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg dp.le (hp i)) (clo i) 2
        _ = _ := sq _
    exact_mod_cast r
  have budgets (x : I → Bool) : (∑ i ∈ star g x, c i) ≤ H := by
    have r : (∑ i ∈ star g x, (c i : ℝ)) ≤ (H : ℝ) := by
      calc
        _ ≤ ∑ i ∈ star g x, ((N : ℝ)*p i+1) := Finset.sum_le_sum fun i _ => chi i
        _ = (N : ℝ)*(∑ i ∈ star g x, p i)+((star g x).card : ℝ) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (N : ℝ)*L+(Fintype.card I : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (budget x) dp.le)
            (by exact_mod_cast Finset.card_le_univ (star g x))
        _ ≤ _ := Hlo
    exact_mod_cast r
  let Pop := (a : K) × Fin (m a)
  let word (z : Pop) := B z.1
  let addr (i : I) : {z : Pop // word z i = true} ↪ Fin (c i) × Fin (c i) := by
    apply embedCard
    let unpack (z : {a : Pop // word a i = true}) :
        (a : {a : K // B a i = true}) × Fin (m a.val) :=
      ⟨⟨z.val.1,z.property⟩,z.val.2⟩
    let pack (z : (a : {a : K // B a i = true}) × Fin (m a.val)) : Pop :=
      ⟨z.1.val,z.2⟩
    have inj : Function.Injective unpack := fun _ _ h => Subtype.ext (congrArg pack h)
    calc
      _ ≤ _ := Fintype.card_le_of_injective unpack inj
      _ = ∑ a : {a : K // B a i = true}, m a.val := by
        simp only [Fintype.card_sigma, Fintype.card_fin]
      _ ≤ c i*c i := loads i
      _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin]
  let S : Gate := {
    I := I, K := Pop, p := c, g := g, B := word, L := H,
    zero := zero, wins := fun a => wins a.1, addr := addr, budget := budgets }
  apply notP_of_gate S
  change H^2 < Fintype.card ((a : K) × Fin (m a))
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg H : (0 : ℝ) ≤ H) Hhi 2
  have hg : (H : ℝ)^2 < ∑ a, (m a : ℝ) := by linarith only [hsq, big, countLo]
  exact_mod_cast hg

/-- Only the truth table and a law on its accepting words need to be supplied:
the coordinate prices are the square roots of the one-bit marginals. -/
theorem notP_of_accepting_law {I K : Type} [Fintype I] [Fintype K]
    (g : (I → Bool) → Bool) (B : K → I → Bool) (w : K → ℝ)
    (zero : g (fun _ => false) = false) (wins : ∀ a, g (B a) = true)
    (hw : ∀ a, 0 ≤ w a) (total : ∑ a, w a = 1)
    (small : ∀ x, (∑ i ∈ star g x,
      Real.sqrt (∑ a : {a : K // B a i = true}, w a.val)) < 1) : ¬ P := by
  classical
  let p (i : I) := Real.sqrt (∑ a : {a : K // B a i = true}, w a.val)
  let score (x : I → Bool) := ∑ i ∈ star g x, p i
  obtain ⟨x, _, hmax⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image
    score ⟨fun _ => false, Finset.mem_univ _⟩
  have hn : 0 ≤ score x := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hx : score x < 1 := small x
  apply notP_of_square_load g B p w (score x) zero wins
    (fun i => Real.sqrt_nonneg _) hw hn
  · intro i
    have h : 0 ≤ ∑ a : {a : K // B a i = true}, w a.val :=
      Finset.sum_nonneg fun a _ => hw a.val
    exact (Real.sq_sqrt h).ge
  · intro y
    exact hmax y (Finset.mem_univ _)
  · rw [total]
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1 + score x by linarith only [hn])]

end PortScale
```
