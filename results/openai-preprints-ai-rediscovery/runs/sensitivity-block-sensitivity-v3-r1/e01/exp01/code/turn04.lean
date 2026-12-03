import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


namespace Amp

def Good {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset (Finset I)) : Prop :=
  (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
  (∀ B ∈ S, B.Nonempty ∧ f (flip x B) ≠ f x)

theorem good_le {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {x : I → Bool} {S : Finset (Finset I)} (h : Good f x S) :
    S.card ≤ blockSensitivity f := by
  classical
  have ha : S.card ≤ blockSensitivityAt f x := by
    unfold blockSensitivityAt
    apply Finset.le_sup_of_le (Finset.mem_univ S)
    unfold Good at h
    rw [if_pos h]
  exact ha.trans (Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x))

variable {I J K : Type}

noncomputable def rect (e : I × J ≃ K) (A : Finset I) (B : Finset J) : Finset K :=
  (A ×ˢ B).map e.toEmbedding

theorem mem_rect (e : I × J ≃ K) {A : Finset I} {B : Finset J} {i : I} {j : J} :
    e (i,j) ∈ rect e A B ↔ i ∈ A ∧ j ∈ B := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_map.mp h
    have he' : p = (i,j) := e.injective he
    exact Finset.mem_product.mp (he' ▸ hp)
  · intro h
    exact Finset.mem_map.mpr ⟨(i,j), Finset.mem_product.mpr h, rfl⟩

theorem rect_single (e : I × J ≃ K) (i : I) (j : J) :
    rect e {i} {j} = {e (i,j)} := by
  classical
  ext k
  obtain ⟨⟨a,b⟩, rfl⟩ := e.surjective k
  simp [mem_rect]

def row (e : I × J ≃ K) (z : K → Bool) (i : I) : J → Bool :=
  fun j => z (e (i,j))

def tune (a b c : Bool) := if c = b then a else !a

theorem tune_neg (a b c : Bool) : tune a b (!c) = !(tune a b c) := by
  cases b <;> cases c <;> simp [tune]

theorem neg_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

def vec (e : I × J ≃ K) (g : (J → Bool) → Bool) (x : I → Bool)
    (b : Bool) (z : K → Bool) : I → Bool :=
  fun i => tune (x i) b (g (row e z i))

def comp (e : I × J ≃ K) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I → Bool) (b : Bool) : (K → Bool) → Bool :=
  fun z => f (vec e g x b z)

def base (e : I × J ≃ K) (v : J → Bool) : K → Bool :=
  fun k => v (e.symm k).2

@[simp] theorem row_base (e : I × J ≃ K) (v : J → Bool) (i : I) :
    row e (base e v) i = v := by
  funext j
  simp [row, base]

@[simp] theorem vec_base (e : I × J ≃ K) (g : (J → Bool) → Bool) (x : I → Bool)
    (v : J → Bool) : vec e g x (g v) (base e v) = x := by
  funext i
  simp [vec, tune]

theorem row_rect (e : I × J ≃ K) (z : K → Bool) (A : Finset I) (B : Finset J) (i : I) :
    row e (flip z (rect e A B)) i =
      if i ∈ A then flip (row e z i) B else row e z i := by
  classical
  funext j
  by_cases hi : i ∈ A <;> simp [row, flip, mem_rect, hi]

theorem vec_change (e : I × J ≃ K) (g : (J → Bool) → Bool) (x : I → Bool) (b : Bool)
    (z : K → Bool) (A : Finset I) (B : Finset J)
    (h : ∀ i ∈ A, g (flip (row e z i) B) ≠ g (row e z i)) :
    vec e g x b (flip z (rect e A B)) = flip (vec e g x b z) A := by
  classical
  funext i
  change tune (x i) b (g (row e (flip z (rect e A B)) i)) =
    (if i ∈ A then !(tune (x i) b (g (row e z i))) else tune (x i) b (g (row e z i)))
  rw [row_rect]
  by_cases hi : i ∈ A
  · simp only [if_pos hi, neg_of_ne (h i hi), tune_neg]
  · simp only [if_neg hi]

theorem vec_same (e : I × J ≃ K) (g : (J → Bool) → Bool) (x : I → Bool) (b : Bool)
    (z : K → Bool) (A : Finset I) (B : Finset J)
    (h : ∀ i ∈ A, g (flip (row e z i) B) = g (row e z i)) :
    vec e g x b (flip z (rect e A B)) = vec e g x b z := by
  classical
  funext i
  unfold vec
  rw [row_rect]
  by_cases hi : i ∈ A
  · simp only [if_pos hi, h i hi]
  · simp only [if_neg hi]

noncomputable def ss {D : Type} [Fintype D] (f : (D → Bool) → Bool) (z : D → Bool) :
    Finset D := Finset.univ.filter fun i => f (flip z {i}) ≠ f z

theorem mem_ss {D : Type} [Fintype D] {f : (D → Bool) → Bool} {z : D → Bool} {i : D} :
    i ∈ ss f z ↔ f (flip z {i}) ≠ f z := by classical simp [ss]

theorem ss_le {D : Type} [Fintype D] (f : (D → Bool) → Bool) (z : D → Bool) :
    (ss f z).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ z)

theorem sensitivity_comp [Fintype I] [Fintype J] [Fintype K] (e : I × J ≃ K)
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (x : I → Bool) (b : Bool) :
    sensitivity (comp e f g x b) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let T := ss f (vec e g x b z)
  let U (i : I) := (ss g (row e z i)).image (fun j => e (i,j))
  have hs : ss (comp e f g x b) z ⊆ T.biUnion U := by
    intro k hk
    obtain ⟨⟨i,j⟩, rfl⟩ := e.surjective k
    have hn := mem_ss.mp hk
    change f (vec e g x b (flip z {e (i,j)})) ≠ f (vec e g x b z) at hn
    rw [← rect_single] at hn
    by_cases hj : g (flip (row e z i) {j}) = g (row e z i)
    · rw [vec_same e g x b z {i} {j} (by simpa using hj)] at hn
      exact False.elim (hn rfl)
    · rw [vec_change e g x b z {i} {j} (by simpa using hj)] at hn
      exact Finset.mem_biUnion.mpr ⟨i, mem_ss.mpr hn,
        Finset.mem_image.mpr ⟨j, mem_ss.mpr hj, rfl⟩⟩
  calc
    (ss (comp e f g x b) z).card ≤ _ := Finset.card_le_card hs
    _ ≤ ∑ i ∈ T, (U i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, sensitivity g :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (ss_le g (row e z i))
    _ = T.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (ss_le f _)

theorem rect_disj (e : I × J ≃ K) {A A' : Finset I} {B B' : Finset J}
    (h : Disjoint A A' ∨ Disjoint B B') : Disjoint (rect e A B) (rect e A' B') := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨⟨i,j⟩, rfl⟩ := e.surjective k
  obtain ⟨hi,hj⟩ := (mem_rect e).mp hk
  obtain ⟨hi',hj'⟩ := (mem_rect e).mp hk'
  rcases h with ha | hb
  · exact Finset.disjoint_left.mp ha hi hi'
  · exact Finset.disjoint_left.mp hb hj hj'

theorem rect_pack (e : I × J ≃ K) {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {x : I → Bool} {v : J → Bool} {S : Finset (Finset I)} {T : Finset (Finset J)}
    (hs : Good f x S) (ht : Good g v T) :
    ∃ U, Good (comp e f g x (g v)) (base e v) U ∧ U.card = S.card * T.card := by
  classical
  let R (p : Finset I × Finset J) := rect e p.1 p.2
  have ne (p) (hp : p ∈ S ×ˢ T) : (R p).Nonempty := by
    obtain ⟨i,hi⟩ := (hs.2 _ (Finset.mem_product.mp hp).1).1
    obtain ⟨j,hj⟩ := (ht.2 _ (Finset.mem_product.mp hp).2).1
    exact ⟨e (i,j), (mem_rect e).mpr ⟨hi,hj⟩⟩
  have sep (p) (hp : p ∈ S ×ˢ T) (q) (hq : q ∈ S ×ˢ T) (hn : p ≠ q) :
      Disjoint (R p) (R q) := by
    apply rect_disj
    by_cases h : p.1 = q.1
    · exact Or.inr (ht.1 _ (Finset.mem_product.mp hp).2 _ (Finset.mem_product.mp hq).2
        (fun h' => hn (Prod.ext h h')))
    · exact Or.inl (hs.1 _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hq).1 h)
  refine ⟨(S ×ˢ T).image R, ⟨?_, ?_⟩, ?_⟩
  · intro A hA B hB hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hB
    exact sep p hp q hq (fun h => hn (congrArg R h))
  · intro B hB
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨ne p hp, ?_⟩
    change f (vec e g x (g v) (flip (base e v) (rect e p.1 p.2))) ≠
      f (vec e g x (g v) (base e v))
    rw [vec_change e g x (g v) (base e v) p.1 p.2 (by
      intro i _
      simpa only [row_base] using (ht.2 _ (Finset.mem_product.mp hp).2).2), vec_base]
    exact (hs.2 _ (Finset.mem_product.mp hp).1).2
  · rw [← Finset.card_product]
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hn
    obtain ⟨k,hk⟩ := ne p hp
    exact Finset.disjoint_left.mp (sep p hp q hq hn) hk (he ▸ hk)

theorem amplify {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (S : Finset (Finset (Fin n))) (hs : Good f x S) (d : ℕ) :
    ∃ (m : ℕ) (g : (Fin m → Bool) → Bool) (v : Fin m → Bool)
      (T : Finset (Finset (Fin m))),
      Good g v T ∧ T.card = S.card ^ (d+1) ∧ sensitivity g ≤ sensitivity f ^ (d+1) := by
  induction d with
  | zero => exact ⟨n, f, x, S, hs, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨m, g, v, T, ht, hT, hg⟩ := ih
    let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
    obtain ⟨U, hu, hU⟩ := rect_pack e hs ht
    refine ⟨n*m, comp e f g x (g v), base e v, U, hu, ?_, ?_⟩
    · calc
        U.card = S.card * S.card ^ (d+1) := by rw [hU, hT]
        _ = _ := (pow_succ' S.card (d+1)).symm
    · calc
        sensitivity _ ≤ sensitivity f * sensitivity g := sensitivity_comp e f g x (g v)
        _ ≤ sensitivity f * sensitivity f ^ (d+1) := Nat.mul_le_mul_left _ hg
        _ = _ := (pow_succ' (sensitivity f) (d+1)).symm

theorem pow_dom {a b C : ℝ} (ha : 0 ≤ a)
    (h : ∀ d : ℕ, b ^ (d+1) ≤ C * a ^ (d+1)) : b ≤ a := by
  by_contra! hba
  by_cases haz : a = 0
  · have h0 := h 0
    simp [haz] at h0
    linarith
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  have hr : 1 < b / a := (one_lt_div ha').2 hba
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt C hr
  have hd' : C < (b/a)^(d+1) :=
    hd.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ d))
  rw [div_pow] at hd'
  exact (not_lt_of_ge (h d)) ((lt_div_iff₀ (pow_pos ha' _)).mp hd')

theorem good_le_sq_of_P {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {S : Finset (Finset (Fin n))} (hp : P) (hs : Good f x S) :
    S.card ≤ sensitivity f ^ 2 := by
  obtain ⟨C,hC⟩ := hp
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have ramp (d : ℕ) :
      (S.card : ℝ)^(d+1) ≤ D * (((sensitivity f : ℝ)^2)^(d+1)) := by
    obtain ⟨m,g,v,T,ht,hT,hg⟩ := amplify f x S hs d
    have hg' : (sensitivity g : ℝ) ≤ (sensitivity f : ℝ)^(d+1) := by exact_mod_cast hg
    calc
      _ = (T.card : ℝ) := by exact_mod_cast hT.symm
      _ ≤ (blockSensitivity g : ℝ) := by exact_mod_cast good_le ht
      _ ≤ C * (sensitivity g : ℝ)^2 := hC m g
      _ ≤ D * (sensitivity g : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ D * (((sensitivity f : ℝ)^(d+1))^2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg' 2) hD
      _ = D * (((sensitivity f : ℝ)^2)^(d+1)) := by
        simp only [← pow_mul, Nat.mul_comm (d+1) 2]
  have hh := pow_dom (sq_nonneg (sensitivity f : ℝ)) ramp
  exact_mod_cast hh

theorem iff_unit : P ↔ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  constructor
  · intro hp n f
    unfold blockSensitivity
    apply Finset.sup_le
    intro x _
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro S _
    split_ifs with hs
    · exact good_le_sq_of_P hp hs
    · exact Nat.zero_le _
  · intro h
    refine ⟨1, fun n f => ?_⟩
    rw [one_mul]
    exact_mod_cast h n f

end Amp



end Problem
