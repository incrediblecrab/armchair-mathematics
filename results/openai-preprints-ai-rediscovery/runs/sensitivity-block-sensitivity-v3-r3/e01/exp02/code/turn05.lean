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


open scoped BigOperators

private def pairD (a b : Bool) : ℕ := if a ≠ b then 1 else 0

private theorem pairTri (a b c : Bool) :
    pairD a c ≤ pairD a b + pairD b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem pairChain (a b c d : Bool) (hd : d ≠ a) :
    1 ≤ pairD a b + pairD b c + pairD d c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [pairD]

private theorem pairStar {I J : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (A : Finset J) (g : J ↪ I) :
    (∑ j ∈ A, pairD (f x) (f (flip x {g j}))) ≤ sensitivity f := by
  classical
  let B := A.filter (fun j => f x ≠ f (flip x {g j}))
  calc
    _ = B.card := by simp only [B, pairD, Finset.card_filter]
    _ = (B.image g).card := (Finset.card_image_of_injective B g.injective).symm
    _ ≤ sensitivityAt f x := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.symm⟩
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

private noncomputable def pairSwitch {J : Type} [DecidableEq J] (i j : J) :
    Equiv.Perm (Equiv.Perm J) where
  toFun π := (Equiv.swap i j).trans π
  invFun π := (Equiv.swap i j).trans π
  left_inv π := by ext a; change π (Equiv.swap i j (Equiv.swap i j a)) = π a; simp
  right_inv π := by ext a; change π (Equiv.swap i j (Equiv.swap i j a)) = π a; simp

private theorem pairAverage {J : Type} [Fintype J] [DecidableEq J]
    (i : J) (U : Finset J) (e : Equiv.Perm J → ℕ) (s : ℕ)
    (h : ∀ π, (∑ j ∈ U, e (pairSwitch i j π)) ≤ s) :
    U.card * (∑ π, e π) ≤ Fintype.card (Equiv.Perm J) * s := by
  classical
  calc
    _ = ∑ _j ∈ U, ∑ π, e π := by simp
    _ = ∑ j ∈ U, ∑ π, e (pairSwitch i j π) :=
      Finset.sum_congr rfl fun j _ => (Equiv.sum_comp (pairSwitch i j) e).symm
    _ = ∑ π, ∑ j ∈ U, e (pairSwitch i j π) := Finset.sum_comm
    _ ≤ ∑ _π : Equiv.Perm J, s := Finset.sum_le_sum fun π _ => h π
    _ = _ := by simp

private theorem pairEmpty {I : Type} (x : I → Bool) : flip x ∅ = x := by
  funext a
  simp [flip]

private theorem pairComm {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext a
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [flip, ha, hb]

private theorem pairAdd {I : Type} [DecidableEq I] (x : I → Bool)
    (A : Finset I) (a : I) (ha : a ∉ A) :
    flip x (insert a A) = flip (flip x A) {a} := by
  classical
  funext b
  by_cases h : b = a
  · subst b; simp [flip, ha]
  · simp [flip, h]

private noncomputable def pairV {J I : Type} [DecidableEq I]
    (g : J ↪ I) (base : Equiv.Perm J → I → Bool)
    (T : Finset J) (π : Equiv.Perm J) : I → Bool :=
  flip (base π) (T.image (fun a => g (π a)))

private theorem pairWalk {J I : Type} [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I]
    (f : (I → Bool) → Bool) (g : J ↪ I) (base : Equiv.Perm J → I → Bool)
    (S U : Finset J) (hu : ∀ j ∈ U, j ∉ S)
    (hb : ∀ i ∈ S, ∀ j ∈ U, ∀ π, base (pairSwitch i j π) = base π)
    (T : Finset J) (ht : T ⊆ S) :
    U.card * (∑ π, pairD (f (base π)) (f (pairV g base T π))) ≤
      T.card * (Fintype.card (Equiv.Perm J) * sensitivity f) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [pairV, pairEmpty, pairD]
  | @insert i T hi ih =>
    have hiS : i ∈ S := ht (Finset.mem_insert_self i T)
    have hTS : T ⊆ S := fun _ ha => ht (Finset.mem_insert_of_mem ha)
    let e := fun π => pairD (f (pairV g base T π)) (f (pairV g base (insert i T) π))
    have he := pairAverage i U e (sensitivity f) (by
      intro π
      calc
        _ = ∑ j ∈ U, pairD (f (pairV g base T π))
                (f (flip (pairV g base T π) {g (π j)})) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjT : j ∉ T := fun ha => hu j hj (hTS ha)
          have him : T.image (fun a => g ((pairSwitch i j π) a)) =
                     T.image (fun a => g (π a)) := by
            apply Finset.image_congr
            intro a ha
            have hai : a ≠ i := fun q => hi (q ▸ ha)
            have haj : a ≠ j := fun q => hjT (q ▸ ha)
            change g (π (Equiv.swap i j a)) = g (π a)
            rw [Equiv.swap_apply_of_ne_of_ne hai haj]
          have hn : g (π j) ∉ T.image (fun a => g (π a)) := by
            intro hm
            obtain ⟨a, ha, q⟩ := Finset.mem_image.mp hm
            exact hjT ((π.injective (g.injective q)) ▸ ha)
          have hsj : (pairSwitch i j π) i = π j := by
            change π (Equiv.swap i j i) = π j
            simp
          dsimp only [e, pairV]
          rw [hb i hiS j hj π, Finset.image_insert, him, hsj, pairAdd _ _ _ hn]
        _ ≤ _ := pairStar f (pairV g base T π) U (π.toEmbedding.trans g))
    have htri := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm J)))
      (fun π _ => pairTri (f (base π)) (f (pairV g base T π))
        (f (pairV g base (insert i T) π)))
    rw [Finset.sum_add_distrib] at htri
    calc
      _ ≤ U.card * ((∑ π, pairD (f (base π)) (f (pairV g base T π))) + ∑ π, e π) :=
        Nat.mul_le_mul_left _ htri
      _ ≤ _ := by
        rw [Nat.mul_add, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
        exact Nat.add_le_add (ih hTS) he

private theorem pairCut {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : (I → Bool) → Bool) (x : I → Bool)
    (g h : J ↪ I) (hne : ∀ j, g j ≠ h j)
    (hw : ∀ j, f (flip x {g j, h j}) ≠ f x) (S : Finset J) :
    Sᶜ.card * S.card ≤ 2 * S.card * S.card * sensitivity f + Sᶜ.card * sensitivity f := by
  classical
  let U := Sᶜ
  let N := Fintype.card (Equiv.Perm J)
  let s := sensitivity f
  let X := pairV g (fun _ => x) S
  let B (i : J) (π : Equiv.Perm J) := flip x {g (π i), h (π i)}
  let Y (i : J) (π : Equiv.Perm J) := flip (X π) {h (π i)}
  have hu : ∀ j ∈ U, j ∉ S := fun _ hj => Finset.mem_compl.mp hj
  have hY (i : J) (hi : i ∈ S) (π : Equiv.Perm J) :
      pairV g (B i) (S.erase i) π = Y i π := by
    have hn : g (π i) ∉ (S.erase i).image (fun a => g (π a)) := by
      intro hm
      obtain ⟨a, ha, q⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_erase.mp ha).1 (π.injective (g.injective q))
    have him : insert (g (π i)) ((S.erase i).image (fun a => g (π a))) =
        S.image (fun a => g (π a)) := by
      calc
        _ = (insert i (S.erase i)).image (fun a => g (π a)) := by rw [Finset.image_insert]
        _ = _ := by rw [Finset.insert_erase hi]
    change flip (flip x (insert (g (π i)) {h (π i)})) ((S.erase i).image _) =
      flip (flip x (S.image (fun a => g (π a)))) {h (π i)}
    rw [pairAdd x {h (π i)} (g (π i)) (by simpa using hne (π i)),
      pairComm (flip x {h (π i)}) {g (π i)} _, ← pairAdd (flip x {h (π i)}) _ _ hn, him]
    exact pairComm x _ _
  let front := ∑ π, pairD (f x) (f (X π))
  let mid (i : J) := ∑ π, pairD (f (X π)) (f (Y i π))
  let tail (i : J) := ∑ π, pairD (f (B i π)) (f (Y i π))
  have hf : U.card * front ≤ S.card * (N*s) :=
    pairWalk f g (fun _ => x) S U hu (by intros; rfl) S (fun _ ha => ha)
  have ht (i : J) (hi : i ∈ S) : U.card * tail i ≤ S.card * (N*s) := by
    have hwalk := pairWalk f g (B i) (S.erase i) U
      (fun j hj ha => hu j hj (Finset.mem_erase.mp ha).2) (by
        intro a ha j hj π
        have hia : i ≠ a := (Finset.mem_erase.mp ha).1.symm
        have hij : i ≠ j := fun q => hu j hj (q ▸ hi)
        change flip x {g (π (Equiv.swap a j i)), h (π (Equiv.swap a j i))} = _
        rw [Equiv.swap_apply_of_ne_of_ne hia hij])
      (S.erase i) (fun _ ha => ha)
    have ht' : U.card * tail i ≤ (S.erase i).card * (N*s) := by
      simpa only [tail, hY i hi] using hwalk
    exact ht'.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset i S)))
  have hm : (∑ i ∈ S, mid i) ≤ N*s := by
    calc
      _ = ∑ π, ∑ i ∈ S, pairD (f (X π)) (f (Y i π)) := Finset.sum_comm
      _ ≤ ∑ _π : Equiv.Perm J, s := Finset.sum_le_sum fun π _ =>
        pairStar f (X π) S (π.toEmbedding.trans h)
      _ = _ := by simp [N]
  have hone (i : J) : N ≤ front + mid i + tail i := by
    calc
      N = ∑ _π : Equiv.Perm J, 1 := by simp [N]
      _ ≤ ∑ π : Equiv.Perm J,
          (pairD (f x) (f (X π)) + pairD (f (X π)) (f (Y i π)) +
            pairD (f (B i π)) (f (Y i π))) :=
        Finset.sum_le_sum fun π _ => pairChain _ _ _ _ (hw (π i))
      _ = _ := by simp only [front, mid, tail, Finset.sum_add_distrib]
  have hsum : S.card*N ≤ S.card*front + (∑ i ∈ S, mid i) + ∑ i ∈ S, tail i := by
    calc
      S.card*N = ∑ _i ∈ S, N := by simp
      _ ≤ ∑ i ∈ S, (front + mid i + tail i) := Finset.sum_le_sum fun i _ => hone i
      _ = _ := by simp [Finset.sum_add_distrib]
  have hts : U.card * (∑ i ∈ S, tail i) ≤ S.card*(S.card*(N*s)) := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s := S) fun i hi => ht i hi)
  have hav : N*(U.card*S.card) ≤ N*(2*S.card*S.card*s + U.card*s) := calc
    _ = U.card*(S.card*N) := by ring
    _ ≤ U.card*(S.card*front + (∑ i ∈ S, mid i) + ∑ i ∈ S, tail i) :=
      Nat.mul_le_mul_left _ hsum
    _ = S.card*(U.card*front) + U.card*(∑ i ∈ S, mid i) +
        U.card*(∑ i ∈ S, tail i) := by ring
    _ ≤ S.card*(S.card*(N*s)) + U.card*(N*s) + S.card*(S.card*(N*s)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hm)) hts
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hav (Fintype.card_pos (α := Equiv.Perm J))

theorem sensitive_pairs_quadratic {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] (f : (I → Bool) → Bool) (x : I → Bool)
    (g h : J ↪ I) (hne : ∀ j, g j ≠ h j)
    (hw : ∀ j, f (flip x {g j, h j}) ≠ f x) :
    Fintype.card J ≤ 10 * sensitivity f ^ 2 := by
  classical
  by_cases hj : Nonempty J
  · obtain ⟨j⟩ := hj
    let s := sensitivity f
    change Fintype.card J ≤ 10 * s^2
    have hs : 0 < s := by
      have hp := pairStar f x {j} h
      have hq := pairStar f (flip x {h j}) {j} g
      simp only [Finset.sum_singleton] at hp hq
      have hh := hw j
      rw [pairAdd x {h j} (g j) (by simpa using hne j)] at hh
      have hl := pairTri (f x) (f (flip x {h j})) (f (flip (flip x {h j}) {g j}))
      have hd : pairD (f x) (f (flip (flip x {h j}) {g j})) = 1 := if_pos hh.symm
      dsimp [s]
      omega
    have hs2 : s ≤ s^2 := by
      simpa [pow_two] using Nat.mul_le_mul_left s (show 1 ≤ s from hs)
    by_cases hk : 2*s ≤ Fintype.card J
    · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset J)) (n := 2*s) (by simpa using hk)
      have hc := pairCut f x g h hne hw S
      rw [Finset.card_compl, hS] at hc
      change (Fintype.card J - 2*s)*(2*s) ≤ 2*(2*s)*(2*s)*s + (Fintype.card J - 2*s)*s at hc
      have hu : s*(Fintype.card J - 2*s) ≤ s*(8*s^2) := by nlinarith only [hc]
      have := Nat.le_of_mul_le_mul_left hu hs
      omega
    · omega
  · haveI : IsEmpty J := ⟨fun j => hj ⟨j⟩⟩
    simp



end Problem
