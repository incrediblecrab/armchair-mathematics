```lean
namespace TriplePins

abbrev I := Fin 33
def grp (i : I) := i.val / 3
def mates (i : I) : Finset I := Finset.univ.filter fun j => grp j = grp i ∧ j ≠ i
def outside (i : I) : Finset I := Finset.univ.filter fun j => grp j ≠ grp i
def third (i j : I) : Finset I := Finset.univ.filter fun k => grp k ≠ grp i ∧ grp k ≠ grp j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sizes : (∀ i, (mates i).card = 2 ∧ (outside i).card = 30) ∧
    (∀ i j, grp i ≠ grp j → (third i j).card = 27) := by decide

def tot (F : I → I → I → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ outside i, ∑ k ∈ third i j, F i j k

def wt (F : I → I → I → ℕ) (i j k : I) : ℕ :=
  if grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j then F i j k else 0

theorem tot_full (F : I → I → I → ℕ) :
    tot F = ∑ i, ∑ j, ∑ k, wt F i j k := by
  unfold tot
  apply Finset.sum_congr rfl
  intro i _
  rw [outside, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : grp j = grp i
  · simp [wt, h]
  · have hh : grp j ≠ grp i := h
    rw [if_pos hh, third, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold wt
    by_cases hk : grp k ≠ grp i ∧ grp k ≠ grp j
    · rw [if_pos hk, if_pos (show grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j from ⟨hh,hk⟩)]
    · rw [if_neg hk, if_neg (show ¬(grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j) from
        fun H => hk H.2)]

theorem tot_rot (F : I → I → I → ℕ) :
    tot (fun i j k => F j k i) = tot F := by
  have shift (i j k : I) : wt (fun a b c => F b c a) i j k = wt F j k i := by
    have H : (grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j) ↔
        (grp k ≠ grp j ∧ grp i ≠ grp j ∧ grp i ≠ grp k) := by grind
    simp only [wt, H]
  simp only [tot_full, shift]
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : I, wt F j k i := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem tot_const (a : ℕ) : tot (fun _ _ _ => a) = 26730 * a := by
  unfold tot
  calc
    _ = ∑ i : I, ∑ _j ∈ outside i, 27 * a := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      simp [sizes.2 i j (Ne.symm h)]
    _ = _ := by
      have h30 (i : I) := (sizes.1 i).2
      simp [h30] <;> omega

theorem tot_add (F G : I → I → I → ℕ) :
    tot (fun i j k => F i j k + G i j k) = tot F + tot G := by
  simp [tot, Finset.sum_add_distrib]

theorem tot_scale (a : ℕ) (F : I → I → I → ℕ) :
    tot (fun i j k => a * F i j k) = a * tot F := by
  simp [tot, Finset.mul_sum]

theorem tot_le {F G : I → I → I → ℕ}
    (h : ∀ i j k, grp j ≠ grp i → grp k ≠ grp i → grp k ≠ grp j → F i j k ≤ G i j k) :
    tot F ≤ tot G := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro k hk
  exact h i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.1
    (Finset.mem_filter.mp hk).2.2

def tri (i j k : I) : Finset I := insert k (insert j {i})
def toggle (S : Finset I) (i : I) := if i ∈ S then S.erase i else insert i S
def dirs (i j k : I) := (mates i ∪ mates j) ∪ mates k
def marked (h : Finset I → ℕ) (i j k : I) :=
  ∑ l ∈ mates i, h (insert k (insert j {i,l}))

theorem tri_rot (i j k : I) : tri i j k = tri j k i := by
  ext t
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem dirs_split (h : Finset I → ℕ) (i j k : I)
    (hji : grp j ≠ grp i) (hki : grp k ≠ grp i) (hkj : grp k ≠ grp j) :
    (dirs i j k).card = 6 ∧
    (∑ l ∈ dirs i j k, h (toggle (tri i j k) l)) =
      (marked h i j k + marked h j k i) + marked h k i j := by
  have d {a b : I} (hab : grp b ≠ grp a) : Disjoint (mates a) (mates b) := by
    apply Finset.disjoint_left.mpr
    intro l ha hb
    exact hab ((Finset.mem_filter.mp hb).2.1.symm.trans (Finset.mem_filter.mp ha).2.1)
  have dij := d hji
  have dijk : Disjoint (mates i ∪ mates j) (mates k) := by
    apply Finset.disjoint_left.mpr
    intro l hl hk
    rcases Finset.mem_union.mp hl with hi | hj
    · exact Finset.disjoint_left.mp (d hki) hi hk
    · exact Finset.disjoint_left.mp (d hkj) hj hk
  have one (a b c : I) (hb : grp b ≠ grp a) (hc : grp c ≠ grp a) :
      (∑ l ∈ mates a, h (toggle (tri a b c) l)) = marked h a b c := by
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hga,hla⟩ := (Finset.mem_filter.mp hl).2
    have hlb : l ≠ b := fun e => hb ((congrArg grp e).symm.trans hga)
    have hlc : l ≠ c := fun e => hc ((congrArg grp e).symm.trans hga)
    congr 1
    have hn : l ∉ tri a b c := by simp [tri, hlc, hlb, hla]
    rw [toggle, if_neg hn]
    ext t
    simp only [tri, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have two : (∑ l ∈ mates j, h (toggle (tri i j k) l)) = marked h j k i := by
    rw [tri_rot i j k]
    exact one j k i hkj hji.symm
  have three : (∑ l ∈ mates k, h (toggle (tri i j k) l)) = marked h k i j := by
    rw [tri_rot i j k, tri_rot j k i]
    exact one k i j hki.symm hkj.symm
  constructor
  · rw [dirs, Finset.card_union_of_disjoint dijk, Finset.card_union_of_disjoint dij,
        (sizes.1 i).1, (sizes.1 j).1, (sizes.1 k).1]
  · rw [dirs, Finset.sum_union dijk, Finset.sum_union dij, one i j k hji hki, two, three]

theorem aggregate (g h : Finset I → ℕ)
    (single : ∀ i : I, (∑ j ∈ outside i, ∑ k ∈ third i j, g (tri i j k)) ≤ 174)
    (pair : ∀ i : I, ∀ l ∈ mates i,
      (∑ j ∈ outside i, ∑ k ∈ third i j, h (insert k (insert j {i,l}))) ≤ 174)
    (cut : ∀ i j k : I, (dirs i j k).card = 6 →
      2 ≤ 2 * g (tri i j k) + ∑ l ∈ dirs i j k, h (toggle (tri i j k) l)) :
    False := by
  let G := fun i j k => g (tri i j k)
  let H := marked h
  have sg : tot G ≤ 5742 := by
    calc
      _ ≤ ∑ _i : I, 174 := Finset.sum_le_sum fun i _ => single i
      _ = _ := by simp
  have sh : tot H ≤ 11484 := by
    unfold tot
    calc
      _ = ∑ i : I, ∑ l ∈ mates i, ∑ j ∈ outside i, ∑ k ∈ third i j,
          h (insert k (insert j {i,l})) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ j ∈ outside i, ∑ l ∈ mates i, ∑ k ∈ third i j,
              h (insert k (insert j {i,l})) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ i : I, ∑ _l ∈ mates i, 174 := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l hl => pair i l hl
      _ = _ := by
        have h2 (i : I) := (sizes.1 i).1
        simp [h2]
  have C : tot (fun _ _ _ => 2) ≤ tot (fun i j k =>
      2 * G i j k + ((H i j k + H j k i) + H k i j)) := by
    apply tot_le
    intro i j k hji hki hkj
    obtain ⟨hc,he⟩ := dirs_split h i j k hji hki hkj
    have T := cut i j k hc
    rw [he] at T
    exact T
  have rot2 : tot (fun i j k => H k i j) = tot H :=
    (tot_rot (fun i j k => H j k i)).trans (tot_rot H)
  rw [tot_const, tot_add, tot_scale, tot_add, tot_add, tot_rot H, rot2] at C
  omega

end TriplePins
```
