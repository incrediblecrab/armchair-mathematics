```lean
namespace OptimalPorts

def cost (n : ℕ) : ℕ :=
  200 * n + (if 2 ≤ n then 14 else 0) + (if 3 ≤ n then 1 else 0)

noncomputable def score {I K : Type} [Fintype K] (W : K → Finset I) : ℕ :=
  ∑ k, cost (W k).card

def Chart {I K : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) : Prop :=
  f x = false ∧ (Pairwise fun a b => Disjoint (W a) (W b)) ∧
    ∀ k, f (flip x (W k)) = true

def Best {I K : Type} [Fintype K] (f : (I → Bool) → Bool) (W : K → Finset I) : Prop :=
  ∀ y V, Chart f y V → score W ≤ score V

theorem exists_best {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (hc : Chart f x W) :
    ∃ y (V : K → Finset I), Chart f y V ∧ Best f V := by
  classical
  let feasible (n : ℕ) := ∃ y (V : K → Finset I), Chart f y V ∧ score V = n
  have ex : ∃ n, feasible n := ⟨_, x, W, hc, rfl⟩
  obtain ⟨y, V, hv, he⟩ := Nat.find_spec ex
  refine ⟨y, V, hv, ?_⟩
  intro z Z hZ
  rw [he]
  exact Nat.find_min' ex ⟨z, Z, hZ, rfl⟩

noncomputable def guards {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (d : K) (i : I) : Finset K := by
  classical
  exact Finset.univ.filter fun k =>
    k ≠ d ∧ f (flip (flip x (W k)) {i}) = false

private theorem memG {I K : Type} [Fintype K]
    {f : (I → Bool) → Bool} {x : I → Bool} {W : K → Finset I}
    {d k : K} {i : I} :
    k ∈ guards f x W d i ↔ k ≠ d ∧ f (flip (flip x (W k)) {i}) = false := by
  classical
  simp [guards]

def Profile {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) : Prop :=
  ∀ d i, i ∈ W d →
    ((W d).card = 2 → (guards f x W d i).card = 2) ∧
    ((W d).card = 3 → (guards f x W d i).card = 1 ∧
      ∀ p ∈ guards f x W d i, (W p).card = 2)

noncomputable def slide {I K : Type} (W : K → Finset I)
    (d p : K) (i : I) (k : K) : Finset I := by
  classical
  exact if k = d then (W d).erase i else if k = p then insert i (W p) else W k

private theorem cost_strict {a b : ℕ} (h : a < b) : cost a < cost b := by
  unfold cost
  split_ifs <;> omega

private theorem proper_false {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (hc : Chart f x W) (best : Best f W)
    (d : K) (A : Finset I) (sub : A ⊆ W d) (lt : A.card < (W d).card) :
    f (flip x A) = false := by
  classical
  cases h : f (flip x A) with
  | false => rfl
  | true =>
    exfalso
    let V (k : K) := if k = d then A else W k
    have incl (k : K) : V k ⊆ W k := by
      by_cases e : k = d
      · subst k; simpa [V] using sub
      · simp [V, e]
    have hit (k : K) : f (flip x (V k)) = true := by
      by_cases e : k = d
      · subst k; simpa [V] using h
      · simpa [V, e] using hc.2.2 k
    have lo := best x V ⟨hc.1, fun {a b} ne => (hc.2.1 ne).mono (incl a) (incl b), hit⟩
    apply (not_lt_of_ge lo)
    unfold score
    apply Finset.sum_lt_sum
    · intro k _
      by_cases e : k = d
      · subst k; simpa [V] using (cost_strict lt).le
      · simp [V, e]
    · exact ⟨d, Finset.mem_univ _, by simpa [V] using cost_strict lt⟩

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext u
  by_cases a : u ∈ A <;> by_cases b : u ∈ B <;> simp [flip, a, b]

private theorem slide_chart {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (hc : Chart f x W) (d p : K) (i : I) (hi : i ∈ W d)
    (neutral : f (flip x {i}) = false)
    (onlyGuard : ∀ k ∈ guards f x W d i, k = p) :
    Chart f (flip x {i}) (slide W d p i) := by
  classical
  let V := slide W d p i
  have outside {k : K} (hd : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (hc.2.1 hd) h hi
  have old (k : K) (a : I) (ha : a ∈ V k) (hn : a ≠ i) : a ∈ W k := by
    by_cases hd : k = d
    · subst k; simpa [V, slide, hn] using ha
    by_cases hp : k = p
    · simp only [V, slide, if_neg hd, if_pos hp, Finset.mem_insert] at ha
      exact ha.resolve_left hn
    · simpa only [V, slide, if_neg hd, if_neg hp] using ha
  have owner (k : K) (h : i ∈ V k) : k = p := by
    by_contra hp
    by_cases hd : k = d
    · subst k; simp [V, slide] at h
    · exact outside hd (by simpa [V, slide, hd, hp] using h)
  refine ⟨neutral, ?_, ?_⟩
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro u hu hv
    by_cases e : u = i
    · subst u; exact hab ((owner a hu).trans (owner b hv).symm)
    · exact Finset.disjoint_left.mp (hc.2.1 hab) (old a u hu e) (old b u hv e)
  · intro k
    by_cases hd : k = d
    · subst k
      have fl : flip (flip x {i}) (slide W d p i d) = flip x (W d) := by
        funext u
        by_cases e : u = i
        · subst u; simp [slide, flip, hi]
        · simp [slide, flip, e]
      rw [fl]
      exact hc.2.2 d
    by_cases hp : k = p
    · subst k
      have fl : flip (flip x {i}) (slide W d p i p) = flip x (W p) := by
        funext u
        by_cases e : u = i
        · subst u; simp [slide, flip, hd, outside hd]
        · simp [slide, flip, hd, e]
      rw [fl]
      exact hc.2.2 p
    have vk : slide W d p i k = W k := by simp [slide, hd, hp]
    rw [vk, commute x {i} (W k)]
    cases h : f (flip (flip x (W k)) {i}) with
    | false => exact False.elim (hp (onlyGuard k (memG.mpr ⟨hd, h⟩)))
    | true => rfl

private theorem slide_balance {I K : Type} [Fintype K]
    (W : K → Finset I) (d p : K) (i : I) (pd : p ≠ d) :
    score (slide W d p i) + cost (W d).card + cost (W p).card =
      score W + cost ((W d).erase i).card + cost (insert i (W p)).card := by
  classical
  have bal (k : K) :
      cost (slide W d p i k).card + (if k = d then cost (W d).card else 0) +
        (if k = p then cost (W p).card else 0) =
      cost (W k).card + (if k = d then cost ((W d).erase i).card else 0) +
        (if k = p then cost (insert i (W p)).card else 0) := by
    by_cases hd : k = d
    · subst k; simp [slide, pd.symm, Nat.add_comm]
    by_cases hp : k = p
    · subst k; simp [slide, pd, Nat.add_comm]
    · simp [slide, hd, hp]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset K)) rfl (fun k _ => bal k)
  simpa [score, Finset.sum_add_distrib] using h

private theorem only_of_one {K : Type} {S : Finset K} {p : K}
    (one : S.card = 1) (hp : p ∈ S) : ∀ k ∈ S, k = p := by
  classical
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp one
  have pt : p = t := by simpa [ht] using hp
  intro k hk
  simpa [ht, pt] using hk

set_option maxHeartbeats 2500000 in
private theorem derive_profile {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (cap : ∀ y, f y = true → sensitivityAt f y ≤ 6)
    (hc : Chart f x W) (best : Best f W) (wide : ∀ k, 2 ≤ (W k).card) :
    (∀ k, (W k).card = 2 ∨ (W k).card = 3) ∧ Profile f x W := by
  classical
  have neutral (d : K) (i : I) (hi : i ∈ W d) : f (flip x {i}) = false :=
    proper_false f x W hc best d {i} (Finset.singleton_subset_iff.mpr hi) (by simpa using wide d)
  have present (d : K) (i : I) (hi : i ∈ W d) : (guards f x W d i).Nonempty := by
    by_contra hn
    have ch := slide_chart f x W hc d d i hi (neutral d i hi)
      (fun k hk => False.elim (hn ⟨k, hk⟩))
    have lo := best _ _ ch
    have er := Finset.card_erase_add_one hi
    have less := cost_strict (show ((W d).erase i).card < (W d).card by omega)
    apply (not_lt_of_ge lo)
    unfold score
    apply Finset.sum_lt_sum
    · intro k _
      by_cases e : k = d
      · subst k; simpa [slide] using less.le
      · simp [slide, e]
    · exact ⟨d, Finset.mem_univ _, by simpa [slide] using less⟩
  have rule (d : K) (i : I) (hi : i ∈ W d) (p : K) (hp : p ∈ guards f x W d i)
      (onlyG : ∀ k ∈ guards f x W d i, k = p) :
      (W d).card ≠ 2 ∧ ((W d).card = 3 → (W p).card = 2) := by
    have pd := (memG.mp hp).1
    have ip : i ∉ W p := fun h => Finset.disjoint_left.mp (hc.2.1 pd) h hi
    have ch := slide_chart f x W hc d p i hi (neutral d i hi) onlyG
    have lo := best _ _ ch
    have e := slide_balance W d p i pd
    have move : cost (W d).card + cost (W p).card ≤
        cost ((W d).erase i).card + cost (insert i (W p)).card := by omega
    rw [Finset.card_insert_of_notMem ip] at move
    have er := Finset.card_erase_add_one hi
    have wp := wide p
    constructor
    · intro dw
      have ew : ((W d).erase i).card = 1 := by omega
      rw [dw, ew] at move
      unfold cost at move
      split_ifs at move <;> omega
    · intro dw
      have ew : ((W d).erase i).card = 2 := by omega
      rw [dw, ew] at move
      unfold cost at move
      split_ifs at move <;> omega
  have minG (d : K) (i : I) (hi : i ∈ W d) :
      (if (W d).card = 2 then 2 else 1) ≤ (guards f x W d i).card := by
    have pos := Finset.card_pos.mpr (present d i hi)
    split_ifs with dw
    · by_contra! small
      have one : (guards f x W d i).card = 1 := by omega
      obtain ⟨p, hp⟩ := present d i hi
      exact (rule d i hi p hp (only_of_one one hp)).1 dw
    · omega
  let out (k : K) := Finset.univ.filter fun i : I =>
    i ∉ W k ∧ f (flip (flip x (W k)) {i}) = false
  have capacity (k : K) : (W k).card + (out k).card ≤ 6 := by
    have sep : Disjoint (W k) (out k) := Finset.disjoint_left.mpr
      fun _ h h' => (Finset.mem_filter.mp h').2.1 h
    have sub : W k ∪ out k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with h | h
      · have fl : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext u
          by_cases e : u = i
          · subst u; simp [flip, h]
          · simp [flip, e]
        have er := Finset.card_erase_add_one h
        rw [fl, proper_false f x W hc best k _ (Finset.erase_subset _ _) (by omega), hc.2.2 k]
        decide
      · rw [(Finset.mem_filter.mp h).2.2, hc.2.2 k]
        decide
    calc
      _ = (W k ∪ out k).card := (Finset.card_union_of_disjoint sep).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ 6 := cap _ (hc.2.2 k)
  let C (d : K) := ∑ i ∈ W d, (guards f x W d i).card
  have incoming : (∑ d, C d) ≤ ∑ p, (out p).card := by
    let seen (i : I) := Finset.univ.filter fun p : K => i ∈ out p
    have agree (d : K) (i : I) (hi : i ∈ W d) : guards f x W d i = seen i := by
      ext p
      simp only [memG, seen, out, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨pd, h⟩
        exact ⟨fun hp => Finset.disjoint_left.mp (hc.2.1 pd) hp hi, h⟩
      · rintro ⟨hn, h⟩
        exact ⟨fun e => hn (e ▸ hi), h⟩
    have ec (i : I) : (seen i).card = ∑ p : K, if i ∈ out p then (1 : ℕ) else 0 := by
      calc
        _ = ∑ _p ∈ seen i, (1 : ℕ) := by simp
        _ = _ := by simp only [seen, Finset.sum_filter]
    calc
      _ = ∑ d, ∑ i ∈ W d, (seen i).card := by
        apply Finset.sum_congr rfl
        intro d _
        exact Finset.sum_congr rfl (fun i hi => congrArg Finset.card (agree d i hi))
      _ = ∑ i ∈ Finset.univ.biUnion W, (seen i).card :=
        (Finset.sum_biUnion (by intro a ha b hb hab; exact hc.2.1 hab)).symm
      _ ≤ ∑ i, (seen i).card := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ = ∑ p, (out p).card := by
        simp_rw [ec]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        have e : Finset.univ.filter (fun i => i ∈ out p) = out p := by ext; simp
        rw [← Finset.sum_filter, e] <;> simp
  have need (d : K) : (W d).card * (if (W d).card = 2 then 2 else 1) ≤ C d := by
    calc
      _ = ∑ _i ∈ W d, (if (W d).card = 2 then 2 else 1 : ℕ) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => minG d i hi
  have floor6 (d : K) : 6 ≤ (W d).card + C d := by
    have h := need d
    have w := wide d
    by_cases e : (W d).card = 2 <;> simp [e] at h <;> omega
  have total : (∑ k, ((W k).card + C k)) ≤ ∑ _k : K, (6 : ℕ) := by
    calc
      _ = (∑ k, (W k).card) + ∑ k, C k := Finset.sum_add_distrib
      _ ≤ (∑ k, (W k).card) + ∑ k, (out k).card := Nat.add_le_add_left incoming _
      _ = ∑ k, ((W k).card + (out k).card) := Finset.sum_add_distrib.symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => capacity k
  have exact6 (d : K) : (W d).card + C d = 6 := by
    apply le_antisymm _ (floor6 d)
    by_contra! bad
    exact (not_lt_of_ge total) (Finset.sum_lt_sum (fun k _ => floor6 k)
      ⟨d, Finset.mem_univ _, bad⟩)
  have tight (d : K) (i : I) (hi : i ∈ W d) :
      (guards f x W d i).card = (if (W d).card = 2 then 2 else 1) := by
    apply le_antisymm _ (minG d i hi)
    by_contra! bad
    have st : (∑ _j ∈ W d, (if (W d).card = 2 then 2 else 1 : ℕ)) < C d :=
      Finset.sum_lt_sum (fun j hj => minG d j hj) ⟨i, hi, bad⟩
    have w := wide d
    have e := exact6 d
    by_cases h : (W d).card = 2 <;> simp [h] at st <;> omega
  constructor
  · intro k
    by_cases h : (W k).card = 2
    · exact Or.inl h
    · have a := need k
      have b := exact6 k
      have c := wide k
      simp [h] at a
      exact Or.inr (by omega)
  · intro d i hi
    constructor
    · intro h; simpa [h] using tight d i hi
    · intro h
      have one : (guards f x W d i).card = 1 := by simpa [h] using tight d i hi
      exact ⟨one, fun p hp => (rule d i hi p hp (only_of_one one hp)).2 h⟩

/-- A minimum-score packing with no singleton automatically has the
transfer-stable profile required by the twice-triples counting argument. -/
theorem optimal_stable_profile {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (cap : ∀ y, f y = true → sensitivityAt f y ≤ 6)
    (hc : Chart f x W) (best : Best f W) (wide : ∀ k, 2 ≤ (W k).card) :
    (∀ k, (W k).card = 2 ∨ (W k).card = 3) ∧ Profile f x W ∧
      ∀ d i, i ∈ W d → (W d).card = 3 →
        ∀ p ∈ guards f x W d i, Profile f (flip x {i}) (slide W d p i) := by
  classical
  obtain ⟨sizes, prof⟩ := derive_profile f x W cap hc best wide
  refine ⟨sizes, prof, ?_⟩
  intro d i hi dw p hp
  obtain ⟨one, recipients⟩ := (prof d i hi).2 dw
  have pw := recipients p hp
  have pd := (memG.mp hp).1
  have ip : i ∉ W p := fun h => Finset.disjoint_left.mp (hc.2.1 pd) h hi
  have neutral : f (flip x {i}) = false := proper_false f x W hc best d {i}
    (Finset.singleton_subset_iff.mpr hi) (by simp [dw])
  have ch := slide_chart f x W hc d p i hi neutral (only_of_one one hp)
  have er : ((W d).erase i).card = 2 := by
    have h := Finset.card_erase_add_one hi
    omega
  have ins : (insert i (W p)).card = 3 := by rw [Finset.card_insert_of_notMem ip, pw]
  have bal := slide_balance W d p i pd
  rw [dw, pw, er, ins] at bal
  have same : score (slide W d p i) = score W := by omega
  have nb : Best f (slide W d p i) := by
    intro y V hV
    rw [same]
    exact best y V hV
  have nw (k : K) : 2 ≤ (slide W d p i k).card := by
    by_cases hd : k = d
    · subst k; simp [slide, er]
    by_cases hk : k = p
    · subst k
      have vp : slide W d p i p = insert i (W p) := by simp [slide, pd]
      rw [vp, ins]
      decide
    · simpa [slide, hd, hk] using wide k
  exact (derive_profile f (flip x {i}) (slide W d p i) cap ch nb nw).2

end OptimalPorts
```
