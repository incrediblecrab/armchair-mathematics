```lean
namespace SaturatedSheets

private def step {I : Type} [DecidableEq I] (A : Finset I) (i : I) : Finset I :=
  if i ∈ A then A.erase i else insert i A

private def gap {I : Type} [DecidableEq I] (A B : Finset I) : Finset I :=
  (A \ B) ∪ (B \ A)

private theorem half {I : Type} [DecidableEq I] (D : Finset I)
    (p : Finset I → Prop) [DecidablePred p] (hw : ∃ A ⊆ D, p A)
    (unique : ∀ A ⊆ D, p A → ∀ i ∈ D, ∀ j ∈ D,
      ¬p (step A i) → ¬p (step A j) → i = j) :
    D.powerset.card ≤ 2 * (D.powerset.filter p).card := by
  classical
  let Y := D.powerset.filter p
  let Z := D.powerset \ Y
  have ym (A : Finset I) : A ∈ Y ↔ A ⊆ D ∧ p A := by simp [Y]
  have zm (s : ↥Z) : s.val ⊆ D ∧ ¬p s.val := by
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp s.property
    have hs := Finset.mem_powerset.mp h
    exact ⟨hs, fun hp => hn ((ym _).mpr ⟨hs, hp⟩)⟩
  obtain ⟨W, hW, pw⟩ := hw
  have near (s : ↥Z) : ∃ y : ↥Y, ∃ i ∈ D, step y.val i = s.val := by
    obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image Y
      (fun B => (gap B s.val).card) ⟨W, (ym _).mpr ⟨hW, pw⟩⟩
    obtain ⟨hAD, hp⟩ := (ym _).mp hA
    have same (j : I) (hj : j ∉ gap A s.val) : j ∈ A ↔ j ∈ s.val := by
      simp only [gap, Finset.mem_union, Finset.mem_sdiff] at hj
      tauto
    have ine (j : I) (hj : j ∈ gap A s.val) : j ∈ D := by
      rcases Finset.mem_union.mp hj with h | h
      · exact hAD (Finset.mem_sdiff.mp h).1
      · exact (zm s).1 (Finset.mem_sdiff.mp h).1
    have lose (j : I) (hj : j ∈ gap A s.val) : ¬p (step A j) := by
      intro h
      have sub : step A j ⊆ D := by
        by_cases e : j ∈ A
        · simpa [step, e] using (Finset.erase_subset j A).trans hAD
        · simpa [step, e] using Finset.insert_subset (ine j hj) hAD
      have he : gap (step A j) s.val = (gap A s.val).erase j := by
        ext k
        by_cases e : k = j
        · subst k
          rcases Finset.mem_union.mp hj with m | m
          · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
            simp [gap, step, a, b]
          · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
            simp [gap, step, a, b]
        · by_cases ej : j ∈ A <;> simp [gap, step, ej, e]
      have hle := hmin (step A j) ((ym _).mpr ⟨sub, h⟩)
      rw [he] at hle
      exact (not_lt_of_ge hle) (Finset.card_erase_lt_of_mem hj)
    obtain ⟨i, hi⟩ : (gap A s.val).Nonempty := by
      by_contra hn
      have e : A = s.val := Finset.ext fun j => same j (fun hj => hn ⟨j,hj⟩)
      exact (zm s).2 (e ▸ hp)
    refine ⟨⟨A,hA⟩, i, ine i hi, ?_⟩
    change step A i = s.val
    ext j
    by_cases e : j = i
    · subst j
      rcases Finset.mem_union.mp hi with h | h
      · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
        simp [step, a, b]
      · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
        simp [step, a, b]
    · have h := same j (fun hj =>
        e (unique A hAD hp j (ine j hj) i (ine i hi) (lose j hj) (lose i hi)))
      by_cases m : i ∈ A <;> simpa [step, m, e] using h
  choose g hg using near
  have inj : Function.Injective g := by
    intro s t h
    obtain ⟨i,hi,ei⟩ := hg s
    obtain ⟨j,hj,ej⟩ := hg t
    rw [← h] at ej
    obtain ⟨hd,hp⟩ := (ym _).mp (g s).property
    have eq := unique _ hd hp i hi j hj
      (by rw [ei]; exact (zm s).2) (by rw [ej]; exact (zm t).2)
    subst j
    exact Subtype.ext (ei.symm.trans ej)
  have hc : Z.card ≤ Y.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  have hsum : Z.card + Y.card = D.powerset.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change D.powerset.card ≤ 2 * Y.card
  omega

private def star {I : Type} [DecidableEq I] [Fintype I]
    (F : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => F (step A i) ≠ F A

private theorem mem_star {I : Type} [DecidableEq I] [Fintype I]
    (F : Finset I → Bool) (A : Finset I) (i : I) :
    i ∈ star F A ↔ F (step A i) ≠ F A := by simp [star]

private theorem impossible_three {I : Type} [DecidableEq I] (S : Finset I)
    (hs : S.card ≤ 2) {a b k : I} (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S) : False := by
  have sub : ({a,b,k} : Finset I) ⊆ S :=
    Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hk))
  have h := Finset.card_le_card sub
  have c : ({a,b,k} : Finset I).card = 3 := by simp [ab,ak,bk]
  omega

private theorem commute_insert {I : Type} [DecidableEq I] (A : Finset I)
    {i j : I} (h : i ≠ j) : step (insert j A) i = insert j (step A i) := by
  ext k
  by_cases hm : i ∈ A <;> by_cases hk : k = i <;> by_cases hj : k = j <;>
    simp_all [step]

private theorem count_indicator {α : Type} (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ a ∈ S, (if p a then 1 else 0 : ℕ) := by
  calc
    _ = ∑ _a ∈ S.filter p, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

private theorem sheet_bound {I : Type} [DecidableEq I] [Fintype I]
    (F : Finset I → Bool) (v : ℕ)
    (c₀ : ∀ A, F A = false → (star F A).card ≤ 2)
    (c₁ : ∀ A, F A = true → (star F A).card ≤ v)
    (D K : Finset I) (t : I) (td : t ∉ D)
    (outside : ∀ k ∈ K, k ≠ t ∧ k ∉ D)
    (base : ∀ A ⊆ D, F A = false)
    (sheet : ∀ A ⊆ D, F (insert t A) = true)
    (spoiled : ∀ k ∈ K, ∃ A ⊆ D, F (insert k (insert t A)) = false) :
    K.card ≤ 2 * (v-1) := by
  classical
  let p (A : Finset I) (k : I) := F (insert k (insert t A)) = false
  have low (k : I) (hk : k ∈ K) :
      D.powerset.card ≤ 2 * (D.powerset.filter fun A => p A k).card := by
    apply half D (fun A => p A k) (spoiled k hk)
    intro A hA hp i hi j hj hni hnj
    by_contra hn
    obtain ⟨kt,kd⟩ := outside k hk
    let B := insert k (insert t A)
    have hB : F B = false := hp
    have kA : k ∉ A := fun h => kd (hA h)
    have mk : k ∈ star F B := by
      apply (mem_star ..).mpr
      change F (step (insert k (insert t A)) k) ≠ F B
      simp [step,kt,kA,sheet A hA,hB]
    have other (r : I) (hr : r ∈ D) (ne : ¬p (step A r) k) : r ∈ star F B := by
      have rk : r ≠ k := fun e => kd (e ▸ hr)
      have rt : r ≠ t := fun e => td (e ▸ hr)
      apply (mem_star ..).mpr
      rw [hB]
      change F (step (insert k (insert t A)) r) ≠ false
      rw [commute_insert _ rk, commute_insert _ rt]
      exact ne
    have ik : i ≠ k := fun e => kd (e ▸ hi)
    have jk : j ≠ k := fun e => kd (e ▸ hj)
    exact impossible_three _ (c₀ B hB) hn ik jk (other i hi hni) (other j hj hnj) mk
  have high (A : Finset I) (hm : A ∈ D.powerset) :
      (K.filter (p A)).card ≤ v-1 := by
    have hd := Finset.mem_powerset.mp hm
    have ta : t ∉ A := fun h => td (hd h)
    have nt : t ∉ K.filter (p A) := fun h =>
      (outside t (Finset.mem_filter.mp h).1).1 rfl
    have sub : insert t (K.filter (p A)) ⊆ star F (insert t A) := by
      intro k hk
      apply (mem_star ..).mpr
      rcases Finset.mem_insert.mp hk with h | h
      · subst k
        simp [step,ta,base A hd,sheet A hd]
      · obtain ⟨hk, hp⟩ := Finset.mem_filter.mp h
        obtain ⟨kt,kd⟩ := outside k hk
        have ka : k ∉ A := fun e => kd (hd e)
        change F (insert k (insert t A)) = false at hp
        simp [step,kt,ka,hp,sheet A hd]
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem nt] at h
    have h' := c₁ _ (sheet A hd)
    omega
  have hsum : K.card * D.powerset.card ≤ (2*(v-1)) * D.powerset.card := calc
    _ = ∑ _k ∈ K, D.powerset.card := by simp
    _ ≤ ∑ k ∈ K, 2 * (D.powerset.filter fun A => p A k).card := Finset.sum_le_sum low
    _ = 2 * ∑ A ∈ D.powerset, (K.filter (p A)).card := by
      simp_rw [count_indicator]
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _A ∈ D.powerset, (v-1) := Nat.mul_le_mul_left _ (Finset.sum_le_sum high)
    _ = _ := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have pos : 0 < D.powerset.card := Finset.card_pos.mpr
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  by_contra! hn
  exact (not_lt_of_ge hsum) (Nat.mul_lt_mul_of_pos_right hn pos)

theorem saturated_pair_cover {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (v : ℕ)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hx : f x = false) (a b : I) (ab : a ≠ b)
    (ha : f (flip x {a}) = true) (hb : f (flip x {b}) = true) :
    ∃ E : Finset I, a ∉ E ∧ b ∉ E ∧ E.card ≤ 4*(v-1) ∧
      ∀ B : Finset I, f (flip x B) = true → a ∉ B → b ∉ B → 2 ≤ (B ∩ E).card := by
  classical
  let F (A : Finset I) := f (flip x A)
  have move (A : Finset I) (i : I) : flip (flip x A) {i} = flip x (step A i) := by
    funext j
    by_cases h : i ∈ A <;> by_cases e : j = i <;> simp_all [flip,step]
  have cost (A : Finset I) : (star F A).card = sensitivityAt f (flip x A) := by
    unfold star sensitivityAt
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,F,move]
  have c₀ (A : Finset I) (h : F A = false) : (star F A).card ≤ 2 :=
    (cost A).trans_le (h₀ _ h)
  have c₁ (A : Finset I) (h : F A = true) : (star F A).card ≤ v :=
    (cost A).trans_le (h₁ _ h)
  have fx : flip x (∅ : Finset I) = x := by funext i; simp [flip]
  have zero : F ∅ = false := by change f (flip x ∅) = false; rw [fx,hx]
  let good (D : Finset I) := a ∉ D ∧ b ∉ D ∧
    ∀ A ⊆ D, F (insert a A) = true ∧ F (insert b A) = true
  have gzero : good ∅ := by
    refine ⟨Finset.notMem_empty _,Finset.notMem_empty _,fun A h => ?_⟩
    have e : A = ∅ := Finset.Subset.antisymm h (Finset.empty_subset _)
    subst A
    exact ⟨ha,hb⟩
  let G := Finset.univ.filter good
  have gm (A : Finset I) : A ∈ G ↔ good A := by simp [G]
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image G (fun A : Finset I => A.card)
    ⟨∅,(gm _).mpr gzero⟩
  obtain ⟨ad,bd,sheets⟩ := (gm _).mp hD
  have keep (A : Finset I) (hA : A ⊆ D) (hf : F A = false) (k : I)
      (ko : k ∉ A) (ka : k ≠ a) (kb : k ≠ b) : F (insert k A) = false := by
    by_contra nk
    have hit (r : I) (hr : r ∉ A) (h : F (insert r A) ≠ false) : r ∈ star F A :=
      (mem_star ..).mpr (by simpa only [step,if_neg hr,hf] using h)
    obtain ⟨aa,bb⟩ := sheets A hA
    exact impossible_three _ (c₀ A hf) ab ka.symm kb.symm
      (hit a (fun h => ad (hA h)) (by simp [aa]))
      (hit b (fun h => bd (hA h)) (by simp [bb])) (hit k ko nk)
  have base (A : Finset I) (hA : A ⊆ D) : F A = false := by
    induction A using Finset.induction_on with
    | empty => exact zero
    | @insert i A hi ih =>
      have h := Finset.insert_subset_iff.mp hA
      exact keep A h.2 (ih h.2) i hi (fun e => ad (e ▸ h.1)) (fun e => bd (e ▸ h.1))
  let E := Finset.univ \ insert a (insert b D)
  have em (k : I) : k ∈ E ↔ k ≠ a ∧ k ≠ b ∧ k ∉ D := by simp [E,not_or]
  let K (t : I) := E.filter fun k => ∃ A ⊆ D, F (insert k (insert t A)) = false
  have km (t k : I) : k ∈ K t ↔ k ∈ E ∧ ∃ A ⊆ D, F (insert k (insert t A)) = false :=
    Finset.mem_filter
  have cover : E ⊆ K a ∪ K b := by
    intro k hk
    obtain ⟨ka,kb,kd⟩ := (em k).mp hk
    by_contra hn
    have clean (t : I) (nt : k ∉ K t) (A : Finset I) (hA : A ⊆ D) :
        F (insert k (insert t A)) = true := by
      cases h : F (insert k (insert t A)) with
      | true => rfl
      | false => exact (nt ((km ..).mpr ⟨hk,A,hA,h⟩)).elim
    have gd : good (insert k D) := by
      refine ⟨by simp [ka.symm,ad], by simp [kb.symm,bd], fun A hA => ?_⟩
      by_cases hi : k ∈ A
      · have sub : A.erase k ⊆ D := by
          intro j hj
          obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (hA m)).resolve_left ne
        have u := clean a (fun h => hn (Finset.mem_union_left _ h)) _ sub
        have w := clean b (fun h => hn (Finset.mem_union_right _ h)) _ sub
        rw [Finset.insert_comm k a, Finset.insert_erase hi] at u
        rw [Finset.insert_comm k b, Finset.insert_erase hi] at w
        exact ⟨u,w⟩
      · apply sheets A
        intro j hj
        exact (Finset.mem_insert.mp (hA hj)).resolve_left (fun e => hi (e ▸ hj))
    have hle := hmax _ ((gm _).mpr gd)
    simp [Finset.card_insert_of_notMem kd] at hle
  have side (t : I) (td : t ∉ D) (tk : ∀ k ∈ E, k ≠ t)
      (h : ∀ A ⊆ D, F (insert t A) = true) : (K t).card ≤ 2*(v-1) :=
    sheet_bound F v c₀ c₁ D (K t) t td
      (fun k hk => ⟨tk k ((km ..).mp hk).1, ((em k).mp ((km ..).mp hk).1).2.2⟩)
      base h (fun k hk => ((km ..).mp hk).2)
  have sa := side a ad (fun k hk => ((em k).mp hk).1) (fun A h => (sheets A h).1)
  have sb := side b bd (fun k hk => ((em k).mp hk).2.1) (fun A h => (sheets A h).2)
  have ce := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  refine ⟨E, fun h => ((em a).mp h).1 rfl, fun h => ((em b).mp h).2.1 rfl,
    by omega, ?_⟩
  intro B hB na nb
  have extB (i : I) (hi : i ∈ B) (hd : i ∉ D) : i ∈ B ∩ E :=
    Finset.mem_inter.mpr ⟨hi,(em i).mpr ⟨fun e => na (e ▸ hi),fun e => nb (e ▸ hi),hd⟩⟩
  have ne : (B ∩ E).Nonempty := by
    by_contra hn
    have h := base B (fun i hi => by by_contra hd; exact hn ⟨i,extB i hi hd⟩)
    change F B = true at hB
    simp [h] at hB
  obtain ⟨k,hk⟩ := ne
  obtain ⟨ka,kb,kd⟩ := (em k).mp (Finset.mem_inter.mp hk).2
  by_contra! small
  have one : (B ∩ E).card ≤ 1 := by omega
  have eq : insert k (B ∩ D) = B := by
    apply Finset.Subset.antisymm
    · exact Finset.insert_subset (Finset.mem_inter.mp hk).1 Finset.inter_subset_left
    · intro i hi
      by_cases hd : i ∈ D
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hi,hd⟩)
      · exact Finset.mem_insert.mpr (Or.inl (Finset.card_le_one.mp one i (extB i hi hd) k hk))
  have bad := keep (B ∩ D) Finset.inter_subset_right (base _ Finset.inter_subset_right)
    k (fun h => kd (Finset.mem_inter.mp h).2) ka kb
  rw [eq] at bad
  change F B = true at hB
  simp [bad] at hB

theorem saturated_pair_mass {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (v : ℕ) (hv : 0 < v)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hx : f x = false) (a b : I) (ab : a ≠ b)
    (ha : f (flip x {a}) = true) (hb : f (flip x {b}) = true)
    (R : Finset (Finset I)) (w : Finset I → ℝ) (hw : ∀ B ∈ R, 0 ≤ w B)
    (hit : ∀ B ∈ R, f (flip x B) = true)
    (unitLoad : ∀ i : I, (∑ B ∈ R, if i ∈ B then w B else 0) ≤ 1) :
    (∑ B ∈ R, w B) ≤ 2 * (v : ℝ) := by
  classical
  obtain ⟨E, _, _, hE, cover⟩ := saturated_pair_cover f x v h₀ h₁ hx a b ab ha hb
  let z (B : Finset I) (i : I) : ℝ := if i ∈ B then w B else 0
  have nz (B : Finset I) (hB : B ∈ R) (i : I) : 0 ≤ z B i := by
    by_cases h : i ∈ B <;> simp [z,h,hw B hB]
  have cap (i : I) : (∑ B ∈ R, z B i) ≤ 1 := unitLoad i
  have row (B : Finset I) (hB : B ∈ R) :
      2 * w B ≤ 2 * z B a + 2 * z B b + ∑ i ∈ E, z B i := by
    have rest : 0 ≤ ∑ i ∈ E, z B i := Finset.sum_nonneg fun i _ => nz B hB i
    by_cases hA : a ∈ B
    · have e : z B a = w B := if_pos hA
      linarith only [e, nz B hB b, rest]
    by_cases hB' : b ∈ B
    · have e : z B b = w B := if_pos hB'
      linarith only [e, nz B hB a, rest]
    have count : (2 : ℝ) ≤ ((B ∩ E).card : ℝ) := by
      exact_mod_cast cover B (hit B hB) hA hB'
    have filt : E.filter (fun i => i ∈ B) = B ∩ E := by
      ext i
      simp [and_comm]
    have total : (∑ i ∈ E, z B i) = ((B ∩ E).card : ℝ) * w B := calc
      _ = ∑ _i ∈ E.filter (fun i => i ∈ B), w B := by simp only [z, Finset.sum_filter]
      _ = _ := by rw [filt]; simp [nsmul_eq_mul]
    linarith only [total, mul_le_mul_of_nonneg_right count (hw B hB), nz B hB a, nz B hB b]
  have bound := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at bound
  have swap : (∑ B ∈ R, ∑ i ∈ E, z B i) = ∑ i ∈ E, ∑ B ∈ R, z B i := Finset.sum_comm
  rw [swap] at bound
  have exterior : (∑ i ∈ E, ∑ B ∈ R, z B i) ≤ (E.card : ℝ) := calc
    _ ≤ ∑ _i ∈ E, (1 : ℝ) := Finset.sum_le_sum fun i _ => cap i
    _ = _ := by simp
  have hsize : (E.card : ℝ) ≤ 4 * ((v-1 : ℕ) : ℝ) := by exact_mod_cast hE
  have hs : v-1+1 = v := by omega
  have hs' : ((v-1 : ℕ) : ℝ) + 1 = (v : ℝ) := by exact_mod_cast hs
  linarith only [bound, exterior, hsize, hs', cap a, cap b]

theorem saturated_blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (v : ℕ) (hv : 0 < v)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hx : f x = false) (a b : I) (ab : a ≠ b)
    (ha : f (flip x {a}) = true) (hb : f (flip x {b}) = true) :
    blockSensitivityAt f x ≤ 2 * v := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro R _
  split_ifs with pack
  · have hit (B : Finset I) (hB : B ∈ R) : f (flip x B) = true := by
      cases he : f (flip x B) with
      | true => rfl
      | false => exact False.elim ((pack.2 B hB).2 (he.trans hx.symm))
    have cap (i : I) : (∑ B ∈ R, if i ∈ B then (1 : ℝ) else 0) ≤ 1 := by
      let S := R.filter fun B => i ∈ B
      have small : S.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro B hB C hC
        obtain ⟨br,bi⟩ := Finset.mem_filter.mp hB
        obtain ⟨cr,ci⟩ := Finset.mem_filter.mp hC
        by_contra ne
        exact Finset.disjoint_left.mp (pack.1 B br C cr ne) bi ci
      calc
        _ = ∑ _B ∈ S, (1 : ℝ) := by simp only [S, Finset.sum_filter]
        _ = (S.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast small
    have hm := saturated_pair_mass f x v hv h₀ h₁ hx a b ab ha hb R
      (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hit cap
    have hcard : (R.card : ℝ) ≤ 2 * (v : ℝ) := by simpa using hm
    exact_mod_cast hcard
  · exact Nat.zero_le _

end SaturatedSheets
```
