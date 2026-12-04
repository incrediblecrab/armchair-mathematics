```lean
namespace GuardGraph

private def deg {J : Type*} (c : J → J → ℕ) (a : J) (S : Finset J) : ℕ :=
  ∑ b ∈ S, c a b

private def mass {J : Type*} (c : J → J → ℕ) (S : Finset J) : ℕ :=
  ∑ a ∈ S, deg c a S

private theorem edge_le {J : Type*} (c : J → J → ℕ) (a : J)
    {b : J} {S : Finset J} (hb : b ∈ S) : c a b ≤ deg c a S := by
  classical
  exact Finset.single_le_sum (f := c a) (by intros; omega) hb

private theorem deg_insert {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (i a : J) (S : Finset J) (ha : a ∉ S) :
    deg c i (insert a S) = c i a + deg c i S := by
  simp [deg, ha]

private theorem deg_erase {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (i a : J) (S : Finset J) (ha : a ∈ S) :
    deg c i S = c i a + deg c i (S.erase a) := by
  simpa only [Finset.insert_erase ha] using
    deg_insert c i a (S.erase a) (Finset.notMem_erase a S)

private theorem mass_insert {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (a : J) (S : Finset J) (ha : a ∉ S) :
    mass c (insert a S) = mass c S + 2 * deg c a S := by
  have swap : (∑ i ∈ S, c i a) = deg c a S :=
    Finset.sum_congr rfl fun i _ => sym i a
  simp only [mass, Finset.sum_insert ha, deg_insert c _ a S ha,
    diag, zero_add, Finset.sum_add_distrib, swap]
  omega

private theorem mass_erase {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (a : J) (S : Finset J) (ha : a ∈ S) :
    mass c S = mass c (S.erase a) + 2 * deg c a S := by
  have hd := deg_erase c a a S ha
  rw [diag, zero_add] at hd
  simpa only [Finset.insert_erase ha, hd] using
    mass_insert c sym diag a (S.erase a) (Finset.notMem_erase a S)

private theorem peel {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (S : Finset J) :
    ∃ T ⊆ S, (∀ a ∈ T, deg c a T ≤ 1) ∧
      4 * (S \ T).card + mass c (S \ T) ≤ mass c S := by
  classical
  let score (T : Finset J) : ℤ := 3 * (T.card : ℤ) - (mass c T : ℤ)
  obtain ⟨T, hmem, opt⟩ := Finset.exists_max_image S.powerset score ⟨∅, by simp⟩
  have ht := Finset.mem_powerset.mp hmem
  let R := S \ T
  have inside (a : J) (ha : a ∈ T) : deg c a T ≤ 1 := by
    have hh := opt (T.erase a) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans ht))
    have hm := mass_erase c sym diag a T ha
    have hn := Finset.card_erase_add_one ha
    dsimp only [score] at hh
    omega
  have outside (a : J) (ha : a ∈ R) : 2 ≤ deg c a T := by
    obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
    have hh := opt (insert a T) (Finset.mem_powerset.mpr (Finset.insert_subset haS ht))
    dsimp only [score] at hh
    rw [Finset.card_insert_of_notMem haT, mass_insert c sym diag a T haT] at hh
    omega
  have hd : Disjoint T R := Finset.disjoint_left.mpr
    fun _ h h' => (Finset.mem_sdiff.mp h').2 h
  have hu : T ∪ R = S := by
    ext a
    simp only [R, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : a ∈ T <;> aesop
  have split (F : J → ℕ) :
      (∑ a ∈ S, F a) = (∑ a ∈ T, F a) + ∑ a ∈ R, F a := by
    rw [← hu, Finset.sum_union hd]
  have ds (a : J) : deg c a S = deg c a T + deg c a R := split (c a)
  have mix : (∑ a ∈ T, deg c a R) = ∑ b ∈ R, deg c b T := by
    unfold deg
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => sym a b
  have hm : mass c S = mass c T + mass c R + 2 * ∑ b ∈ R, deg c b T := by
    calc
      mass c S = (∑ a ∈ T, deg c a S) + ∑ a ∈ R, deg c a S :=
        split (fun a => deg c a S)
      _ = _ := by simp only [mass, ds, Finset.sum_add_distrib, mix] <;> omega
  have lo : (∑ _a ∈ R, (2 : ℕ)) ≤ ∑ a ∈ R, deg c a T := Finset.sum_le_sum outside
  have lo' : R.card * 2 ≤ ∑ a ∈ R, deg c a T := by simpa [nsmul_eq_mul] using lo
  refine ⟨T, ht, inside, ?_⟩
  change 4 * R.card + mass c R ≤ mass c S
  omega

private theorem peel_count {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (k d : ℕ) (S : Finset J)
    (cap : ∀ T ⊆ S, (∀ a ∈ T, deg c a T ≤ 1) → T.card ≤ k) :
    4 * d * S.card ≤ mass c S + 2 * d * (d + 1) * k := by
  classical
  induction d generalizing S with
  | zero => simp
  | succ d ih =>
    obtain ⟨T, ht, hg, hp⟩ := peel c sym diag S
    let R := S \ T
    have hr : R ⊆ S := Finset.sdiff_subset
    have ht' := cap T ht hg
    have hi := ih R (fun U hU h => cap U (hU.trans hr) h)
    have hc : R.card + T.card = S.card := by
      have h₁ : R.card = S.card - T.card := Finset.card_sdiff_of_subset ht
      have h₂ := Finset.card_le_card ht
      omega
    change 4 * R.card + mass c R ≤ mass c S at hp
    calc
      4 * (d + 1) * S.card =
          4 * d * R.card + 4 * R.card + (4 * (d + 1)) * T.card := by rw [← hc]; ring
      _ ≤ (mass c R + 2 * d * (d + 1) * k) + 4 * R.card + (4 * (d + 1)) * k :=
        Nat.add_le_add (Nat.add_le_add_right hi _) (Nat.mul_le_mul_left _ ht')
      _ = (4 * R.card + mass c R) + 2 * (d + 1) * (d + 1 + 1) * k := by ring
      _ ≤ _ := Nat.add_le_add_right hp _

/-- Only certificate guards lying in the union of the packed blocks count.
An average of at most `r` such guards gives at most `(r+1)*k` blocks. -/
theorem guarded_product {I J : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool) (k r : ℕ) (hz : g ∅ = false)
    (budget : ∀ X, g X = false →
      (Finset.univ.filter fun i => g (insert i X) = true).card +
      (X.filter fun i => g (X.erase i) = true).card ≤ k)
    (S : Finset J) (A N : J → Finset I)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (A a) (A b))
    (self : ∀ a, Disjoint (N a) (A a))
    (cert : ∀ a ∈ S, ∀ X, A a ⊆ X → Disjoint (N a) X → g X = true)
    (cost : (∑ a ∈ S, (N a ∩ S.biUnion A).card) ≤ r * S.card) :
    S.card ≤ (r + 1) * k := by
  classical
  let e (a b : J) := (N a ∩ A b).card
  let c (a b : J) := e a b + e b a
  have sym (a b : J) : c a b = c b a := Nat.add_comm _ _
  have diag (a : J) : c a a = 0 := by
    simp [c, e, Finset.disjoint_iff_inter_eq_empty.mp (self a)]
  have row (T : Finset J) (ht : T ⊆ S) (a : J) :
      (∑ b ∈ T, e a b) = (N a ∩ T.biUnion A).card := by
    have heq : T.biUnion (fun b => N a ∩ A b) = N a ∩ T.biUnion A := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      aesop
    rw [← heq, Finset.card_biUnion]
    intro b hb b' hb' hn
    exact (sep b (ht hb) b' (ht hb') hn).mono Finset.inter_subset_right Finset.inter_subset_right
  have hmass : mass c S = 2 * ∑ a ∈ S, (N a ∩ S.biUnion A).card := by
    change (∑ a ∈ S, ∑ b ∈ S, c a b) = _
    simp only [c, Finset.sum_add_distrib]
    have sw : (∑ a ∈ S, ∑ b ∈ S, e b a) = ∑ a ∈ S, ∑ b ∈ S, e a b := Finset.sum_comm
    rw [sw]
    simp_rw [row S Finset.Subset.rfl]
    omega
  have cap (T : Finset J) (ht : T ⊆ S) (hdeg : ∀ a ∈ T, deg c a T ≤ 1) :
      T.card ≤ k := by
    let R := T.biUnion A
    let F := R.powerset.filter fun X => g X = false
    have h0 : ∅ ∈ F := Finset.mem_filter.mpr ⟨by simp, hz⟩
    obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image F (fun X => X.card) ⟨∅, h0⟩
    have hXR := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    have hfalse : g X = false := (Finset.mem_filter.mp hX).2
    let Up := Finset.univ.filter fun i => g (insert i X) = true
    let Dn := X.filter fun i => g (X.erase i) = true
    have bud : Up.card + Dn.card ≤ k := budget X hfalse
    have ud : Disjoint Up Dn := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hii : i ∈ X := (Finset.mem_filter.mp hj).1
      have h : g (insert i X) = true := (Finset.mem_filter.mp hi).2
      rw [Finset.insert_eq_of_mem hii, hfalse] at h
      contradiction
    have out (a : J) (ha : a ∈ T) : (N a ∩ R).card ≤ 1 := by
      rw [← row T ht a]
      have h (b : J) : e a b ≤ c a b := by dsimp only [c]; omega
      exact (Finset.sum_le_sum (s := T) fun b _ => h b).trans (hdeg a ha)
    have unique_in (a b : J) (ha : a ∈ T) (hb : b ∈ T) (hn : a ≠ b)
        (i : I) (hi : i ∈ R) (hia : i ∈ N a) (hib : i ∈ N b) : False := by
      obtain ⟨z, hz', hiz⟩ := Finset.mem_biUnion.mp hi
      have pos (u : J) (hu : i ∈ N u) : 0 < c z u := by
        have hh : 0 < e u z := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hu, hiz⟩⟩
        dsimp only [c]
        omega
      have h1 := pos a hia
      have h2 := pos b hib
      have h3 := deg_erase c z a T ha
      have h4 := edge_le c z (show b ∈ T.erase a from Finset.mem_erase.mpr ⟨Ne.symm hn, hb⟩)
      have h5 := hdeg z hz'
      omega
    have cover (a : J) (ha : a ∈ T) :
        ∃ i ∈ Up ∪ Dn, (i ∈ Up ∧ i ∈ A a) ∨ (i ∈ Dn ∧ i ∈ N a) := by
      by_cases hA : A a ⊆ X
      · have hnot : ¬ Disjoint (N a) X := by
          intro hh
          have hh' := cert a (ht ha) X hA hh
          simp [hfalse] at hh'
        obtain ⟨i, hiN, hiX⟩ := Finset.not_disjoint_iff.mp hnot
        have small := out a ha
        have hs : A a ⊆ X.erase i := by
          intro j hj
          apply Finset.mem_erase.mpr
          exact ⟨fun he => Finset.disjoint_left.mp (self a) hiN (he ▸ hj), hA hj⟩
        have hd : Disjoint (N a) (X.erase i) := by
          apply Finset.disjoint_left.mpr
          intro j hj hje
          obtain ⟨hne, hjX⟩ := Finset.mem_erase.mp hje
          have hh : ({j, i} : Finset I) ⊆ N a ∩ R := by
            intro z hz'
            rcases Finset.mem_insert.mp hz' with he | he
            · subst z
              exact Finset.mem_inter.mpr ⟨hj, hXR hjX⟩
            · obtain rfl := Finset.mem_singleton.mp he
              exact Finset.mem_inter.mpr ⟨hiN, hXR hiX⟩
          have hle := Finset.card_le_card hh
          have hc : ({j, i} : Finset I).card = 2 := by simp [hne]
          omega
        have hiD : i ∈ Dn := Finset.mem_filter.mpr ⟨hiX, cert a (ht ha) _ hs hd⟩
        exact ⟨i, Finset.mem_union_right _ hiD, Or.inr ⟨hiD, hiN⟩⟩
      · obtain ⟨i, hiA, hiX⟩ : ∃ i ∈ A a, i ∉ X := by
          by_contra! hh
          exact hA hh
        have hiR : i ∈ R := Finset.mem_biUnion.mpr ⟨a, ha, hiA⟩
        have hpos : g (insert i X) = true := by
          cases hh : g (insert i X) with
          | true => rfl
          | false =>
            have hf : insert i X ∈ F := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiR hXR), hh⟩
            have hm := hmax _ hf
            simp [hiX] at hm
        have hiU : i ∈ Up := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        exact ⟨i, Finset.mem_union_left _ hiU, Or.inl ⟨hiU, hiA⟩⟩
    choose p hp htag using fun a : ↥T => cover a.val a.property
    let ψ (a : ↥T) : ↥(Up ∪ Dn) := ⟨p a, hp a⟩
    have inj : Function.Injective ψ := by
      intro a b hab
      have he : p a = p b := congrArg Subtype.val hab
      apply Subtype.ext
      by_contra hn
      have hb := htag b
      rw [← he] at hb
      rcases htag a with h | h <;> rcases hb with hh | hh
      · exact Finset.disjoint_left.mp (sep _ (ht a.property) _ (ht b.property) hn) h.2 hh.2
      · exact Finset.disjoint_left.mp ud h.1 hh.1
      · exact Finset.disjoint_left.mp ud hh.1 h.1
      · exact unique_in _ _ a.property b.property hn _
          (hXR (Finset.mem_filter.mp h.1).1) h.2 hh.2
    have hcard : T.card ≤ (Up ∪ Dn).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective ψ inj
    exact hcard.trans ((Finset.card_union_le Up Dn).trans bud)
  have hc := peel_count c sym diag k (r + 1) S cap
  rw [hmass] at hc
  by_contra! hbad
  have hm := Nat.mul_lt_mul_of_pos_left hbad (show 0 < 2 * (r + 2) by omega)
  nlinarith only [hc, cost, hm]

private theorem fill_from_corner {I : Type*} [DecidableEq I] (g : Finset I → Bool)
    (hd : ∀ S, g S = false → (S.filter fun i => g (S.erase i) = true).card ≤ 1)
    (X U : Finset I) (hx : g X = true)
    (hu : ∀ i ∈ U, g (insert i X) = true) : g (X ∪ U) = true := by
  classical
  induction U using Finset.induction_on generalizing X with
  | empty => simpa using hx
  | @insert i U hi ih =>
    have hix := hu i (Finset.mem_insert_self i U)
    have step (k : I) (hk : k ∈ U) : g (insert k (insert i X)) = true := by
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      have hkx := hu k (Finset.mem_insert_of_mem hk)
      by_cases hiX : i ∈ X
      · simpa [Finset.insert_eq_of_mem hiX] using hkx
      by_cases hkX : k ∈ X
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hkX : k ∈ insert i X)]
        exact hix
      let S := insert k (insert i X)
      change g S = true
      cases he : g S with
      | true => rfl
      | false =>
        exfalso
        have ei : S.erase i = insert k X := by
          ext a
          simp only [S, Finset.mem_erase, Finset.mem_insert]
          grind
        have ek : S.erase k = insert i X := by
          ext a
          simp only [S, Finset.mem_erase, Finset.mem_insert]
          grind
        have hpair : ({i, k} : Finset I) ⊆ S.filter (fun a => g (S.erase a) = true) := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Finset.mem_filter.mpr ⟨by simp [S], ei ▸ hkx⟩
          · obtain rfl := Finset.mem_singleton.mp ha
            exact Finset.mem_filter.mpr ⟨by simp [S], ek ▸ hix⟩
        have hle := Finset.card_le_card hpair
        have hc : ({i, k} : Finset I).card = 2 := by simp [Ne.symm hki]
        have := hd S he
        omega
    have heq : X ∪ insert i U = insert i X ∪ U := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [heq]
    exact ih (X := insert i X) hix step

/-- Orient the cube away from the rejecting base. If each rejecting input
has at most one sensitive deletion, disjoint sensitive blocks at the base
obey the product of the two one-sided sensitivities, with no restriction
on block sizes or on either one-sided sensitivity. -/
theorem one_deletion_product {I J : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool) (k l : ℕ) (hz : g ∅ = false)
    (reject : ∀ X, g X = false →
      (Finset.univ.filter fun i => g (insert i X) = true).card +
      (X.filter fun i => g (X.erase i) = true).card ≤ k)
    (down : ∀ X, g X = false → (X.filter fun i => g (X.erase i) = true).card ≤ 1)
    (accept : ∀ X, g X = true →
      (Finset.univ.filter fun i => g (insert i X) = false).card +
      (X.filter fun i => g (X.erase i) = false).card ≤ l)
    (S : Finset J) (B : J → Finset I)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B a) (B b))
    (pos : ∀ a ∈ S, g (B a) = true) : S.card ≤ l * k := by
  classical
  have shrink (a : J) : ∃ U ⊆ B a, a ∈ S →
      g U = true ∧ ∀ i ∈ U, g (U.erase i) = false := by
    by_cases ha : a ∈ S
    · let F := (B a).powerset.filter fun X => g X = true
      have hB : B a ∈ F := Finset.mem_filter.mpr ⟨by simp, pos a ha⟩
      obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image F (fun X => X.card) ⟨B a, hB⟩
      obtain ⟨hu, hg⟩ := Finset.mem_filter.mp hU
      have hsub := Finset.mem_powerset.mp hu
      refine ⟨U, hsub, fun _ => ⟨hg, ?_⟩⟩
      intro i hi
      cases he : g (U.erase i) with
      | false => rfl
      | true =>
        have hm : U.erase i ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), he⟩
        have hle := hmin _ hm
        have hc := Finset.card_erase_add_one hi
        omega
    · exact ⟨∅, Finset.empty_subset _, fun h => (ha h).elim⟩
  choose A hAB hA using shrink
  let N (a : J) :=
    (Finset.univ.filter fun i => g (insert i (A a)) = false) \ A a
  have self (a : J) : Disjoint (N a) (A a) :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have cert (a : J) (ha : a ∈ S) (X : Finset I) (hsub : A a ⊆ X)
      (hd : Disjoint (N a) X) : g X = true := by
    have hx := (hA a ha).1
    have hh (i : I) (hi : i ∈ X) : g (insert i (A a)) = true := by
      by_cases h : i ∈ A a
      · simpa [Finset.insert_eq_of_mem h] using hx
      cases he : g (insert i (A a)) with
      | true => rfl
      | false =>
        have hn : i ∈ N a := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, h⟩
        exact (Finset.disjoint_left.mp hd hn hi).elim
    simpa only [Finset.union_eq_right.mpr hsub] using fill_from_corner g down (A a) X hx hh
  have bound (a : J) (ha : a ∈ S) : (N a ∩ S.biUnion A).card + 1 ≤ l := by
    have ⟨hx, hdel⟩ := hA a ha
    have hb := accept (A a) hx
    have heq : ((A a).filter fun i => g ((A a).erase i) = false) = A a :=
      Finset.filter_eq_self.mpr hdel
    rw [heq] at hb
    have hne : A a ≠ ∅ := by
      intro he
      rw [he, hz] at hx
      contradiction
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hle : (N a ∩ S.biUnion A).card ≤
        (Finset.univ.filter fun i => g (insert i (A a)) = false).card := by
      apply Finset.card_le_card
      intro i hi
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).1
    omega
  cases l with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨a, ha⟩ := h
      have := bound a ha
      omega
    · have he : S = ∅ := by
        by_contra hn
        exact h (Finset.nonempty_iff_ne_empty.mpr hn)
      simp [he]
  | succ r =>
    apply guarded_product g k r hz reject S A N
      (fun a ha b hb hn => (sep a ha b hb hn).mono (hAB a) (hAB b)) self cert
    calc
      (∑ a ∈ S, (N a ∩ S.biUnion A).card) ≤ ∑ _a ∈ S, r := by
        apply Finset.sum_le_sum
        intro a ha
        have := bound a ha
        omega
      _ = r * S.card := by simp [nsmul_eq_mul, Nat.mul_comm]

end GuardGraph
```
