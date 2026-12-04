```lean
namespace RMWeight

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def Flat (S : Finset G) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u - v + w ∈ S

def shift (a : G) (S : Finset G) : Finset G :=
  S.map ⟨fun x => x + a, fun _ _ h => add_right_cancel h⟩

@[simp] theorem card_shift (a : G) (S : Finset G) : (shift a S).card = S.card :=
  Finset.card_map _

theorem mem_shift {a x : G} {S : Finset G} :
    x ∈ shift a S ↔ x - a ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := Finset.mem_map.mp hx
    change y + a = x at e
    simpa [← e] using hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x - a, hx, sub_add_cancel _ _⟩

def deriv (S : Finset G) (a : G) : Finset G :=
  (S \ shift a S) ∪ (shift a S \ S)

theorem mem_deriv {x a : G} {S : Finset G} :
    x ∈ deriv S a ↔ ¬ (x ∈ S ↔ x - a ∈ S) := by
  simp only [deriv, Finset.mem_union, Finset.mem_sdiff, mem_shift]
  tauto

theorem split_card (S F : Finset G) :
    (S \ F).card + (S ∩ F).card = S.card := by
  have hd : Disjoint (S \ F) (S ∩ F) := Finset.disjoint_left.mpr
    fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  by_cases hx : x ∈ F <;> simp [hx]

theorem deriv_card (S : Finset G) (a : G) :
    (deriv S a).card = 2 * (S ∩ deriv S a).card := by
  let T := shift a S
  have hd : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr
    fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  have hc : (deriv S a).card = (S \ T).card + (T \ S).card :=
    Finset.card_union_of_disjoint hd
  have eqi : S ∩ deriv S a = S \ T := by
    ext x
    change x ∈ S ∩ ((S \ T) ∪ (T \ S)) ↔ x ∈ S \ T
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have h₁ := split_card S T
  have h₂ := split_card T S
  rw [Finset.inter_comm T S] at h₂
  have hT : T.card = S.card := card_shift a S
  rw [eqi]
  omega

theorem deriv_le (S : Finset G) (a : G) : (deriv S a).card ≤ 2 * S.card := by
  have := split_card S (deriv S a)
  rw [deriv_card]
  omega

theorem flat_gap (F H : Finset G) (fF : Flat F) (fH : Flat H)
    (size : H.card = F.card) (close : 2 * (H \ F).card < F.card) :
    H = F := by
  by_contra ne
  have outside : ¬ H ⊆ F := fun sub =>
    ne (Finset.eq_of_subset_of_card_le sub size.ge)
  obtain ⟨y, hy, hyF⟩ := Finset.not_subset.mp outside
  have hsplit := split_card H F
  have hpos : 0 < (H ∩ F).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hxH, hxF⟩ := Finset.mem_inter.mp hx
  have sub : shift (y - x) (H ∩ F) ⊆ H \ F := by
    intro k hk
    obtain ⟨u, hu, e⟩ := Finset.mem_map.mp hk
    change u + (y - x) = k at e
    obtain ⟨huH, huF⟩ := Finset.mem_inter.mp hu
    apply Finset.mem_sdiff.mpr
    constructor
    · convert fH u huH x hxH y hy using 1 <;> rw [← e] <;> abel
    · intro hkF
      have bad := fF k hkF u huF x hxF
      apply hyF
      convert bad using 1 <;> rw [← e] <;> abel
  have h := Finset.card_le_card sub
  rw [card_shift] at h
  omega

theorem outside_deriv (S F : Finset G) (a : G)
    (stable : ∀ x, x ∈ F ↔ x - a ∈ F) :
    deriv S a \ F = deriv (S \ F) a := by
  ext x
  simp only [Finset.mem_sdiff, mem_deriv]
  have h := stable x
  tauto

theorem gap_step (S : Finset G) (m : ℕ) (small : 2*S.card < 3*m)
    (nonempty : S.Nonempty) (proper : ∃ x, x ∉ S)
    (lower : ∀ b, deriv S b = ∅ ∨ ((deriv S b).card = 2*m ∧ Flat (deriv S b))) :
    S.card = m ∧ Flat S := by
  classical
  obtain ⟨p, hp⟩ := nonempty
  obtain ⟨t, ht⟩ := proper
  let F := deriv S (t - p)
  have htF : t ∈ F := mem_deriv.mpr (by
    intro e
    exact ht (e.mpr (by convert hp using 1 <;> abel)))
  obtain ⟨size, fF⟩ : F.card = 2*m ∧ Flat F := (lower (t-p)).resolve_left
    (Finset.nonempty_iff_ne_empty.mp ⟨t, htF⟩)
  have half : F.card = 2*(S ∩ F).card := deriv_card S (t-p)
  have split := split_card S F
  have stable (u v : G) (hu : u ∈ F) (hv : v ∈ F) (x : G) :
      x ∈ F ↔ x - (u-v) ∈ F := by
    constructor
    · intro hx
      convert fF x hx u hu v hv using 1 <;> abel
    · intro hx
      convert fF _ hx v hv u hu using 1 <;> abel
  have dich (u v : G) (hu : u ∈ F) (hv : v ∈ F) :
      deriv S (u-v) = ∅ ∨ deriv S (u-v) = F := by
    rcases lower (u-v) with e | ⟨sz, fl⟩
    · exact Or.inl e
    · apply Or.inr
      apply flat_gap F _ fF fl (sz.trans size.symm)
      rw [outside_deriv S F _ (stable u v hu hv)]
      have := deriv_le (S \ F) (u-v)
      omega
  have sub : S ⊆ F := by
    intro x hx
    by_contra hxF
    have incl : shift (x-t) F ⊆ S \ F := by
      intro k hk
      obtain ⟨u, hu, e⟩ := Finset.mem_map.mp hk
      change u + (x-t) = k at e
      have ek : k - (u-t) = x := by rw [← e]; abel
      have hkF : k ∉ F := fun hkF => hxF (ek ▸ (stable u t hu htF k).mp hkF)
      have hd : k ∉ deriv S (u-t) := by
        rcases dich u t hu htF with h | h <;> simp [h, hkF]
      have eq := Classical.not_not.mp (mt mem_deriv.mpr hd)
      exact Finset.mem_sdiff.mpr ⟨eq.mpr (ek ▸ hx), hkF⟩
    have := Finset.card_le_card incl
    rw [card_shift] at this
    omega
  have inter : S ∩ F = S := Finset.inter_eq_left.mpr sub
  rw [inter] at half
  refine ⟨by omega, ?_⟩
  intro u hu v hv w hw
  have no : u ∉ deriv S (u-v) := by
    rw [mem_deriv]
    simp [hu, hv]
  have empty := (dich u v (sub hu) (sub hv)).resolve_right
    (fun e => no (e ▸ sub hu))
  let k := u-v+w
  have nk : k ∉ deriv S (u-v) := by simp [empty]
  have eq := Classical.not_not.mp (mt mem_deriv.mpr nk)
  apply eq.mpr
  convert hw using 1 <;> dsimp [k] <;> abel

def DegreeLE [Fintype G] : ℕ → Finset G → Prop
  | 0, S => S = ∅ ∨ S = Finset.univ
  | d+1, S => ∀ a, DegreeLE d (deriv S a)

theorem minimum_or_gap [Fintype G] (d m : ℕ) (S : Finset G)
    (ambient : Fintype.card G = 2^d * m)
    (degree : DegreeLE d S) (small : 2*S.card < 3*m) :
    S = ∅ ∨ (S.card = m ∧ Flat S) := by
  classical
  induction d generalizing S m with
  | zero =>
    rcases degree with h | h
    · exact Or.inl h
    · subst S
      exact Or.inr ⟨by simpa using ambient, fun _ _ _ _ _ _ => Finset.mem_univ _⟩
  | succ d ih =>
    by_cases h : S = ∅
    · exact Or.inl h
    apply Or.inr
    have am : Fintype.card G = 2^d * (2*m) := by
      rw [ambient, pow_succ, Nat.mul_assoc]
    have big : 2*m ≤ Fintype.card G := by
      rw [am]
      have powpos : 0 < (2:ℕ)^d := by positivity
      exact Nat.le_mul_of_pos_left _ powpos
    have proper : ∃ x, x ∉ S := by
      by_contra! all
      have eq : S = Finset.univ := Finset.eq_univ_of_forall all
      rw [eq, Finset.card_univ] at small
      omega
    apply gap_step S m small (Finset.nonempty_iff_ne_empty.mpr h) proper
    intro b
    apply ih (2*m) (deriv S b) am (degree b)
    have := deriv_le S b
    omega

end RMWeight
```
