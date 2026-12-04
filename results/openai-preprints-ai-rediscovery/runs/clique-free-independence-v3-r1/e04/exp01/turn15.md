```lean
namespace BookRoot

def Independent {V : Type} (G : SimpleGraph V) (J : Finset V) : Prop :=
  ∀ y ∈ J, ∀ z ∈ J, ¬ G.Adj y z

noncomputable def states {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (Independent G)

noncomputable def privates {V : Type} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => G.Adj x y ∧ ∀ z ∈ I, G.Adj y z → z = x)

theorem mem_states {V : Type} [Fintype V] (G : SimpleGraph V) (I : Finset V) :
    I ∈ states G ↔ Independent G I := by classical simp [states]

theorem mem_privates {V : Type} [Fintype V] (G : SimpleGraph V) (I : Finset V)
    (x y : V) : y ∈ privates G I x ↔ G.Adj x y ∧ ∀ z ∈ I, G.Adj y z → z = x := by
  classical simp [privates]

theorem root_replacements {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (S : Finset (Finset V)) (Q : Finset V → Finset V)
    (hS : ∀ I ∈ S, I ∈ states G ∧ x ∈ I)
    (hQ : ∀ I ∈ S, Q I ⊆ privates G I x ∧ Independent G (Q I)) :
    ∑ I ∈ S, 2^(Q I).card ≤ (states G).card := by
  classical
  let N := Finset.univ.filter (G.Adj x)
  let domain := S.sigma (fun I => (Q I).powerset)
  let f (p : Sigma (fun _ : Finset V => Finset V)) := p.1.erase x ∪ p.2
  let g (J : Finset V) : Sigma (fun _ : Finset V => Finset V) :=
    ⟨insert x (J \ N), J ∩ N⟩
  have inv : ∀ p ∈ domain, g (f p) = p := by
    rintro ⟨I,K⟩ hp
    obtain ⟨hi,hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hI,hx⟩ := hS I hi
    have ind := (mem_states G I).mp hI
    have hkn : K ⊆ N := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((mem_privates G I x y).mp ((hQ I hi).1 (Finset.mem_powerset.mp hk hy))).1⟩
    have hin : ∀ y ∈ I, y ∉ N := fun y hy hn =>
      ind x hx y hy (Finset.mem_filter.mp hn).2
    have he : (I.erase x ∪ K) \ N = I.erase x := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
      grind
    have hi' : (I.erase x ∪ K) ∩ N = K := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
      grind
    change (⟨insert x ((I.erase x ∪ K) \ N), (I.erase x ∪ K) ∩ N⟩ :
      Sigma (fun _ : Finset V => Finset V)) = ⟨I,K⟩
    rw [he, hi', Finset.insert_erase hx]
  have sub : domain.image f ⊆ states G := by
    intro J hj
    obtain ⟨⟨I,K⟩,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hk⟩ := Finset.mem_sigma.mp hp
    have hind := (mem_states G I).mp (hS I hi).1
    have hfree (y : V) (hy : y ∈ K) : ∀ z ∈ I, G.Adj y z → z = x :=
      ((mem_privates G I x y).mp ((hQ I hi).1 (Finset.mem_powerset.mp hk hy))).2
    apply (mem_states G _).mpr
    change Independent G (I.erase x ∪ K)
    intro y hy z hz
    rcases Finset.mem_union.mp hy with hy | hy <;>
      rcases Finset.mem_union.mp hz with hz | hz
    · exact hind y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2
    · exact fun h => (Finset.mem_erase.mp hy).1
        (hfree z hz y (Finset.mem_erase.mp hy).2 h.symm)
    · exact fun h => (Finset.mem_erase.mp hz).1
        (hfree y hy z (Finset.mem_erase.mp hz).2 h)
    · exact (hQ I hi).2 y (Finset.mem_powerset.mp hk hy) z (Finset.mem_powerset.mp hk hz)
  calc
    _ = domain.card := by simp [domain, Finset.card_sigma]
    _ = (domain.image f).card := by
      symm
      apply Finset.card_image_of_injOn
      intro p hp q hq he
      exact (inv p hp).symm.trans ((congrArg g he).trans (inv q hq))
    _ ≤ _ := Finset.card_le_card sub

theorem private_tail {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (S : Finset (Finset V)) (m : ℕ)
    (hS : ∀ I ∈ S, I ∈ states G ∧ x ∈ I)
    (hQ : ∀ I ∈ S, ∃ Q ⊆ privates G I x, Independent G Q ∧ m ≤ Q.card) :
    S.card * 2^m ≤ (states G).card := by
  classical
  have chooseQ : ∀ I : Finset V, ∃ Q : Finset V, I ∈ S →
      Q ⊆ privates G I x ∧ Independent G Q ∧ m ≤ Q.card := by
    intro I
    by_cases h : I ∈ S
    · obtain ⟨Q,h1,h2,h3⟩ := hQ I h
      exact ⟨Q,fun _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨∅,fun hi => (h hi).elim⟩
  choose Q h using chooseQ
  calc
    _ = ∑ _I ∈ S, 2^m := by simp
    _ ≤ ∑ I ∈ S, 2^(Q I).card := Finset.sum_le_sum fun I hi =>
      Nat.pow_le_pow_right (by decide) (h I hi).2.2
    _ ≤ _ := root_replacements G x S Q hS (fun I hi => ⟨(h I hi).1,(h I hi).2.1⟩)

end BookRoot
```
