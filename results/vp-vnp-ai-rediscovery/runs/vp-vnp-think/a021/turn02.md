```lean
open Function in
theorem fold_witness_orbits_char_two {V : Type} {r q s k : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : Computes p s)
    (σ : Fin r → Fin r) (hperiod : ∀ i, (σ^[2 ^ k]) i = i)
    (hsym : rename (Sum.map (id : V → V) σ) p = p)
    (ρ : Fin r → Fin q) (honto : Function.Surjective ρ)
    (horbit : ∀ i j, ρ i = ρ j ↔ ∃ m : ℕ, (σ^[m]) i = j) :
    let p' := rename (Sum.map (id : V → V) ρ) p
    Computes p' s ∧ p'.totalDegree ≤ p.totalDegree ∧
      (∑ e : Fin r → Bool, plugBits e p) = ∑ b : Fin q → Bool, plugBits b p' := by
  classical
  refine ⟨computes_rename _ hp, MvPolynomial.totalDegree_rename_le _ _, ?_⟩
  have evRename {t : ℕ} (a : Fin r → Fin t) (b : Fin t → Bool)
      (z : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      plugBits b (rename (Sum.map (id : V → V) a) z) = plugBits (b ∘ a) z := by
    unfold plugBits
    induction z using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      simp only [map_mul, hf]
      cases i <;> simp [Sum.map, Function.comp_def]
  have invIter {A B : Type} (u : A → A) (f : A → B) (hf : ∀ x, f (u x) = f x) :
      ∀ (m : ℕ) (x : A), f ((u^[m]) x) = f x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      exact (ih (u x)).trans (hf x)
  let E := Fin r → Bool
  let τ : E → E := fun e => e ∘ σ
  let w : E → MvPolynomial V (ZMod 2) := fun e => plugBits e p
  have hw (e : E) : w (τ e) = w e := by
    change plugBits (e ∘ σ) p = plugBits e p
    rw [← evRename σ e p, hsym]
  have hiter : ∀ (m : ℕ) (e : E) (i : Fin r), ((τ^[m]) e) i = e ((σ^[m]) i) := by
    intro m
    induction m with
    | zero => intro e i; rfl
    | succ m ih =>
      intro e i
      calc
        _ = ((τ^[m]) (τ e)) i := rfl
        _ = (τ e) ((σ^[m]) i) := ih _ _
        _ = e ((σ^[m + 1]) i) := by simp only [τ, Function.comp_apply, iterate_succ_apply']
  have hτ (e : E) : (τ^[2 ^ k]) e = e := by
    funext i
    rw [hiter, hperiod]
  have halve (u : E → E) (hu : ∀ e, w (u e) = w e) :
      (∑ e : E, if u (u e) = e then w e else 0) =
        ∑ e : E, if u e = e then w e else 0 := by
    let bad : E → Prop := fun e => u (u e) = e ∧ u e ≠ e
    let term : E → MvPolynomial V (ZMod 2) := fun e => if bad e then w e else 0
    let flip : E → E := fun e => if bad e then u e else e
    have next (e : E) (h : bad e) : bad (u e) :=
      ⟨congrArg u h.1, fun he => h.2 (he.symm.trans h.1)⟩
    have cancel : ∑ e : E, term e = 0 := by
      apply Finset.sum_ninvolution flip
      · intro e
        by_cases h : bad e
        · simp only [term, flip, if_pos h, if_pos (next e h), hu, CharTwo.add_self_eq_zero]
        · simp [term, flip, h]
      · intro e
        by_cases h : bad e
        · have hn : flip e ≠ e := by simpa only [flip, if_pos h] using h.2
          simp [hn]
        · have hz : term e = 0 := if_neg h
          simp [hz]
      · simp
      · intro e
        by_cases h : bad e
        · simp only [flip, if_pos h, if_pos (next e h), h.1]
        · simp [flip, h]
    calc
      _ = ∑ e : E, ((if u e = e then w e else 0) + term e) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : u e = e
        · simp [term, bad, h]
        · by_cases hh : u (u e) = e <;> simp [term, bad, h, hh]
      _ = _ := by rw [Finset.sum_add_distrib, cancel, add_zero]
  have cut : ∀ j : ℕ, (∑ e : E, if (τ^[2 ^ j]) e = e then w e else 0) =
      ∑ e : E, if τ e = e then w e else 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simpa only [pow_succ, mul_two, iterate_add_apply] using
        (halve (τ^[2 ^ j]) (invIter τ w hw (2 ^ j))).trans ih
  let β : (Fin q → Bool) → E := fun b => b ∘ ρ
  have hβ : Function.Injective β := by
    intro a b hab
    funext j
    obtain ⟨i, rfl⟩ := honto j
    exact congrFun hab i
  have fixed (e : E) : τ e = e ↔ ∃ b : Fin q → Bool, β b = e := by
    constructor
    · intro he
      let rep : Fin q → Fin r := fun j => Classical.choose (honto j)
      have hr (j : Fin q) : ρ (rep j) = j := Classical.choose_spec (honto j)
      refine ⟨fun j => e (rep j), ?_⟩
      funext i
      obtain ⟨m, hm⟩ := (horbit i (rep (ρ i))).mp (hr _).symm
      exact (congrArg e hm).symm.trans (invIter σ e (fun x => congrFun he x) m i)
    · rintro ⟨b, rfl⟩
      funext i
      change b (ρ (σ i)) = b (ρ i)
      exact congrArg b ((horbit i (σ i)).mpr ⟨1, by simp⟩).symm
  have hfilter : Finset.univ.filter (fun e : E => τ e = e) =
      (Finset.univ : Finset (Fin q → Bool)).image β := by
    ext e
    simpa only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] using fixed e
  calc
    _ = ∑ e : E, if τ e = e then w e else 0 := by simpa [hτ, w] using cut k
    _ = ∑ e ∈ Finset.univ.filter (fun e : E => τ e = e), w e := by rw [Finset.sum_filter]
    _ = ∑ b : Fin q → Bool, w (β b) := by
      rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hβ h)]
    _ = _ := Finset.sum_congr rfl fun b _ => (evRename ρ b p).symm
```
