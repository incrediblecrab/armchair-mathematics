```lean
namespace FractionalSeed

def HasPack {I : Type} (f : (I → Bool) → Bool) (t : ℕ) : Prop :=
  ∃ e : Fin t → I → Bool,
    (∀ j, f (e j) = true) ∧
    ∀ j k i, e j i = true → e k i = true → j = k

def comp {I K : Type} (g : (I → Bool) → Bool) (f : (K → Bool) → Bool)
    (x : I × K → Bool) : Bool := g (fun i => f (fun k => x (i,k)))

theorem pack_le {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (h0 : f (fun _ => false) = false) {t : ℕ} (ht : HasPack f t) :
    t ≤ blockSensitivity f := by
  classical
  obtain ⟨e, he, hu⟩ := ht
  let B (j : Fin t) := Finset.univ.filter fun i => e j i = true
  have hb (j : Fin t) (i : I) : i ∈ B j ↔ e j i = true := by simp [B]
  have hflip (j : Fin t) : flip (fun _ : I => false) (B j) = e j := by
    funext i
    cases h : e j i <;> simp [flip, hb, h]
  have hne (j : Fin t) : (B j).Nonempty := by
    by_contra hn
    have hz : e j = fun _ => false := by
      funext i
      cases hi : e j i with
      | false => rfl
      | true => exact (hn ⟨i, (hb j i).2 hi⟩).elim
    have hj := he j
    rw [hz, h0] at hj
    cases hj
  have inj : Function.Injective B := by
    intro j k h
    obtain ⟨i,hi⟩ := hne j
    exact hu j k i ((hb j i).mp hi) ((hb k i).mp (h ▸ hi))
  let S := Finset.univ.image B
  have hdis : ∀ A ∈ S, ∀ C ∈ S, A ≠ C → Disjoint A C := by
    intro A hA C hC hAC
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hC
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hAC (congrArg B (hu j k i ((hb j i).mp hi) ((hb k i).mp hj)))
  have hs : ∀ A ∈ S, A.Nonempty ∧ f (flip (fun _ => false) A) ≠ f (fun _ => false) := by
    intro A hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hne j, by rw [hflip, he, h0]; decide⟩
  have hc : S.card = t := by simp [S, Finset.card_image_of_injective _ inj]
  calc
    t = S.card := hc.symm
    _ ≤ blockSensitivityAt f (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.le_sup_of_le (Finset.mem_univ S)
      split_ifs with h
      · exact le_rfl
      · exact (h ⟨hdis, hs⟩).elim
    _ ≤ blockSensitivity f := Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ _)

theorem pack_step {I K : Type} {g : (I → Bool) → Bool} {f : (K → Bool) → Bool}
    {b q d t : ℕ} (mask : Fin b → I → Bool) (slot : I → Fin b → Fin q)
    (hg : ∀ j, g (mask j) = true)
    (hslot : ∀ i j k, mask j i = true → mask k i = true → slot i j = slot i k → j = k)
    (h0 : f (fun _ => false) = false) (ht : HasPack f t) (cap : d*q ≤ t) :
    HasPack (comp g f) (b*d) := by
  classical
  obtain ⟨e, he, hu⟩ := ht
  let enc : (Fin d × Fin q) ≃ Fin (d*q) := Fintype.equivOfCardEq (by simp)
  let idx (u : Fin d × Fin q) : Fin t := ⟨(enc u).val, lt_of_lt_of_le (enc u).isLt cap⟩
  have hinj : Function.Injective idx := by
    intro u v h
    apply enc.injective
    apply Fin.ext
    exact congrArg (fun z : Fin t => z.val) h
  let out : Fin (b*d) ≃ (Fin b × Fin d) := Fintype.equivOfCardEq (by simp)
  let z (u : Fin (b*d)) (ik : I × K) :=
    if mask (out u).1 ik.1 = true then e (idx ((out u).2, slot ik.1 (out u).1)) ik.2
    else false
  refine ⟨z, ?_, ?_⟩
  · intro u
    have hr : (fun i => f (fun k => z u (i,k))) = mask (out u).1 := by
      funext i
      cases hm : mask (out u).1 i <;> simp [z, hm, h0, he]
    exact (congrArg g hr).trans (hg _)
  · intro u v ik h₁ h₂
    obtain ⟨i,k⟩ := ik
    have decode (w : Fin (b*d)) (h : z w (i,k) = true) :
        mask (out w).1 i = true ∧ e (idx ((out w).2, slot i (out w).1)) k = true := by
      by_cases hw : mask (out w).1 i = true
      · exact ⟨hw, by simpa [z, hw] using h⟩
      · simp [z, hw] at h
    obtain ⟨mu, eu⟩ := decode u h₁
    obtain ⟨mv, ev⟩ := decode v h₂
    have huv := hinj (hu _ _ k eu ev)
    exact out.injective (Prod.ext (hslot i _ _ mu mv (congrArg Prod.snd huv))
      (congrArg Prod.fst huv))

theorem step_credit {b q : ℕ} (hq : 0 < q) (hb : q < b) (t : ℕ) :
    b*t + q*(b*q) ≤ q*(b*(t/q)) + b*(b*q) := by
  have hdiv := Nat.mod_add_div t q
  have hmod := Nat.mod_lt t hq
  have h₁ := Nat.mul_le_mul_left b (show t ≤ q*(t/q) + q by omega)
  have h₂ := Nat.mul_le_mul_right (b*q) (Nat.succ_le_of_lt hb)
  nlinarith only [h₁, h₂]

end FractionalSeed
```
