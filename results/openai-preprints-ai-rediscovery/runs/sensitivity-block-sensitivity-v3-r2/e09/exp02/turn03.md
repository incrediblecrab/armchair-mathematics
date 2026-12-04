```lean
namespace PairPacket39

def input (m : ℕ) (i : Fin 39) : Bool := m.testBit i.val

def toggle (x : Fin 39 → Bool) (i j : Fin 39) : Bool :=
  if j = i then !(x j) else x j

-- A packet code is (# half pairs) + 5 * (# full pairs).
def pairCode (x : Fin 39 → Bool) (p : Fin 3) (j : Fin 4) : ℕ :=
  match x ⟨8*p.val + 2*j.val, by omega⟩,
        x ⟨8*p.val + 2*j.val + 1, by omega⟩ with
  | true, true => 5
  | false, false => 0
  | _, _ => 1

def packet (x : Fin 39 → Bool) (p : Fin 3) : ℕ :=
  pairCode x p 0 + pairCode x p 1 + pairCode x p 2 + pairCode x p 3

abbrev Same (x y : Fin 39 → Bool) : Prop :=
  (∀ p : Fin 3, packet x p = packet y p) ∧
  (∀ j : Fin 15, x ⟨24+j.val, by omega⟩ = y ⟨24+j.val, by omega⟩)

theorem at_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivityAt f x ≤ sensitivity f := by
  unfold sensitivity
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem six (f : (Fin 39 → Bool) → Bool) (x : Fin 39 → Bool)
    (g : Fin 6 → Fin 39) (hg : Function.Injective g)
    (h : ∀ j, f (toggle x (g j)) ≠ f x) : 6 ≤ sensitivity f := by
  classical
  let D := Finset.univ.filter fun i : Fin 39 => f (flip x {i}) ≠ f x
  have he (j : Fin 6) : flip x {g j} = toggle x (g j) := by
    funext l
    simp [flip, toggle]
  let F : Fin 6 → ↥D := fun j => ⟨g j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [he j]; exact h j⟩⟩
  have hF : Function.Injective F := by
    intro a b hab
    exact hg (congrArg Subtype.val hab)
  apply le_trans _ (at_le f x)
  simpa only [sensitivityAt, D, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective F hF

def pin : Fin 7 → ℕ := ![0x03, 0x0c, 0x0300, 0x0c00, 0x030000, 0x0c0000, 0]

def halves : ℕ → ℕ
  | 0 => 0
  | 1 => 0x01
  | 2 => 0x05
  | 3 => 0x0105
  | 4 => 0x0505
  | 5 => 0x010505
  | _ => 0x050505

def mask (t : Fin 7) (k : ℕ) := pin t ||| halves k

-- Two bits of the target pair, then four bits of the last two pairs.
def dir (k j : Fin 6) : Fin 39 :=
  ⟨8 * (k.val / 2) + (if j.val < 2 then 2*(k.val % 2) + j.val else 2+j.val),
    by split <;> omega⟩

theorem dirs_inj : ∀ k a b : Fin 6, dir k a = dir k b → a = b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps : ∀ (t : Fin 7) (k : Fin 6),
    mask t k.val = mask t (k.val+1) ∨
    ∀ j : Fin 6, Same (toggle (input (mask t k.val)) (dir k j))
      (input (mask t (k.val+1))) := by
  decide +kernel

def lastDir : Fin 6 → Fin 39 := ![1, 3, 9, 11, 17, 19]

theorem last_inj : ∀ a b : Fin 6, lastDir a = lastDir b → a = b := by decide +kernel

set_option maxRecDepth 100000 in
theorem ends : ∀ (t : Fin 6) (j : Fin 39),
    toggle (input (mask 6 6)) (lastDir t) j = input (mask t.castSucc 6) j := by
  decide +kernel

theorem sensitivity_ge_six (f : (Fin 39 → Bool) → Bool)
    (hinv : ∀ x y, Same x y → f x = f y)
    (hpins : ∀ t : Fin 6, f (input (pin t.castSucc)) ≠ f (input 0)) :
    6 ≤ sensitivity f := by
  by_contra! hsmall
  have hchain (t : Fin 7) (k : ℕ) (hk : k ≤ 6) :
      f (input (mask t k)) = f (input (pin t)) := by
    induction k with
    | zero => simp [mask, halves]
    | succ k ih =>
      have hk' : k < 6 := by omega
      let l : Fin 6 := ⟨k, hk'⟩
      rcases steps t l with he | hd
      · exact (congrArg (fun m => f (input m)) he).symm.trans (ih (by omega))
      · have he : f (input (mask t l.val)) = f (input (mask t (l.val+1))) := by
          by_contra hn
          have hb := six f (input (mask t l.val)) (dir l) (dirs_inj l) (by
            intro j
            rw [hinv _ _ (hd j)]
            exact Ne.symm hn)
          omega
        exact he.symm.trans (ih (by omega))
  have hz : f (input (mask 6 6)) = f (input 0) := hchain 6 6 le_rfl
  have hb := six f (input (mask 6 6)) lastDir last_inj (by
    intro t
    rw [funext (ends t), hchain t.castSucc 6 le_rfl, hz]
    exact hpins t)
  omega

end PairPacket39
```
