```lean
namespace Carry

def pack : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 2 * pack cs

-- A state k : Fin d represents the positive carry k.val + 1.
def Run {d : ℕ} : Fin d → List ℕ → List (Fin d) → Fin d → Prop
  | a, [], [], b => a = b
  | a, c :: cs, k :: ks, b =>
      a.val + 1 + c = 2 * (k.val + 1) ∧ Run k cs ks b
  | _, _, _, _ => False

theorem split_step {d c : ℕ} (a b : Fin d) (cs : List ℕ) (hc : c ≤ d) :
    a.val + 1 + pack (c :: cs) = 2 ^ (cs.length + 1) * (b.val + 1) ↔
      ∃ k : Fin d, a.val + 1 + c = 2 * (k.val + 1) ∧
        k.val + 1 + pack cs = 2 ^ cs.length * (b.val + 1) := by
  rw [pack, pow_succ', Nat.mul_assoc]
  constructor
  · intro h
    have ha := a.isLt
    have hpos : 0 < (a.val + 1 + c) / 2 := by omega
    refine ⟨⟨(a.val + 1 + c) / 2 - 1, by omega⟩, ?_, ?_⟩ <;>
      dsimp <;> omega
  · rintro ⟨k, hk, ht⟩
    omega

theorem run_endpoint {d : ℕ} (cs : List ℕ) (hc : ∀ c ∈ cs, c ≤ d)
    (a b : Fin d) :
    (∃ ks, Run a cs ks b) ↔ a.val + 1 + pack cs = 2 ^ cs.length * (b.val + 1) := by
  induction cs generalizing a with
  | nil =>
    simp only [pack, List.length_nil, pow_zero, one_mul, Nat.add_zero]
    constructor
    · rintro ⟨ks, h⟩
      cases ks with
      | nil =>
        change a = b at h
        rw [h]
      | cons k ks => exact False.elim h
    · intro h
      exact ⟨[], Fin.ext (by omega)⟩
  | cons c cs ih =>
    rw [List.length_cons, split_step a b cs (hc c (by simp))]
    have hcs : ∀ t ∈ cs, t ≤ d := fun t ht => hc t (List.mem_cons_of_mem _ ht)
    constructor
    · rintro ⟨ks, h⟩
      cases ks with
      | nil => exact False.elim h
      | cons k ks => exact ⟨k, h.1, (ih hcs k).mp ⟨ks, h.2⟩⟩
    · rintro ⟨k, hk, ht⟩
      obtain ⟨ks, hks⟩ := (ih hcs k).mpr ht
      exact ⟨k :: ks, hk, hks⟩

theorem run_unique {d : ℕ} {a b : Fin d} {cs : List ℕ} {ks ls : List (Fin d)}
    (hk : Run a cs ks b) (hl : Run a cs ls b) : ks = ls := by
  induction cs generalizing a ks ls with
  | nil =>
    cases ks <;> cases ls <;> simp_all [Run]
  | cons c cs ih =>
    cases ks with
    | nil => exact False.elim hk
    | cons k ks =>
      cases ls with
      | nil => exact False.elim hl
      | cons l ls =>
        have h₁ := hk.1
        have h₂ := hl.1
        have he : k = l := Fin.ext (by omega)
        subst l
        exact congrArg (List.cons k) (ih hk.2 hl.2)

theorem run_digit_sum {d : ℕ} {a b : Fin d} {cs : List ℕ} {ks : List (Fin d)}
    (h : Run a cs ks b) :
    cs.sum + (a.val + 1) = (ks.map Fin.val).sum + cs.length + (b.val + 1) := by
  induction cs generalizing a ks with
  | nil =>
    cases ks with
    | nil =>
      change a = b at h
      simp [h]
    | cons k ks => exact False.elim h
  | cons c cs ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      have ht := ih h.2
      have hh := h.1
      simp only [List.sum_cons, List.map_cons, List.length_cons]
      omega

theorem pack_bound {d : ℕ} (cs : List ℕ) (hc : ∀ c ∈ cs, c ≤ d) :
    pack cs + d ≤ 2 ^ cs.length * d := by
  induction cs with
  | nil => simp [pack]
  | cons c cs ih =>
    have hh := hc c (by simp)
    have ht := ih (fun t he => hc t (List.mem_cons_of_mem _ he))
    rw [pack, List.length_cons, pow_succ', Nat.mul_assoc]
    omega

end Carry
```
