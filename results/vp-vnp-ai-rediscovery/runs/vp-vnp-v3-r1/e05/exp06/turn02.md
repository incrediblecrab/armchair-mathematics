```lean
namespace OctClause

abbrev Bits := Bool × Bool
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool
abbrev Sel (n m : ℕ) := (Fin n → Bits) × (Fin m → Bits)

def bit : Bool → ℕ
  | false => 0
  | true => 1

def variableDigit (p : Bits) := bit p.1 + bit p.2
def choice (b : Bool) : Bits := (b, !b)
def slack (p : Bits) := bit p.1 + 2 * bit p.2

theorem variable_bound (p : Bits) : variableDigit p < 8 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem variable_exact (p : Bits) : variableDigit p = 1 ↔ p = choice p.1 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem choice_digit (b : Bool) : variableDigit (choice b) = 1 := by
  cases b <;> decide

theorem slack_bound (p : Bits) : slack p ≤ 3 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

def hit {n : ℕ} (v : Fin n → Bits) (l : Fin n × Bool) :=
  bit (if l.2 then (v l.1).1 else (v l.1).2)

def hits {n : ℕ} (c : Fin 3 → Fin n × Bool) (v : Fin n → Bits) :=
  hit v (c 0) + hit v (c 1) + hit v (c 2)

theorem hits_le {n : ℕ} (c : Fin 3 → Fin n × Bool) (v : Fin n → Bits) :
    hits c v ≤ 3 := by
  have hh (l : Fin n × Bool) : hit v l ≤ 1 := by
    unfold hit
    cases (if l.2 then (v l.1).1 else (v l.1).2) <;> decide
  unfold hits
  have := hh (c 0)
  have := hh (c 1)
  have := hh (c 2)
  omega

def completion : ℕ → Bits
  | 1 => (true, true)
  | 2 => (false, true)
  | _ => (true, false)

theorem clause_exact (h : ℕ) (hh : h ≤ 3) (p : Bits) :
    h + slack p = 4 ↔ 0 < h ∧ p = completion h := by
  obtain ⟨a,b⟩ := p
  interval_cases h <;> cases a <;> cases b <;> decide

def pack : {n : ℕ} → (Fin n → ℕ) → ℕ → ℕ
  | 0, _, z => z
  | n+1, a, z => a 0 + 8 * pack (fun i : Fin n => a i.succ) z

theorem pack_inj {n : ℕ} : ∀ (a b : Fin n → ℕ) (u v : ℕ),
    (∀ i, a i < 8) → (∀ i, b i < 8) →
    pack a u = pack b v → a = b ∧ u = v := by
  induction n with
  | zero =>
    intro a b u v _ _ h
    exact ⟨funext (fun i => Fin.elim0 i), h⟩
  | succ n ih =>
    intro a b u v ha hb h
    let x := pack (fun i : Fin n => a i.succ) u
    let y := pack (fun i : Fin n => b i.succ) v
    change a 0 + 8*x = b 0 + 8*y at h
    have ha0 := ha 0
    have hb0 := hb 0
    have ht : x = y := by rcases lt_trichotomy x y with h'|h'|h' <;> omega
    have h0 : a 0 = b 0 := by omega
    obtain ⟨hs,hu⟩ := ih _ _ u v (fun i => ha i.succ) (fun i => hb i.succ) ht
    exact ⟨funext (Fin.cases h0 (fun i => congrFun hs i)), hu⟩

def exponent {n m : ℕ} (C : Formula n m) (s : Sel n m) :=
  pack (fun i => variableDigit (s.1 i)) (pack (fun j => hits (C j) s.1 + slack (s.2 j)) 0)

def target (n m : ℕ) := pack (fun _ : Fin n => 1) (pack (fun _ : Fin m => 4) 0)

def good {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) :=
  ∀ j, 0 < hits (C j) (fun i => choice (a i))

def read {n m : ℕ} (s : Sel n m) : Fin n → Bool := fun i => (s.1 i).1

def fill {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) : Sel n m :=
  (fun i => choice (a i), fun j => completion (hits (C j) (fun i => choice (a i))))

theorem fill_eq {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) (ha : good C a) :
    exponent C (fill C a) = target n m := by
  have hv : (fun i => variableDigit (choice (a i))) = (fun _ : Fin n => 1) :=
    funext fun i => choice_digit (a i)
  have hc : (fun j => hits (C j) (fun i => choice (a i)) +
      slack (completion (hits (C j) (fun i => choice (a i))))) = (fun _ : Fin m => 4) :=
    funext fun j => (clause_exact _ (hits_le _ _) _).2 ⟨ha j,rfl⟩
  unfold exponent target fill
  simp only [hv,hc]

theorem decode {n m : ℕ} (C : Formula n m) (s : Sel n m)
    (h : exponent C s = target n m) : good C (read s) ∧ s = fill C (read s) := by
  obtain ⟨hv,hc⟩ := pack_inj (fun i => variableDigit (s.1 i)) (fun _ => 1) _ _
    (fun i => variable_bound (s.1 i)) (fun _ => by decide) h
  have hb (j : Fin m) : hits (C j) s.1 + slack (s.2 j) < 8 := by
    have := hits_le (C j) s.1
    have := slack_bound (s.2 j)
    omega
  obtain ⟨hd,_⟩ := pack_inj _ (fun _ => 4) 0 0 hb (fun _ => by decide) hc
  have hvar : s.1 = fun i => choice (read s i) :=
    funext fun i => (variable_exact _).1 (congrFun hv i)
  have hcl (j : Fin m) := (clause_exact _ (hits_le (C j) s.1) (s.2 j)).1 (congrFun hd j)
  refine ⟨fun j => ?_, Prod.ext hvar (funext fun j => ?_)⟩
  · change 0 < hits (C j) (fun i => choice (read s i))
    rw [← hvar]
    exact (hcl j).1
  · change s.2 j = completion (hits (C j) (fun i => choice (read s i)))
    rw [← hvar]
    exact (hcl j).2

def bij {n m : ℕ} (C : Formula n m) :
    {s : Sel n m // exponent C s = target n m} ≃ {a : Fin n → Bool // good C a} where
  toFun s := ⟨read s.1, (decode C s.1 s.2).1⟩
  invFun a := ⟨fill C a.1, fill_eq C a.1 a.2⟩
  left_inv s := Subtype.ext (decode C s.1 s.2).2.symm
  right_inv _ := Subtype.ext rfl

open Classical in
theorem weighted {n m : ℕ} (C : Formula n m) {A : Type} [AddCommMonoid A]
    (w : Sel n m → A) :
    (∑ s : {s : Sel n m // exponent C s = target n m}, w s.1) =
      ∑ a : {a : Fin n → Bool // good C a}, w (fill C a.1) := by
  classical
  exact ((bij C).symm.sum_comp (fun s => w s.1)).symm

end OctClause
```
