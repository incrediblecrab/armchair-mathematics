```lean
namespace Retained
noncomputable section

variable {V F : Type} [CommSemiring F]

def earlier (l : ℕ → MvPolynomial V F) (k : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < k, l i = p}

inductive Atom (B : Set (MvPolynomial V F)) : MvPolynomial V F → Prop
  | var (v : V) : Atom B (X v)
  | lit (c : F) : Atom B (C c)
  | add {x y} : x ∈ B → y ∈ B → Atom B (x + y)
  | mul {x y} : x ∈ B → y ∈ B → Atom B (x * y)

theorem Atom.mono {B D : Set (MvPolynomial V F)} {p} (h : Atom B p)
    (hBD : B ⊆ D) : Atom D p := by
  cases h with
  | var v => exact .var v
  | lit c => exact .lit c
  | add hx hy => exact .add (hBD hx) (hBD hy)
  | mul hx hy => exact .mul (hBD hx) (hBD hy)

theorem Atom.legal {l : ℕ → MvPolynomial V F} {k p} (h : Atom (earlier l k) p) :
    (∃ v : V, p = X v) ∨ (∃ c : F, p = C c) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j) := by
  cases h with
  | var v => exact .inl ⟨v,rfl⟩
  | lit c => exact .inr (.inl ⟨c,rfl⟩)
  | add hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inr (.inl ⟨i,hi,j,hj,rfl⟩))
  | mul hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inr (.inr ⟨i,hi,j,hj,rfl⟩))

structure Tape (V F : Type) [CommSemiring F] where
  len : ℕ
  line : ℕ → MvPolynomial V F
  valid : ∀ k < len, Atom (earlier line k) (line k)

def Tape.seen (t : Tape V F) : Set (MvPolynomial V F) := earlier t.line t.len

def Tape.empty : Tape V F := ⟨0, fun _ => 0, by simp⟩

theorem Tape.push (t : Tape V F) {p} (hp : Atom t.seen p) :
    ∃ u : Tape V F, u.len = t.len + 1 ∧ t.seen ⊆ u.seen ∧ p ∈ u.seen := by
  let l := fun j => if j = t.len then p else t.line j
  have same (i : ℕ) (hi : i ≤ t.len) : earlier t.line i ⊆ earlier l i := by
    rintro q ⟨j,hj,hq⟩
    exact ⟨j,hj,by simpa [l, show j ≠ t.len by omega] using hq⟩
  let u : Tape V F := ⟨t.len + 1, l, by
    intro i hi
    by_cases he : i = t.len
    · subst i
      simpa [l] using hp.mono (same _ le_rfl)
    · have hlt : i < t.len := by omega
      simpa [l, he] using (t.valid i hlt).mono (same _ hlt.le)⟩
  refine ⟨u, rfl, ?_, t.len, Nat.lt_succ_self _, by simp [u,l]⟩
  rintro q ⟨j,hj,hq⟩
  exact ⟨j, by change j < t.len + 1; omega, by simpa [u,l,hj.ne] using hq⟩

theorem Tape.output (t : Tape V F) {p s} (hp : p ∈ t.seen) (hs : t.len ≤ s) :
    Computes p s := by
  let l := fun j => if j < t.len then t.line j else 0
  have same (i : ℕ) (hi : i ≤ t.len) : earlier t.line i ⊆ earlier l i := by
    rintro q ⟨j,hj,hq⟩
    exact ⟨j,hj,by simpa [l, lt_of_lt_of_le hj hi] using hq⟩
  obtain ⟨k,hk,hout⟩ := hp
  refine ⟨l, ?_, k, lt_of_lt_of_le hk hs, by simpa [l,hk] using hout⟩
  intro i _
  by_cases hi : i < t.len
  · have h : Atom (earlier l i) (l i) := by
      simpa [l,hi] using (t.valid i hi).mono (same _ hi.le)
    exact h.legal
  · exact .inr (.inl ⟨0, by simp [l,hi]⟩)

def combine (mul : Bool) (x y : MvPolynomial V F) :=
  if mul then x * y else x + y

inductive Recipe (B : Set (MvPolynomial V F)) : MvPolynomial V F → ℕ → Prop
  | old {p} : p ∈ B → Recipe B p 0
  | fresh {p} : Atom ∅ p → Recipe B p 1
  | bin (op : Bool) {x y a b} : Recipe B x a → Recipe B y b →
      Recipe B (combine op x y) (a + b + 1)
  | square {x a} : Recipe B x a → Recipe B (x ^ 2) (a + 1)
  | budget {p a b} : Recipe B p a → a ≤ b → Recipe B p b

theorem Recipe.plus {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x + y) (a + b + 1) :=
  .bin false hx hy

theorem Recipe.times {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x * y) (a + b + 1) :=
  .bin true hx hy

theorem Recipe.natScale {B : Set (MvPolynomial V F)} {x a} (k : ℕ)
    (hx : Recipe B x a) : Recipe B (k • x) (a + 2) := by
  simpa [nsmul_eq_mul, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
    (Recipe.fresh (B := B) (Atom.lit (V := V) (k : F))).times hx

theorem Recipe.run {B : Set (MvPolynomial V F)} {p c} (h : Recipe B p c) :
    ∀ t : Tape V F, B ⊆ t.seen →
      ∃ u : Tape V F, u.len ≤ t.len + c ∧ t.seen ⊆ u.seen ∧ p ∈ u.seen := by
  induction h with
  | old hp =>
    intro t ht
    exact ⟨t, by simp, fun _ h => h, ht hp⟩
  | fresh hp =>
    intro t _
    obtain ⟨u,he,hu,hp⟩ := t.push (hp.mono (Set.empty_subset _))
    exact ⟨u,he.le,hu,hp⟩
  | @bin op x y a b _ _ ihx ihy =>
    intro t ht
    obtain ⟨u,hu,htu,hx⟩ := ihx t ht
    obtain ⟨v,hv,huv,hy⟩ := ihy u (ht.trans htu)
    have hstep : Atom v.seen (combine op x y) := by
      cases op with
      | false => exact Atom.add (huv hx) hy
      | true => exact Atom.mul (huv hx) hy
    obtain ⟨w,hw,hvw,hp⟩ := v.push hstep
    exact ⟨w, by omega, (htu.trans huv).trans hvw, hp⟩
  | square _ ih =>
    intro t ht
    obtain ⟨u,hu,htu,hx⟩ := ih t ht
    obtain ⟨v,hv,huv,hp⟩ := u.push (Atom.mul hx hx)
    exact ⟨v, by omega, htu.trans huv, by simpa only [pow_two] using hp⟩
  | budget _ hab ih =>
    intro t ht
    obtain ⟨u,hu,hs,hp⟩ := ih t ht
    exact ⟨u,by omega,hs,hp⟩

theorem Recipe.sum {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (d : α → ℕ) (h : ∀ a ∈ s, Recipe B (p a) (d a)) :
    Recipe B (∑ a ∈ s, p a) (1 + ∑ a ∈ s, (d a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Recipe.fresh (B := B) (Atom.lit (V := V) (0 : F)))
  | @insert a s ha ih =>
    have hx := h a (Finset.mem_insert_self _ _)
    have hy := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hx.plus hy

theorem Recipe.sumOld {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (h : ∀ a ∈ s, p a ∈ B) :
    Recipe B (∑ a ∈ s, p a) (1 + s.card) := by
  simpa using Recipe.sum s p (fun _ => 0) (fun a ha => Recipe.old (h a ha))

theorem Recipe.sumProducts {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (x y : α → MvPolynomial V F) (hx : ∀ a ∈ s, x a ∈ B) (hy : ∀ a ∈ s, y a ∈ B) :
    Recipe B (∑ a ∈ s, x a * y a) (1 + s.card * 2) := by
  simpa [nsmul_eq_mul] using Recipe.sum s (fun a => x a * y a) (fun _ => 1)
    (fun a ha => (Recipe.old (hx a ha)).times (Recipe.old (hy a ha)))

theorem Recipe.batch {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (d : α → ℕ) (h : ∀ a ∈ s, Recipe B (p a) (d a))
    (t : Tape V F) (ht : B ⊆ t.seen) :
    ∃ u : Tape V F, u.len ≤ t.len + ∑ a ∈ s, d a ∧ t.seen ⊆ u.seen ∧
      ∀ a ∈ s, p a ∈ u.seen := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t,by simp,fun _ h => h,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,htu,hs⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨v,hv,huv,hp⟩ := (h a (Finset.mem_insert_self _ _)).run u (ht.trans htu)
    refine ⟨v, ?_, htu.trans huv, ?_⟩
    · rw [Finset.sum_insert ha]
      omega
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hp
      · exact huv (hs b hb)

def stored {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (n : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < n, ∃ a ∈ row i, val i a = p}

theorem staged_output {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (cost : ℕ → α → ℕ) {m L : ℕ}
    (hr : ∀ i < m, ∀ a ∈ row i, Recipe (stored row val i) (val i a) (cost i a))
    (hb : ∀ i < m, ∑ a ∈ row i, cost i a ≤ L)
    {i a} (hi : i < m) (ha : a ∈ row i) : Computes (val i a) (m * L) := by
  have build (n : ℕ) (hn : n ≤ m) :
      ∃ t : Tape V F, t.len ≤ n * L ∧ stored row val n ⊆ t.seen := by
    induction n with
    | zero =>
      refine ⟨Tape.empty, by simp [Tape.empty], ?_⟩
      rintro p ⟨j,hj,_⟩
      omega
    | succ n ih =>
      have hnm : n < m := hn
      obtain ⟨t,ht,hs⟩ := ih hnm.le
      obtain ⟨u,hu,htu,hsu⟩ := Recipe.batch (row n) (val n) (cost n) (hr n hnm) t hs
      refine ⟨u, ?_, ?_⟩
      · have hc := hb n hnm
        rw [Nat.succ_mul]
        omega
      · rintro p ⟨j,hj,b,hb',rfl⟩
        by_cases he : j = n
        · subst j
          exact hsu b hb'
        · exact htu (hs ⟨j, by omega, b, hb', rfl⟩)
  obtain ⟨t,ht,hs⟩ := build m le_rfl
  exact t.output (hs ⟨i,hi,a,ha,rfl⟩) ht

end
end Retained
```
