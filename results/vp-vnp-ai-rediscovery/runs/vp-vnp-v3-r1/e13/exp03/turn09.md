```lean
namespace Retained
noncomputable section

abbrev Bits (r : ℕ) := Finset (Fin r)

inductive Op (V F : Type) (r : ℕ)
  | var (v : V)
  | bit (k : Fin r)
  | lit (c : F)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | sq (i : ℕ)

variable {V F : Type} {r m : ℕ}

def Op.args : Op V F r → Finset ℕ
  | .var _ | .bit _ | .lit _ => ∅
  | .add i j | .mul i j => {i,j}
  | .sq i => {i}

def Op.scope (o : Op V F r) (S : ℕ → Bits r) : Bits r :=
  match o with
  | .var _ | .lit _ => ∅
  | .bit k => {k}
  | .add i j | .mul i j => S i ∪ S j
  | .sq i => S i

def Op.read [CommSemiring F] (o : Op V F r) (p : ℕ → MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial (V ⊕ Fin r) F :=
  match o with
  | .var v => X (.inl v)
  | .bit k => X (.inr k)
  | .lit c => C c
  | .add i j => p i + p j
  | .mul i j => p i * p j
  | .sq i => p i ^ 2

structure Plan (V F : Type) [CommSemiring F] (r m : ℕ) where
  op : ℕ → Op V F r
  pol : ℕ → MvPolynomial (V ⊕ Fin r) F
  S : ℕ → Bits r
  K : ℕ → Bits r
  before : ∀ i < m, ∀ j ∈ (op i).args, j < i
  read_ok : ∀ i < m, pol i = (op i).read pol
  scope_ok : ∀ i < m, S i = (op i).scope S
  fits : ∀ i < m, K i ⊆ S i
  pass : ∀ i < m, ∀ j ∈ (op i).args, K i ∩ S j ⊆ K j
  overlap : ∀ i < m, ∀ j k, op i = .mul j k →
    S j ∩ S k ⊆ K j ∧ S j ∩ S k ⊆ K k

theorem Op.scope_congr (o : Op V F r) (S T : ℕ → Bits r)
    (h : ∀ j ∈ o.args, S j = T j) : o.scope S = o.scope T := by
  cases o with
  | var _ | bit _ | lit _ => rfl
  | sq i => exact h i (by simp [args])
  | add i j | mul i j =>
    exact congrArg₂ (· ∪ ·) (h i (by simp [args])) (h j (by simp [args]))

theorem exists_scopes (op : ℕ → Op V F r)
    (hb : ∀ i < m, ∀ j ∈ (op i).args, j < i) :
    ∃ S : ℕ → Bits r, ∀ i < m, S i = (op i).scope S := by
  have build (n : ℕ) (hn : n ≤ m) :
      ∃ S : ℕ → Bits r, ∀ i < n, S i = (op i).scope S := by
    induction n with
    | zero => exact ⟨fun _ => ∅, by simp⟩
    | succ n ih =>
      have hnm : n < m := hn
      obtain ⟨S,hs⟩ := ih hnm.le
      let T := Function.update S n ((op n).scope S)
      have same (j : ℕ) (hj : j < n) : T j = S j := by simp [T,hj.ne]
      refine ⟨T, ?_⟩
      intro i hi
      have hc : (op i).scope S = (op i).scope T :=
        (op i).scope_congr S T fun j hj =>
          (same j ((hb i (hi.trans_le hn) j hj).trans_le (Nat.le_of_lt_succ hi))).symm
      by_cases he : i = n
      · subst i
        calc
          T n = (op n).scope S := by simp [T]
          _ = _ := hc
      · have hin : i < n := by omega
        exact (same i hin).trans ((hs i hin).trans hc)
  exact build m le_rfl

inductive Forced (op : ℕ → Op V F r) (S : ℕ → Bits r) (m : ℕ) : ℕ → Fin r → Prop
  | seedL {q i j t} : q < m → op q = .mul i j → t ∈ S i → t ∈ S j → Forced op S m i t
  | seedR {q i j t} : q < m → op q = .mul i j → t ∈ S i → t ∈ S j → Forced op S m j t
  | down {q i t} : q < m → i ∈ (op q).args → Forced op S m q t → t ∈ S i →
      Forced op S m i t

def leastK (op : ℕ → Op V F r) (S : ℕ → Bits r) (m i : ℕ) : Bits r := by
  classical
  exact Finset.univ.filter fun t => Forced op S m i t

@[simp] theorem mem_leastK {op : ℕ → Op V F r} {S : ℕ → Bits r} {i : ℕ} {t : Fin r} :
    t ∈ leastK op S m i ↔ Forced op S m i t := by
  classical
  simp [leastK]

theorem Forced.in_scope {op : ℕ → Op V F r} {S : ℕ → Bits r} {i : ℕ} {t : Fin r}
    (h : Forced op S m i t) : t ∈ S i := by
  cases h with
  | seedL _ _ ht _ => exact ht
  | seedR _ _ _ ht => exact ht
  | down _ _ _ ht => exact ht

theorem leastK_minimal (op : ℕ → Op V F r) (S K : ℕ → Bits r)
    (pass : ∀ q < m, ∀ i ∈ (op q).args, K q ∩ S i ⊆ K i)
    (overlap : ∀ q < m, ∀ i j, op q = .mul i j → S i ∩ S j ⊆ K i ∧ S i ∩ S j ⊆ K j) :
    ∀ i, leastK op S m i ⊆ K i := by
  have go {i t} (h : Forced op S m i t) : t ∈ K i := by
    induction h with
    | seedL hq he hl hr => exact (overlap _ hq _ _ he).1 (Finset.mem_inter.mpr ⟨hl,hr⟩)
    | seedR hq he hl hr => exact (overlap _ hq _ _ he).2 (Finset.mem_inter.mpr ⟨hl,hr⟩)
    | down hq hj _ ht ih => exact pass _ hq _ hj (Finset.mem_inter.mpr ⟨ih,ht⟩)
  exact fun _ _ ht => go (mem_leastK.mp ht)

theorem Plan.exists_least_of_computes [CommSemiring F] {p : MvPolynomial (V ⊕ Fin r) F}
    (hp : Computes p m) :
    ∃ (d : Plan V F r m) (out : ℕ), out < m ∧ d.pol out = p ∧
      (∀ i < m, ∀ j, d.op i ≠ .mul j j) ∧ (∀ i, d.K i = leastK d.op d.S m i) := by
  classical
  obtain ⟨l,hl,out,hout,heq⟩ := hp
  have labels (i : ℕ) : ∃ o : Op V F r, i < m →
      (∀ j ∈ o.args, j < i) ∧ l i = o.read l ∧ ∀ j, o ≠ .mul j j := by
    by_cases hi : i < m
    · rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨j,hj,k,hk,ha⟩ | ⟨j,hj,k,hk,hm⟩
      · cases v with
        | inl v => exact ⟨.var v, fun _ => ⟨by simp [Op.args],hv,by simp⟩⟩
        | inr k => exact ⟨.bit k, fun _ => ⟨by simp [Op.args],hv,by simp⟩⟩
      · exact ⟨.lit c, fun _ => ⟨by simp [Op.args],hc,by simp⟩⟩
      · exact ⟨.add j k, fun _ => ⟨by simp [Op.args,hj,hk],ha,by simp⟩⟩
      · by_cases h : j = k
        · subst k
          exact ⟨.sq j, fun _ => ⟨by simp [Op.args,hj],by simpa [Op.read,pow_two] using hm,by simp⟩⟩
        · refine ⟨.mul j k, fun _ => ⟨by simp [Op.args,hj,hk],hm,?_⟩⟩
          intro t he
          cases he
          exact h rfl
    · exact ⟨.lit 0, fun h => (hi h).elim⟩
  choose op hop using labels
  have hb : ∀ i < m, ∀ j ∈ (op i).args, j < i := fun i hi => (hop i hi).1
  obtain ⟨S,hs⟩ := exists_scopes op hb
  let d : Plan V F r m := {
    op := op
    pol := l
    S := S
    K := leastK op S m
    before := hb
    read_ok := fun i hi => (hop i hi).2.1
    scope_ok := hs
    fits := fun _ _ _ ht => (mem_leastK.mp ht).in_scope
    pass := by
      intro q hq i hi t ht
      obtain ⟨hqbit,hit⟩ := Finset.mem_inter.mp ht
      exact mem_leastK.mpr (.down hq hi (mem_leastK.mp hqbit) hit)
    overlap := by
      intro q hq i j he
      constructor
      · intro t ht
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
        exact mem_leastK.mpr (.seedL hq he hl hr)
      · intro t ht
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
        exact mem_leastK.mpr (.seedR hq he hl hr)
  }
  exact ⟨d,out,hout,heq,fun i hi => (hop i hi).2.2,fun _ => rfl⟩

end
end Retained
```
