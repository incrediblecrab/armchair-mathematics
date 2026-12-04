```lean
structure TClause (W : Type) where
  fst : W × Bool
  snd : W × Bool
  thd : W × Bool

def TClause.bin {W : Type} (x y : W × Bool) : TClause W := ⟨x, y, y⟩
def TClause.unit {W : Type} (x : W × Bool) : TClause W := ⟨x, x, x⟩

def TClause.liftWire {W U : Type} (h : W → U) (c : TClause W) : TClause U :=
  ⟨(h c.fst.1, c.fst.2), (h c.snd.1, c.snd.2), (h c.thd.1, c.thd.2)⟩

def TClause.Holds {W : Type} (s : W → Bool) (c : TClause W) : Prop :=
  s c.fst.1 = c.fst.2 ∨ s c.snd.1 = c.snd.2 ∨ s c.thd.1 = c.thd.2

def tSat {W : Type} (s : W → Bool) (cs : List (TClause W)) : Prop :=
  ∀ c ∈ cs, TClause.Holds s c

theorem tSat_append {W : Type} (s : W → Bool) (cs ds : List (TClause W)) :
    tSat s (cs ++ ds) ↔ tSat s cs ∧ tSat s ds := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨hc, hd⟩ c hm
    exact (List.mem_append.mp hm).elim (hc c) (hd c)

theorem tSat_map {W U : Type} (s : U → Bool) (h : W → U) (cs : List (TClause W)) :
    tSat s (cs.map (TClause.liftWire h)) ↔ tSat (fun i => s (h i)) cs := by
  constructor
  · intro hh c hc
    exact hh _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro hh c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hh d hd

inductive TGate (W : Type) where
  | both (i j : W)
  | inv (i : W)
  | copy (i : W)
  | fixed (b : Bool)

def tGateEval {W : Type} (g : TGate W) (s : W → Bool) : Bool :=
  match g with
  | .both i j => s i && s j
  | .inv i => !s i
  | .copy i => s i
  | .fixed b => b

def tGateClauses {W : Type} : TGate W → List (TClause (Option W))
  | .both i j =>
      [TClause.bin (none, false) (some i, true),
       TClause.bin (none, false) (some j, true),
       ⟨(some i, false), (some j, false), (none, true)⟩]
  | .inv i =>
      [TClause.bin (none, true) (some i, true),
       TClause.bin (none, false) (some i, false)]
  | .copy i =>
      [TClause.bin (none, false) (some i, true),
       TClause.bin (none, true) (some i, false)]
  | .fixed b => [TClause.unit (none, b)]

theorem tGateClauses_spec {W : Type} (g : TGate W) (s : Option W → Bool) :
    tSat s (tGateClauses g) ↔ s none = tGateEval g (fun i => s (some i)) := by
  cases g with
  | both i j =>
    cases hi : s (some i) <;> cases hj : s (some j) <;> cases ho : s none <;>
      simp [tSat, tGateClauses, TClause.Holds, TClause.bin, tGateEval, *]
  | inv i =>
    cases hi : s (some i) <;> cases ho : s none <;>
      simp [tSat, tGateClauses, TClause.Holds, TClause.bin, tGateEval, *]
  | copy i =>
    cases hi : s (some i) <;> cases ho : s none <;>
      simp [tSat, tGateClauses, TClause.Holds, TClause.bin, tGateEval, *]
  | fixed b =>
    simp [tSat, tGateClauses, TClause.Holds, TClause.unit, tGateEval]

inductive TNet (I : Type) : Type → Type 1 where
  | start : TNet I I
  | push {W : Type} (p : TNet I W) (g : TGate W) : TNet I (Option W)

def tExt {W : Type} (b : Bool) (s : W → Bool) : Option W → Bool
  | none => b
  | some i => s i

def tRun {I W : Type} (p : TNet I W) (a : I → Bool) : W → Bool :=
  match p with
  | .start => a
  | .push q g => tExt (tGateEval g (tRun q a)) (tRun q a)

def tBase {I W : Type} (p : TNet I W) : I → W :=
  match p with
  | .start => id
  | .push q _ => fun i => some (tBase q i)

def tFormula {I W : Type} (p : TNet I W) : List (TClause W) :=
  match p with
  | .start => []
  | .push q g => (tFormula q).map (TClause.liftWire some) ++ tGateClauses g

def tSteps {I W : Type} (p : TNet I W) : ℕ :=
  match p with
  | .start => 0
  | .push q _ => tSteps q + 1

theorem tFormula_length {I W : Type} (p : TNet I W) :
    (tFormula p).length ≤ 3 * tSteps p := by
  induction p with
  | start => simp [tFormula, tSteps]
  | push q g ih =>
    have hg : (tGateClauses g).length ≤ 3 := by cases g <;> simp [tGateClauses]
    simp only [tFormula, tSteps, List.length_append, List.length_map]
    omega

theorem tNet_fiber {I W : Type} (p : TNet I W) (a : I → Bool) (s : W → Bool) :
    (tSat s (tFormula p) ∧ ∀ i, s (tBase p i) = a i) ↔ s = tRun p a := by
  revert s
  induction p with
  | start =>
    intro s
    constructor
    · exact fun h => funext h.2
    · rintro rfl
      exact ⟨by simp [tSat, tFormula], fun _ => rfl⟩
  | push q g ih =>
    intro s
    simp only [tFormula, tSat_append, tSat_map, tGateClauses_spec]
    constructor
    · rintro ⟨⟨hs, hg⟩, hb⟩
      have hh := (ih (fun w => s (some w))).mp ⟨hs, hb⟩
      funext w
      cases w with
      | none => exact hg.trans (congrArg (tGateEval g) hh)
      | some w => exact congrFun hh w
    · rintro rfl
      have hh := (ih (tRun q a)).mpr rfl
      exact ⟨⟨hh.1, rfl⟩, hh.2⟩

def tAccept {I W : Type} (p : TNet I W) (o : W) : List (TClause W) :=
  tFormula p ++ [TClause.unit (o, true)]

theorem tAccept_fiber {I W : Type} (p : TNet I W) (o : W) (a : I → Bool)
    (s : W → Bool) :
    (tSat s (tAccept p o) ∧ ∀ i, s (tBase p i) = a i) ↔
      s = tRun p a ∧ tRun p a o = true := by
  have ha : tSat s (tAccept p o) ↔ tSat s (tFormula p) ∧ s o = true := by
    rw [tAccept, tSat_append]
    simp [tSat, TClause.Holds, TClause.unit]
  rw [ha]
  constructor
  · rintro ⟨⟨hs, ho⟩, hb⟩
    have hh := (tNet_fiber p a s).mp ⟨hs, hb⟩
    exact ⟨hh, hh ▸ ho⟩
  · rintro ⟨rfl, ho⟩
    have hh := (tNet_fiber p a (tRun p a)).mpr rfl
    exact ⟨⟨hh.1, ho⟩, hh.2⟩

noncomputable def tFiberSum {I W R : Type} [Fintype W] [AddCommMonoid R]
    (p : TNet I W) (o : W) (a : I → Bool) (weight : (W → Bool) → R) : R := by
  classical
  exact ∑ s : W → Bool,
    if tSat s (tAccept p o) ∧ (∀ i, s (tBase p i) = a i) then weight s else 0

theorem tFiberSum_eq {I W R : Type} [Fintype W] [AddCommMonoid R]
    (p : TNet I W) (o : W) (a : I → Bool) (weight : (W → Bool) → R) :
    tFiberSum p o a weight = if tRun p a o then weight (tRun p a) else 0 := by
  classical
  cases h : tRun p a o <;> simp [tFiberSum, tAccept_fiber, h]
```
