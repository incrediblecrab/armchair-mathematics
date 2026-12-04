```lean
namespace ExchangeDiamond

structure Step {I : Type} (F G : Set (Finset I)) (i p s : I) : Prop where
  target : {s} ∈ F
  newPair : {i, s} ∈ G
  keeps : ∀ A ∈ F, A ≠ {i, p} → A ≠ {s} → A ∈ G

theorem step_of_shapes {I K : Type} (W V : K → Finset I) (d l : K)
    (i p s : I) (wd : W d = {i, p}) (wl : W l = {s})
    (vd : V d = {i, s}) (rest : ∀ k, k ≠ d → k ≠ l → V k = W k) :
    Step (Set.range W) (Set.range V) i p s := by
  refine ⟨⟨l, wl⟩, ⟨d, vd⟩, ?_⟩
  rintro A ⟨k, rfl⟩ hd hl
  exact ⟨k, rest k (fun e => hd (e ▸ wd)) (fun e => hl (e ▸ wl))⟩

def Tight {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (F : Set (Finset I)) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, (f (flip x B) ≠ f x ↔ B = A)

theorem tight_range {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I)
    (pack : _root_.Problem.Problem.N60Repair.Fits f x W)
    (minimal : _root_.Problem.Problem.N60Repair.Floor K f (∑ k, (W k).card)) :
    Tight f x (Set.range W) := by
  have tight := _root_.Problem.Problem.N60Repair.squeeze minimal x W pack.1 rfl
    (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)
  rintro A ⟨k, rfl⟩
  exact tight k

private theorem pair_ne_single {I : Type} {a b : I} (hab : a ≠ b) (v : I) :
    ({a, b} : Finset I) ≠ {v} := by
  classical
  intro eq
  have ha : a ∈ ({v} : Finset I) := eq ▸ (show a ∈ ({a,b} : Finset I) by simp)
  have hb : b ∈ ({v} : Finset I) := eq ▸ (show b ∈ ({a,b} : Finset I) by simp)
  exact hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)

private theorem pair_separate {I : Type} (a b k q : I) (hak : a ≠ k) (haq : a ≠ q) :
    ({a,b} : Finset I) ≠ {k,q} := by
  classical
  intro eq
  have ha : a ∈ ({k,q} : Finset I) := eq ▸ (show a ∈ ({a,b} : Finset I) by simp)
  simpa [hak, haq] using ha

private theorem singleton_forbidden {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (F G : Set (Finset I)) (hf : Tight f x F) (hg : Tight f x G)
    {a b : I} (hab : a ≠ b) (pair : ({a,b} : Finset I) ∈ F) :
    ({b} : Finset I) ∉ G := by
  classical
  intro single
  have hit := (hg _ single _ Finset.Subset.rfl).2 rfl
  have eq := (hf _ pair {b} (by simp)).1 hit
  exact pair_ne_single hab b eq.symm

private theorem endpoint {I : Type} (x : I → Bool) (i k s : I) (his : i ≠ s) :
    flip (flip (flip x {i}) {k}) {i,s} = flip (flip x {k}) {s} := by
  classical
  funext a
  by_cases hi : a = i <;> by_cases hk : a = k <;> by_cases hs : a = s <;>
    simp_all [flip]

-- Two distinct original pairs donate in both orders. The targets in the
-- second steps are forced, even if the resulting packings have different labels.
theorem square_targets {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (F Fi Fk Fik Fki : Set (Finset I)) (i p k q s t b c : I)
    (hip : i ≠ p) (hkq : k ≠ q) (hik : i ≠ k) (hiq : i ≠ q) (hkp : k ≠ p)
    (his : i ≠ s) (hkt : k ≠ t)
    (mi : Step F Fi i p s) (mk : Step F Fk k q t)
    (mik : Step Fi Fik k q b) (mki : Step Fk Fki i p c)
    (tik : Tight f (flip (flip x {i}) {k}) Fik)
    (tki : Tight f (flip (flip x {i}) {k}) Fki)
    (lost : f (flip (flip x {k}) {t}) = f (flip (flip x {i}) {k})) :
    s ≠ t ∧ b = t ∧ c = s := by
  classical
  have pi := mik.keeps _ mi.newPair (pair_separate i s k q hik hiq) (pair_ne_single his b)
  have pk := mki.keeps _ mk.newPair (pair_separate k t i p hik.symm hkp) (pair_ne_single hkt c)
  have hst : s ≠ t := by
    intro eq
    have hit := (tik _ pi _ Finset.Subset.rfl).2 rfl
    rw [endpoint x i k s his, eq] at hit
    exact hit lost
  refine ⟨hst, ?_, ?_⟩
  · by_contra hbt
    have st := mi.keeps _ mk.target (Ne.symm (pair_ne_single hip t)) (by simp [hst.symm])
    have st' := mik.keeps _ st (Ne.symm (pair_ne_single hkq t)) (by simp [Ne.symm hbt])
    exact singleton_forbidden f _ Fki Fik tki tik hkt pk st'
  · by_contra hcs
    have ss := mk.keeps _ mi.target (Ne.symm (pair_ne_single hkq s)) (by simp [hst])
    have ss' := mki.keeps _ ss (Ne.symm (pair_ne_single hip s)) (by simp [Ne.symm hcs])
    exact singleton_forbidden f _ Fik Fki tik tki his pi ss'

end ExchangeDiamond
```
