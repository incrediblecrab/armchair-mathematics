```lean
namespace NetGraphBuild

structure Tower (S : Set RealL2) where
  h : ℕ → ℝ
  L : ℕ
  N : ℕ → Finset S
  bottom : ∀ x : S, x ∈ N 0
  pos : ∀ k, 0 < h k
  twice : ∀ k, h (k+1) = 2*h k
  grow : ∀ i j, i+9 ≤ j → 512*h i ≤ h j
  top : ∀ x y : S, dist x y ≤ h L
  nested : ∀ k, N (k+1) ⊆ N k
  sep : ∀ k, ∀ x ∈ N k, ∀ y ∈ N k, x ≠ y → h k ≤ dist x y
  parent : ∀ k, ∀ x ∈ N k, ∃ y ∈ N (k+1), dist x y < 2*h k

namespace Tower
variable {S : Set RealL2} (T : Tower S)

abbrev Key := Fin (T.L+1) × ((S × S) × Fin 3)

def Legal (e : T.Key) : Prop :=
  let k := e.1.val
  let x := e.2.1.1
  let y := e.2.1.2
  x ∈ T.N k ∧
    ((e.2.2 = 0 ∧ y ∈ T.N k ∧ dist x y ≤ 8*T.h k) ∨
     (e.2.2 = 1 ∧ k < T.L ∧ y ∈ T.N (k+1) ∧ dist x y ≤ 2*T.h k))

abbrev Edge := {e : T.Key // T.Legal e}

abbrev k (e : T.Edge) := e.val.1.val
abbrev a (e : T.Edge) := e.val.2.1.1
abbrev b (e : T.Edge) := e.val.2.1.2
abbrev tag (e : T.Edge) := e.val.2.2
def dest (e : T.Edge) := if T.tag e = 0 then T.k e else T.k e + 1
def z (k : ℕ) : ℝ := if k = 0 then 0 else T.h k

theorem key_unique (e f : T.Edge) (hk : T.k e = T.k f)
    (ht : ((T.a e,T.b e),T.tag e) = ((T.a f,T.b f),T.tag f)) : e = f := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext hk) ht

theorem z_bounds (k : ℕ) : 0 ≤ T.z k ∧ T.z k ≤ T.h k := by
  by_cases hk : k = 0
  · simp [z, hk, (T.pos 0).le]
  · simp [z, hk, (T.pos k).le]

theorem data (e : T.Edge) :
    T.k e ≤ T.L ∧ T.dest e ≤ T.L ∧
    T.a e ∈ T.N (T.k e) ∧ T.b e ∈ T.N (T.k e) ∧ T.b e ∈ T.N (T.dest e) ∧
    T.z (T.k e) ≤ T.z (T.dest e) ∧ T.z (T.dest e) ≤ 2*T.h (T.k e) ∧
    dist (T.a e) (T.b e) + |T.z (T.k e) - T.z (T.dest e)| ≤ 8*T.h (T.k e) ∧
    (T.tag e ≠ 0 →
      dist (T.a e) (T.b e) + |T.z (T.k e) - T.z (T.dest e)| ≤ 4*T.h (T.k e)) := by
  have hk : T.k e ≤ T.L := Nat.le_of_lt_succ e.val.1.isLt
  have p := T.pos (T.k e)
  have ⟨zl,zu⟩ := T.z_bounds (T.k e)
  obtain ⟨ha, he⟩ := e.property
  rcases he with ⟨ht, hb, hd⟩ | ⟨ht, hlt, hb, hd⟩
  · have eq : T.dest e = T.k e := if_pos ht
    rw [eq, sub_self, abs_zero, add_zero]
    exact ⟨hk,hk,ha,hb,hb,le_rfl,by linarith,hd,fun h => (h ht).elim⟩
  · have hn : T.tag e ≠ 0 := by change e.val.2.2 ≠ 0; rw [ht]; decide
    have eq : T.dest e = T.k e + 1 := if_neg hn
    have hZ : T.z (T.k e+1) = 2*T.h (T.k e) := by
      simpa only [z, Nat.succ_ne_zero, if_false] using T.twice (T.k e)
    have hle : T.z (T.k e) ≤ 2*T.h (T.k e) := by linarith
    have hd' : dist (T.a e) (T.b e) ≤ 2*T.h (T.k e) := hd
    rw [eq, hZ, abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨hk, hlt, ha, T.nested _ hb, hb, hle, le_rfl, by linarith,
      fun _ => by linarith⟩

def horizontal (i : ℕ) (hi : i ≤ T.L) (x y : S) (hx : x ∈ T.N i) (hy : y ∈ T.N i)
    (hd : dist x y ≤ 8*T.h i) : T.Edge :=
  ⟨(⟨i, by omega⟩, ((x,y),0)), hx, Or.inl ⟨rfl,hy,hd⟩⟩

def vertical (i : ℕ) (hi : i < T.L) (x y : S) (hx : x ∈ T.N i) (hy : y ∈ T.N (i+1))
    (hd : dist x y ≤ 2*T.h i) : T.Edge :=
  ⟨(⟨i, by omega⟩, ((x,y),1)), hx, Or.inr ⟨rfl,hi,hy,hd⟩⟩

theorem horizontal_ends (i : ℕ) (hi : i ≤ T.L) (x y : S) (hx : x ∈ T.N i)
    (hy : y ∈ T.N i) (hd : dist x y ≤ 8*T.h i) :
    ∃ e : T.Edge, T.k e = i ∧ T.dest e = i ∧ T.a e = x ∧ T.b e = y :=
  ⟨T.horizontal i hi x y hx hy hd, rfl,rfl,rfl,rfl⟩

theorem parent_ends (i : ℕ) (hi : i < T.L) (x : S) (hx : x ∈ T.N i) :
    ∃ y ∈ T.N (i+1), dist x y ≤ 2*T.h i ∧
      ∃ e : T.Edge, T.k e = i ∧ T.dest e = i+1 ∧ T.a e = x ∧ T.b e = y ∧
        T.tag e ≠ 0 := by
  obtain ⟨y,hy,hd⟩ := T.parent i x hx
  exact ⟨y,hy,hd.le,T.vertical i hi x y hx hy hd.le,rfl,rfl,rfl,rfl,by decide⟩

structure Frame where
  H : RealL2
  d : T.Edge → RealL2
  unitH : ‖H‖ = 1
  baseH : ∀ x : S, inner ℝ (x : RealL2) H = 0
  unitD : ∀ e, ‖d e‖ = 1
  heightD : ∀ e, inner ℝ H (d e) = 0
  vertexD : ∀ e (x : S) (c : ℝ), inner ℝ ((x : RealL2) + c • H) (d e) = 0
  privateD : ∀ e f, e ≠ f → inner ℝ (d e) (d f) = 0

theorem frame_from_axes [Fintype S]
    (axes : ∀ (A : Finset RealL2) (edges : Finset T.Edge),
      ∃ (H : RealL2) (d : T.Edge → RealL2),
        ‖H‖ = 1 ∧ (∀ u ∈ A, inner ℝ u H = 0) ∧
        (∀ i ∈ edges, ‖d i‖ = 1 ∧ inner ℝ H (d i) = 0 ∧
          ∀ u ∈ A, ∀ a : ℝ, inner ℝ (u + a • H) (d i) = 0) ∧
        ∀ i ∈ edges, ∀ j ∈ edges, i ≠ j → inner ℝ (d i) (d j) = 0) :
    Nonempty T.Frame := by
  classical
  let A : Finset RealL2 := Finset.univ.image (Subtype.val : S → RealL2)
  have hA (x : S) : (x : RealL2) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨H,d,hh,horth,hn,hp⟩ := axes A Finset.univ
  have h (e : T.Edge) := hn e (Finset.mem_univ _)
  exact ⟨⟨H,d,hh,fun x => horth _ (hA x), fun e => (h e).1,fun e => (h e).2.1,
    fun e x c => (h e).2.2 _ (hA x) c,
    fun e f => hp e (Finset.mem_univ _) f (Finset.mem_univ _)⟩⟩

end Tower
end NetGraphBuild
```
