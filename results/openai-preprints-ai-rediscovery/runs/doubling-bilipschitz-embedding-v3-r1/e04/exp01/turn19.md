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
  refine ⟨y,hy,hd.le,T.vertical i hi x y hx hy hd.le,rfl,rfl,rfl,rfl,?_⟩
  change (1 : Fin 3) ≠ 0
  decide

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

namespace Tower.Frame
variable {S : Set RealL2} {T : Tower S} (F : T.Frame)

noncomputable def vertex (i : ℕ) (x : S) : RealL2 :=
  (x : RealL2) + T.z i • F.H

noncomputable def len (e : T.Edge) : ℝ :=
  dist (F.vertex (T.dest e) (T.b e)) (F.vertex (T.k e) (T.a e))

noncomputable def point (e : T.Edge) (t : ℝ) : RealL2 :=
  let U := F.vertex (T.k e) (T.a e)
  let V := F.vertex (T.dest e) (T.b e)
  U + t • (V-U) + ((F.len e / 2) * min t (1-t)) • F.d e

def graph : Set RealL2 := {x | ∃ e t, t ∈ Set.Icc (0:ℝ) 1 ∧ x = F.point e t}

theorem point_zero (e : T.Edge) : F.point e 0 = F.vertex (T.k e) (T.a e) := by
  simp [point]

theorem point_one (e : T.Edge) : F.point e 1 = F.vertex (T.dest e) (T.b e) := by
  simp [point]

theorem vertex_mem (i : ℕ) (hi : i ≤ T.L) (x : S) (hx : x ∈ T.N i) :
    F.vertex i x ∈ F.graph := by
  have hd : dist x x ≤ 8*T.h i := by rw [dist_self]; linarith only [T.pos i]
  obtain ⟨e,hk,_,ha,_⟩ := T.horizontal_ends i hi x x hx hx hd
  exact ⟨e,0,⟨le_rfl,zero_le_one⟩,by rw [F.point_zero, hk, ha]⟩

theorem subset_graph : S ⊆ F.graph := by
  intro x hx
  have H := F.vertex_mem 0 (Nat.zero_le _) ⟨x,hx⟩ (T.bottom ⟨x,hx⟩)
  simpa only [vertex, Tower.z, if_pos rfl, zero_smul, add_zero] using H

theorem point_off_axis (e f : T.Edge) (hne : e ≠ f) (t : ℝ) :
    inner ℝ (F.point e t) (F.d f) = 0 := by
  simp only [point, vertex, inner_add_left, inner_sub_left, real_inner_smul_left,
    F.privateD e f hne, F.baseH, F.heightD, mul_zero, add_zero, sub_zero,
    F.vertexD]

theorem vertex_height (i : ℕ) (x : S) : inner ℝ (F.vertex i x) F.H = T.z i := by
  simp [vertex, inner_add_left, real_inner_smul_left, F.baseH, F.unitH,
    real_inner_self_eq_norm_sq]

theorem height_slab (e : T.Edge) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (T.k e ≠ 0 → T.h (T.k e) ≤ inner ℝ (F.point e t) F.H) ∧
      inner ℝ (F.point e t) F.H ≤ 2*T.h (T.k e) := by
  obtain ⟨_,_,_,_,_,hl,hu,_,_⟩ := T.data e
  have ho : inner ℝ (F.d e) F.H = 0 := by rw [real_inner_comm]; exact F.heightD e
  have he : inner ℝ (F.point e t) F.H =
      T.z (T.k e) + t*(T.z (T.dest e)-T.z (T.k e)) := by
    simp only [point, inner_add_left, inner_sub_left, real_inner_smul_left,
      F.vertex_height, ho, mul_zero, add_zero]
  have low : T.z (T.k e) ≤ inner ℝ (F.point e t) F.H := by
    linarith only [he, mul_nonneg ht.1 (sub_nonneg.mpr hl)]
  refine ⟨fun hk => ?_, ?_⟩
  · simpa only [Tower.z, if_neg hk] using low
  · nlinarith only [he, hu, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hl)]

theorem vertex_bounds (m n : ℕ) (x y : S) :
    let δ := dist (F.vertex m x) (F.vertex n y)
    dist x y ≤ δ ∧ |T.z m-T.z n| ≤ δ ∧ δ ≤ dist x y + |T.z m-T.z n| := by
  dsimp only
  let X := (x : RealL2)
  let Y := (y : RealL2)
  have hd : F.vertex m x - F.vertex n y = (X-Y) + (T.z m-T.z n) • F.H := by
    rw [sub_smul]
    dsimp [vertex,X,Y]
    abel
  have ho : inner ℝ (X-Y) ((T.z m-T.z n) • F.H) = 0 := by
    simp only [X,Y,real_inner_smul_right,inner_sub_left,F.baseH,sub_zero,mul_zero]
  have hs : dist (F.vertex m x) (F.vertex n y)^2 = dist x y ^ 2 + (T.z m-T.z n)^2 := by
    change dist (F.vertex m x) (F.vertex n y)^2 = dist X Y ^ 2 + _
    rw [dist_eq_norm, hd, norm_add_sq_real, ho, norm_smul, F.unitH, Real.norm_eq_abs,
      mul_one, sq_abs, dist_eq_norm X Y]
    ring
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_,
    (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp ?_,
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg (abs_nonneg _))).mp ?_⟩
  · linarith only [hs, sq_nonneg (T.z m-T.z n)]
  · linarith only [hs, sq_abs (T.z m-T.z n), sq_nonneg (dist x y)]
  · nlinarith only [hs, sq_abs (T.z m-T.z n),
      mul_nonneg (dist_nonneg : 0 ≤ dist x y) (abs_nonneg (T.z m-T.z n))]

theorem edge_length (e : T.Edge) :
    F.len e ≤ 8*T.h (T.k e) ∧ (T.tag e ≠ 0 → F.len e ≤ 4*T.h (T.k e)) := by
  obtain ⟨_,_,_,_,_,_,_,hu,hp⟩ := T.data e
  have H : F.len e ≤ dist (T.a e) (T.b e) + |T.z (T.k e)-T.z (T.dest e)| := by
    unfold len
    rw [dist_comm]
    exact (F.vertex_bounds _ _ _ _).2.2
  exact ⟨H.trans hu, fun ht => H.trans (hp ht)⟩

theorem vertex_scale (m n : ℕ) (x y : S) (hx : x ∈ T.N m) (hy : y ∈ T.N n)
    (hne : F.vertex m x ≠ F.vertex n y) :
    T.h (max m n) ≤ 2 * dist (F.vertex m x) (F.vertex n y) := by
  have H := F.vertex_bounds m n x y
  have same (he : m = n) : T.h m ≤ dist (F.vertex m x) (F.vertex n y) := by
    subst n
    have ne : x ≠ y := by rintro rfl; exact hne rfl
    exact (T.sep m x hx y hy ne).trans H.1
  have mono : Monotone T.h := monotone_nat_of_le_succ (fun i => by
    linarith only [T.twice i, T.pos i])
  have jump {i j : ℕ} (hij : i < j) : T.h j ≤ 2*(T.z j-T.z i) := by
    have hj : T.z j = T.h j := if_neg (by omega)
    rw [hj]
    linarith only [(T.z_bounds i).2, T.twice i, mono (show i+1 ≤ j from hij)]
  rcases lt_trichotomy m n with hl | he | hg
  · rw [max_eq_right hl.le]
    linarith only [jump hl, (abs_le.mp H.2.1).1]
  · rw [max_eq_left he.ge]
    linarith only [same he, T.pos m]
  · rw [max_eq_left hg.le]
    linarith only [jump hg, (abs_le.mp H.2.1).2]

theorem sites_close
    (upper : ∀ (e : T.Edge) (t s : ℝ), dist (F.point e t) (F.point e s) ≤
      (3/2 : ℝ) * |t-s| * F.len e)
    (e : T.Edge) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (F.point e t) (T.a e : RealL2) ≤ 14*T.h (T.k e) ∧
    dist (F.point e t) (T.b e : RealL2) ≤ 14*T.h (T.k e) := by
  have offset (i : ℕ) (x : S) : dist (F.vertex i x) (x : RealL2) = T.z i := by
    rw [vertex, dist_eq_norm, add_sub_cancel_left, norm_smul, F.unitH, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (T.z_bounds i).1]
  have U := upper e t 0
  have V := upper e t 1
  rw [F.point_zero, sub_zero, abs_of_nonneg ht.1] at U
  rw [F.point_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at V
  have L := (F.edge_length e).1
  have hL : 0 ≤ F.len e := dist_nonneg
  have ha := dist_triangle (F.point e t) (F.vertex (T.k e) (T.a e)) (T.a e : RealL2)
  have hb := dist_triangle (F.point e t) (F.vertex (T.dest e) (T.b e)) (T.b e : RealL2)
  rw [offset] at ha hb
  obtain ⟨_,_,_,_,_,_,hz,_,_⟩ := T.data e
  constructor
  · linarith only [ha,U,L,mul_le_mul_of_nonneg_right ht.2 hL,(T.z_bounds (T.k e)).2,T.pos (T.k e)]
  · linarith only [hb,V,L,mul_nonneg ht.1 hL,hz]

theorem local_routes
    (W : RealL2 → RealL2 → ℝ → Prop)
    (budget : ∀ {x y : RealL2} {c d : ℝ}, W x y c → c ≤ d → W x y d)
    (edge : ∀ e, W (F.point e 0) (F.point e 1) ((3/2 : ℝ)*F.len e)) :
    (∀ i < T.L, ∀ x ∈ T.N i, ∃ y ∈ T.N (i+1), dist x y ≤ 2*T.h i ∧
      W (F.vertex i x) (F.vertex (i+1) y) (6*T.h i)) ∧
    (∀ i ≤ T.L, ∀ x ∈ T.N i, ∀ y ∈ T.N i, dist x y ≤ 8*T.h i →
      W (F.vertex i x) (F.vertex i y) (12*T.h i)) := by
  have along (e : T.Edge) :
      W (F.vertex (T.k e) (T.a e)) (F.vertex (T.dest e) (T.b e)) ((3/2 : ℝ)*F.len e) := by
    simpa only [F.point_zero, F.point_one] using edge e
  constructor
  · intro i hi x hx
    obtain ⟨y,hy,hd,e,hk,hdest,ha,hb,ht⟩ := T.parent_ends i hi x hx
    have w := along e
    have c := (F.edge_length e).2 ht
    rw [hk, hdest, ha, hb] at w
    rw [hk] at c
    exact ⟨y,hy,hd,budget w (by linarith only [c])⟩
  · intro i hi x hx y hy hd
    obtain ⟨e,hk,hdest,ha,hb⟩ := T.horizontal_ends i hi x y hx hy hd
    have w := along e
    have c := (F.edge_length e).1
    rw [hk, hdest, ha, hb] at w
    rw [hk] at c
    exact budget w (by linarith only [c])

end Tower.Frame
end NetGraphBuild
```
