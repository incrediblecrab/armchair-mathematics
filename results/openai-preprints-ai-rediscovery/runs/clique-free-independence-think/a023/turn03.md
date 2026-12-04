```lean
namespace TemplateAxes

abbrev Vertex (B F : Type*) := B × F × F

variable {B F I A : Type*} [Field F]

def line (b : B → F) (d : F) (x : Vertex B F) : F × F :=
  (x.2.1 - d * b x.1, x.2.2 - d^2 * b x.1)

def point (b : B → F) (d : F) (l : F × F) (u : B) : Vertex B F :=
  (u, l.1 + d * b u, l.2 + d^2 * b u)

@[simp] theorem line_point (b : B → F) (d : F) (l : F × F) (u : B) :
    line b d (point b d l u) = l := by
  rcases l with ⟨s,t⟩
  simp [line, point]

@[simp] theorem point_line (b : B → F) (d : F) (x : Vertex B F) :
    point b d (line b d x) x.1 = x := by
  rcases x with ⟨u,s,t⟩
  simp [line, point]

private theorem line_step {b : B → F} {d : F} {x y : Vertex B F}
    (h : line b d x = line b d y) : Problem.IncidenceAxes.Step b d x y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only [line] at h₁ h₂
  constructor
  · linear_combination -h₁
  · linear_combination -h₂

private theorem unique_axis {b : B → F} (hb : Function.Injective b)
    {i j : F} {x y : Vertex B F} (hne : x ≠ y)
    (hi : line b i x = line b i y) (hj : line b j x = line b j y) : i = j := by
  have hn : b y.1 - b x.1 ≠ 0 := by
    intro hz
    have he : x.1 = y.1 := hb (sub_eq_zero.mp hz).symm
    apply hne
    calc
      x = point b i (line b i x) x.1 := (point_line _ _ _).symm
      _ = point b i (line b i y) y.1 := by rw [hi, he]
      _ = y := point_line _ _ _
  have u := line_step hi
  have v := line_step hj
  have e : (i-j) * (b y.1 - b x.1) = 0 := by
    linear_combination v.1 - u.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hn)

def graph (H : SimpleGraph A) (b : B → F) (d : I → F)
    (f : Vertex B F → I → A) : SimpleGraph (Vertex B F) where
  Adj x y := ∃ i, line b (d i) x = line b (d i) y ∧ H.Adj (f x i) (f y i)
  symm := by
    first | constructor; intro x y h | intro x y h
    obtain ⟨i, hi, ha⟩ := h
    exact ⟨i, hi.symm, ha.symm⟩
  loopless := by
    first | constructor; intro x h | intro x h
    obtain ⟨i, _, ha⟩ := h
    exact ha.ne rfl

theorem graph_cliqueFree (H : SimpleGraph A) {b : B → F} {d : I → F}
    (hb : Function.Injective b) (hd : Function.Injective d)
    (f : Vertex B F → I → A) {r : ℕ} (hr : 2 ≤ r) (hH : H.CliqueFree r) :
    (graph H b d f).CliqueFree r := by
  classical
  intro S hS
  have hcard : S.card = r := hS.2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨i, hi, _⟩ := hS.1 hx hy hxy
  have hline (z : Vertex B F) (hz : z ∈ S) :
      line b (d i) x = line b (d i) z := by
    by_cases ex : x = z
    · rw [ex]
    by_cases ey : y = z
    · exact ey ▸ hi
    obtain ⟨j, hj, _⟩ := hS.1 hx hz ex
    obtain ⟨k, hk, _⟩ := hS.1 hy hz ey
    rcases Problem.IncidenceAxes.triangle_axes hb
        (line_step hi) (line_step hj) (line_step hk) hxy with e | e
    · simpa only [e] using hj
    · exact hi.trans (by simpa only [e] using hk)
  have hadj {u v : Vertex B F} (hu : u ∈ S) (hv : v ∈ S) (hn : u ≠ v) :
      H.Adj (f u i) (f v i) := by
    obtain ⟨j, hj, ha⟩ := hS.1 hu hv hn
    have e : j = i := hd (unique_axis hb hn hj ((hline u hu).symm.trans (hline v hv)))
    exact e ▸ ha
  have himage : H.IsNClique r (S.image (fun z => f z i)) := by
    constructor
    · intro u hu v hv hne
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact hadj hz hw (fun e => hne (congrArg (fun t => f t i) e))
    · calc
        _ = S.card := Finset.card_image_of_injOn (by
          intro z hz w hw e
          by_contra hn
          exact (hadj hz hw hn).ne e)
        _ = r := hcard
  first | exact hH _ himage | exact hH himage

/-- An exact decomposition of the ordered edges. In particular, counting edges
line by line costs no multiplicity factor, even for unbalanced labellings. -/
noncomputable def dartEquiv (H : SimpleGraph A) {b : B → F} {d : I → F}
    (hb : Function.Injective b) (hd : Function.Injective d) (f : Vertex B F → I → A) :
    (Σ p : I × (F × F), {uv : B × B //
      H.Adj (f (point b (d p.1) p.2 uv.1) p.1)
            (f (point b (d p.1) p.2 uv.2) p.1)}) ≃
      {xy : Vertex B F × Vertex B F // (graph H b d f).Adj xy.1 xy.2} := by
  let send (q : Σ p : I × (F × F), {uv : B × B //
      H.Adj (f (point b (d p.1) p.2 uv.1) p.1)
            (f (point b (d p.1) p.2 uv.2) p.1)}) :
      {xy : Vertex B F × Vertex B F // (graph H b d f).Adj xy.1 xy.2} :=
    ⟨(point b (d q.1.1) q.1.2 q.2.val.1, point b (d q.1.1) q.1.2 q.2.val.2),
      ⟨q.1.1, by simp, q.2.property⟩⟩
  apply Equiv.ofBijective send
  constructor
  · rintro ⟨⟨i,l⟩,⟨⟨u,v⟩,huv⟩⟩ ⟨⟨j,m⟩,⟨⟨s,t⟩,hst⟩⟩ e
    have ep := congrArg Subtype.val e
    change (point b (d i) l u, point b (d i) l v) =
      (point b (d j) m s, point b (d j) m t) at ep
    have ex := congrArg Prod.fst ep
    have ey := congrArg Prod.snd ep
    change point b (d i) l u = point b (d j) m s at ex
    change point b (d i) l v = point b (d j) m t at ey
    have hn : point b (d i) l u ≠ point b (d i) l v :=
      fun h => huv.ne (congrArg (fun x => f x i) h)
    have hj : line b (d j) (point b (d i) l u) =
        line b (d j) (point b (d i) l v) := by rw [ex, ey]; simp
    have hij : i = j := hd (unique_axis hb hn (by simp) hj)
    subst j
    have hl : l = m := by simpa only [line_point] using congrArg (line b (d i)) ex
    subst m
    have eu : u = s := congrArg Prod.fst ex
    have ev : v = t := congrArg Prod.fst ey
    subst s
    subst t
    rfl
  · rintro ⟨⟨x,y⟩,h⟩
    obtain ⟨i, hi, ha⟩ := h
    let l := line b (d i) x
    have ex : point b (d i) l x.1 = x := point_line _ _ _
    have ey : point b (d i) l y.1 = y := by
      dsimp only [l]
      rw [hi, point_line]
    refine ⟨⟨(i,l), ⟨(x.1,y.1), ?_⟩⟩, ?_⟩
    · change H.Adj (f (point b (d i) l x.1) i) (f (point b (d i) l y.1) i)
      rwa [ex, ey]
    · apply Subtype.ext
      change (point b (d i) l x.1, point b (d i) l y.1) = (x,y)
      rw [ex, ey]

end TemplateAxes
```
