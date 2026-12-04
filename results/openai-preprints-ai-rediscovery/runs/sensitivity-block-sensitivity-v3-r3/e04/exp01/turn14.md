```lean
namespace WeightedAmp

noncomputable def compose {I J : Type} (g : (I → Bool) → Bool)
    (f : (J → Bool) → Bool) (x : I × J → Bool) : Bool :=
  g (fun i => f (fun j => x (i,j)))

structure ZeroPack {I : Type} (f : (I → Bool) → Bool) (T : Type) where
  B : T → Finset I
  base : f (fun _ => false) = false
  edge : ∀ t, f (flip (fun _ => false) (B t)) = true
  apart : ∀ s t, s ≠ t → Disjoint (B s) (B t)

namespace ZeroPack

variable {I J S T : Type} {g : (I → Bool) → Bool} {f : (J → Bool) → Bool}

theorem nonempty (p : ZeroPack g S) (s : S) : (p.B s).Nonempty := by
  classical
  by_contra! h
  have he := p.edge s
  rw [h] at he
  have hz : flip (fun _ : I => false) ∅ = fun _ => false := by
    funext j
    simp [flip]
  rw [hz, p.base] at he
  contradiction

noncomputable def prod (p : ZeroPack g S) (q : ZeroPack f T) :
    ZeroPack (compose g f) (S × T) where
  B := fun st => p.B st.1 ×ˢ q.B st.2
  base := by simp [compose, q.base, p.base]
  edge := by
    rintro ⟨s,t⟩
    change g (fun i => f (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j))) = true
    rw [← p.edge s]
    apply congrArg g
    funext i
    by_cases h : i ∈ p.B s
    · have hrow : (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j)) =
          flip (fun _ => false) (q.B t) := by
        funext j
        simp [flip, h]
      rw [hrow, q.edge]
      simp [flip, h]
    · have hrow : (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j)) =
          fun _ => false := by
        funext j
        simp [flip, h]
      rw [hrow, q.base]
      simp [flip, h]
  apart := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h₁ h₂
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
    by_cases h : a = c
    · exact Finset.disjoint_left.mp (q.apart b d (fun e => hn (Prod.ext h e))) hb hd
    · exact Finset.disjoint_left.mp (p.apart a c h) ha hc

theorem lower [Fintype I] [Fintype S] (p : ZeroPack g S) :
    Fintype.card S ≤ blockSensitivity g := by
  classical
  let bs := Finset.univ.image p.B
  have mem (A : Finset I) : A ∈ bs ↔ ∃ t, p.B t = A := by simp [bs]
  have inj : Function.Injective p.B := by
    intro s t e
    by_contra hn
    obtain ⟨a,hs⟩ := p.nonempty s
    exact Finset.disjoint_left.mp (p.apart s t hn) hs (e ▸ hs)
  have hc : bs.card = Fintype.card S := by simp [bs, Finset.card_image_of_injective _ inj]
  have dis : ∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B := by
    intro A hA B hB hn
    obtain ⟨s,rfl⟩ := (mem A).mp hA
    obtain ⟨t,rfl⟩ := (mem B).mp hB
    exact p.apart s t (fun h => hn (congrArg _ h))
  have sens : ∀ B ∈ bs, B.Nonempty ∧ g (flip (fun _ => false) B) ≠ g (fun _ => false) := by
    intro B hB
    obtain ⟨t,rfl⟩ := (mem B).mp hB
    simp [p.nonempty, p.edge, p.base]
  calc
    _ = bs.card := hc.symm
    _ ≤ blockSensitivityAt g (fun _ => false) := by
      unfold blockSensitivityAt
      exact le_trans (by rw [if_pos ⟨dis,sens⟩] : bs.card ≤
        (if (∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B) ∧
          (∀ B ∈ bs, B.Nonempty ∧ g (flip (fun _ => false) B) ≠ g (fun _ => false))
        then bs.card else 0)) (Finset.le_sup (Finset.mem_univ bs))
    _ ≤ _ := Finset.le_sup (f := blockSensitivityAt g) (Finset.mem_univ _)

noncomputable def transport (p : ZeroPack g S) (e : I ≃ J) :
    ZeroPack (fun y : J → Bool => g (y ∘ e)) S where
  B := fun t => (p.B t).map e.toEmbedding
  base := p.base
  edge := by
    intro t
    rw [← p.edge t]
    apply congrArg g
    funext i
    simp [Function.comp_def, flip]
  apart := by
    intro s t hn
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp h₂
    exact Finset.disjoint_left.mp (p.apart s t hn) ha (e.injective eq ▸ hb)

def reindex (p : ZeroPack g S) (e : T ≃ S) : ZeroPack g T where
  B := p.B ∘ e
  base := p.base
  edge := fun t => p.edge (e t)
  apart := fun s t hn => p.apart _ _ (fun h => hn (e.injective h))

end ZeroPack

theorem transport_local {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (g : (I → Bool) → Bool) (y : J → Bool) :
    sensitivityAt (fun z : J → Bool => g (z ∘ e)) y = sensitivityAt g (y ∘ e) := by
  classical
  let ds := Finset.univ.filter fun i => g (flip (y ∘ e) {i}) ≠ g (y ∘ e)
  have eq (i : I) : flip y {e i} ∘ e = flip (y ∘ e) {i} := by
    funext k
    simp [flip]
  have sites : (Finset.univ.filter fun j => g (flip y {j} ∘ e) ≠ g (y ∘ e)) =
      ds.map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [ds, eq]
  unfold sensitivityAt
  rw [sites, Finset.card_map]

theorem levels {n m : ℕ} (g : (Fin n → Bool) → Bool) (p : ZeroPack g (Fin m))
    (w : Bool → ℝ) (A L : ℝ) (unit : ∀ b, 1 ≤ A * w b)
    (step : ∀ d (f : (Fin d → Bool) → Bool) k,
      (∀ z, (sensitivityAt f z : ℝ) ≤ A * L^k * w (f z)) →
      ∀ x, (sensitivityAt (compose g f) x : ℝ) ≤ A * L^(k+1) * w (compose g f x))
    (k : ℕ) :
    ∃ d (f : (Fin d → Bool) → Bool), Nonempty (ZeroPack f (Fin (m^k))) ∧
      ∀ z, (sensitivityAt f z : ℝ) ≤ A * L^k * w (f z) := by
  classical
  induction k with
  | zero =>
    let f (z : Fin 1 → Bool) := z 0
    have pack : ZeroPack f (Fin (m^0)) := {
      B := fun _ => {0}
      base := rfl
      edge := by simp [f, flip]
      apart := by simp }
    refine ⟨1, f, ⟨pack⟩, fun z => ?_⟩
    have le : sensitivityAt f z ≤ 1 := by
      unfold sensitivityAt
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 1)))
        (p := fun i => f (flip z {i}) ≠ f z)
    simpa using le_trans (by exact_mod_cast le : (sensitivityAt f z : ℝ) ≤ 1) (unit (f z))
  | succ k ih =>
    obtain ⟨d,f,⟨q⟩,hf⟩ := ih
    let e : (Fin n × Fin d) ≃ Fin (n*d) := finProdFinEquiv
    have pack := ((p.prod q).transport e).reindex
      (finProdFinEquiv.symm : Fin (m * m^k) ≃ Fin m × Fin (m^k))
    refine ⟨n*d, fun y => compose g f (y ∘ e), ?_, fun y => ?_⟩
    · rw [pow_succ']
      exact ⟨pack⟩
    · rw [transport_local e (compose g f)]
      exact step d f k hf _

#check pow_unbounded_of_one_lt
#check Finset.card_filter_le
#check one_lt_div
#check div_pow

end WeightedAmp
```
