```lean
namespace PlanarSquared

theorem scale_surplus (m : ℕ) (hm : 2 ≤ m) (M : ℝ) :
    ∃ t K : ℕ, K = (m*m-1)^t ∧ 1 ≤ K ∧ M*(K : ℝ) < ((m : ℝ)^t)^2 := by
  let b := m*m-1
  have large : 1 < m*m := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul hm hm)
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : (b : ℝ)+1 = (m : ℝ)^2 := by
    rw [sq]
    exact_mod_cast (show b+1 = m*m by dsimp [b]; omega)
  have base : 1 < (m : ℝ)^2 / (b : ℝ) :=
    (lt_div_iff₀ hb').mpr (by linarith only [he])
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M base
  rw [div_pow] at ht
  have H := (lt_div_iff₀ (pow_pos hb' t)).mp ht
  refine ⟨t, b^t, rfl, pow_pos hb t, ?_⟩
  simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm 2 t] using H

def chainClasses (X : Type*) [PseudoMetricSpace X] (r : ℝ) : Setoid X where
  r x y := Relation.ReflTransGen (fun u v : X => dist v u ≤ r) x y ∧
    Relation.ReflTransGen (fun u v : X => dist v u ≤ r) y x
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2,h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

theorem chainClasses_near {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (x y : X) (H : dist x y ≤ r) : (chainClasses X r).r x y :=
  ⟨.single (by rwa [dist_comm y x]), .single H⟩

private theorem chain_rep {X : Type*} [PseudoMetricSpace X] {r : ℝ} {x y : X}
    (H : Relation.ReflTransGen (fun u v : X => dist v u ≤ r) x y) :
    ∃ (n : ℕ) (w : ℕ → X), w 0 = x ∧ w n = y ∧
      ∀ i < n, dist (w (i+1)) (w i) ≤ r := by
  induction H with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
  | @tail y z _ hz ih =>
    obtain ⟨n,w,h0,hn,step⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then w i else z, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases hj : i < n
    · simpa only [if_pos (show i+1 ≤ n from hj), if_pos hj.le] using step i hj
    · have he : i = n := by omega
      subst i
      simpa [hn] using hz

theorem planar_scale_parameters {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (m : ℕ) (hm : 2 ≤ m)
    (packing : ∀ (t k : ℕ) (v : Fin k → X) (a b h : ℝ), 0 < h →
      (∀ i, a ≤ p (v i) ∧ p (v i) < a + (m : ℝ)^t*h ∧
        b ≤ q (v i) ∧ q (v i) < b + (m : ℝ)^t*h) →
      (∀ i j, i ≠ j → 2*h^2 < dist (v i) (v j)) → k ≤ (m*m-1)^t)
    (barrier : ∀ (t K : ℕ), K = (m*m-1)^t →
      4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2 →
      ∀ (w : ℕ → X) (h : ℝ), 0 < h → ∀ n : ℕ,
      (∀ i < n, dist (w (i+1)) (w i) ≤ h^2) →
      dist (w n) (w 0) < 4*(K : ℝ)*h^2) :
    ∃ (C B : ℝ) (N : ℕ), 0 < C ∧ 1 < B ∧ 2*(N : ℝ) ≤ B ∧
      (∀ r > 0, ∀ x y, (chainClasses X r).r x y → dist x y ≤ C*r) ∧
      (∀ r > 0, ∀ k : ℕ, ∀ v : Fin k → X,
        (∀ i j, dist (v i) (v j) ≤ C*(B*r)) →
        (∀ i j, i ≠ j → r < dist (v i) (v j)) → k ≤ N) := by
  obtain ⟨t,K,hK,hK1,fit⟩ := scale_surplus m hm (20*L)
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have fit' : 4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2 := by
    nlinarith only [fit, mul_nonneg hL (sub_nonneg.mpr hk)]
  let C := 4*(K : ℝ)
  have hC : 0 < C := by dsimp [C]; linarith only [hk]
  obtain ⟨u,N,hN,hN1,wide⟩ := scale_surplus m hm (16*L*C)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let B := 2*(N : ℝ)
  refine ⟨C,B,N,hC,by dsimp [B]; linarith only [hN'],le_rfl,?_,?_⟩
  · intro r hr x y he
    obtain ⟨n,w,h0,hn,steps⟩ := chain_rep he.1
    have hs := Real.sq_sqrt hr.le
    have H := barrier t K hK fit' w (Real.sqrt r) (Real.sqrt_pos.mpr hr) n
      (fun i hi' => by rw [hs]; exact steps i hi')
    rw [hs,hn,h0,dist_comm y x] at H
    exact H.le
  · intro r hr k v hd sep
    by_cases hk0 : k = 0
    · simp [hk0]
    let o := v ⟨0,Nat.pos_of_ne_zero hk0⟩
    let h := Real.sqrt (r/2)
    have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
    have hh2 : h^2 = r/2 := Real.sq_sqrt (by positivity)
    let s := (m : ℝ)^u*h
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hs : 0 < s := by dsimp [s]; positivity
    have width : 4*L*(C*(B*r)) < s^2 := by
      have W := mul_lt_mul_of_pos_right wide hr
      dsimp [s,B]
      rw [mul_pow, hh2]
      nlinarith only [W]
    have coord (z : ℝ) (hz : 4*z^2 < s^2) : -(s/2) < z ∧ z < s/2 := by
      constructor
      · by_contra! hn
        have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2)
          (show s/2 ≤ -z by linarith only [hn]) 2
        nlinarith only [T,hz]
      · by_contra! hn
        have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2) hn 2
        nlinarith only [T,hz]
    apply le_trans (b := (m*m-1)^u) _ hN.ge
    apply packing u k v (p o-s/2) (q o-s/2) h hh
    · intro i
      have E := (hi (v i) o).trans (mul_le_mul_of_nonneg_left (hd i ⟨0,_⟩) hL)
      have P := coord (p (v i)-p o) (by nlinarith only [E,width,sq_nonneg (q (v i)-q o)])
      have Q := coord (q (v i)-q o) (by nlinarith only [E,width,sq_nonneg (p (v i)-p o)])
      change p o-s/2 ≤ p (v i) ∧ p (v i) < p o-s/2+s ∧
        q o-s/2 ≤ q (v i) ∧ q (v i) < q o-s/2+s
      exact ⟨by linarith only [P.1], by linarith only [P.2],
        by linarith only [Q.1], by linarith only [Q.2]⟩
    · intro i j hij
      rw [hh2]
      linarith only [sep i j hij]

end PlanarSquared
```
