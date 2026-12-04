```lean
namespace FibreSum

noncomputable section
open Set Filter
open scoped BigOperators Topology

def cwTensor {U J : Type} (u : U → ℝ) (y : J → ℝ) : U → J → ℝ :=
  fun a j => u a * y j

def cwForm {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (w : U → J → ℝ) : ℝ := ∑ a, glueQ Y (w a)

def cwEnergy {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (w : W) : ℝ := ∑ r, (V r x w)^2

structure CWWitness {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] (Q : X → Matrix J J ℝ) where
  W : Submodule ℝ (U → J → ℝ)
  V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ
  bound : ∀ x (w : W), cwEnergy V x w ≤ cwForm (Q x) w.val
  attain : ∀ x (y : J → ℝ), (∑ j, y j ^ 2) = 1 →
    ∃ (u : U → ℝ) (hm : cwTensor u y ∈ W),
      (∑ a, u a ^ 2) = 1 ∧ cwEnergy V x ⟨cwTensor u y, hm⟩ = glueQ (Q x) y

theorem cwEnergy_smul {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (c : ℝ) (w : W) :
    cwEnergy V x (c • w) = c^2 * cwEnergy V x w := by
  simp [cwEnergy, smul_eq_mul, mul_pow, Finset.mul_sum]

def cwMeet {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) :
    Submodule ℝ (A × B → J → ℝ) where
  carrier := {w | (∀ b, (fun a => w (a,b)) ∈ S) ∧ (∀ a, (fun b => w (a,b)) ∈ T)}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  add_mem' := fun hv hw =>
    ⟨fun b => S.add_mem (hv.1 b) (hw.1 b), fun a => T.add_mem (hv.2 a) (hw.2 a)⟩
  smul_mem' := fun c _ hv =>
    ⟨fun b => S.smul_mem c (hv.1 b), fun a => T.smul_mem c (hv.2 a)⟩

def cwLeft {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) (b : B) :
    cwMeet S T →ₗ[ℝ] S where
  toFun w := ⟨fun a => w.val (a,b), w.property.1 b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwRight {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) (a : A) :
    cwMeet S T →ₗ[ℝ] T where
  toFun w := ⟨fun b => w.val (a,b), w.property.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwPull {X E F : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (v : X →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : F →ₗ[ℝ] E) : X →ₗ[ℝ] F →ₗ[ℝ] ℝ where
  toFun x := (v x).comp g
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

def cwStack {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    {S : Submodule ℝ (A → J → ℝ)} {T : Submodule ℝ (B → J → ℝ)}
    (V : R → X →ₗ[ℝ] S →ₗ[ℝ] ℝ) (L : D → X →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    (B × R) ⊕ (A × D) → X →ₗ[ℝ] cwMeet S T →ₗ[ℝ] ℝ
  | .inl (b,r) => cwPull (V r) (cwLeft S T b)
  | .inr (a,d) => cwPull (L d) (cwRight S T a)

theorem cwEnergy_stack {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype A] [Fintype B] [Fintype R] [Fintype D]
    {S : Submodule ℝ (A → J → ℝ)} {T : Submodule ℝ (B → J → ℝ)}
    (V : R → X →ₗ[ℝ] S →ₗ[ℝ] ℝ) (L : D → X →ₗ[ℝ] T →ₗ[ℝ] ℝ)
    (x : X) (w : cwMeet S T) :
    cwEnergy (cwStack V L) x w =
      (∑ b, cwEnergy V x (cwLeft S T b w)) + ∑ a, cwEnergy L x (cwRight S T a w) := by
  classical
  simp [cwEnergy, Fintype.sum_sum_type, Fintype.sum_prod_type, cwStack, cwPull]

theorem cwForm_split {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ))
    (M N : Matrix J J ℝ) (w : cwMeet S T) :
    cwForm (M + N) w.val =
      (∑ b, cwForm M (cwLeft S T b w).val) + ∑ a, cwForm N (cwRight S T a w).val := by
  classical
  simp only [cwForm, Fintype.sum_prod_type, glueQ_add, Finset.sum_add_distrib]
  exact congrArg (fun z : ℝ => z + ∑ a, ∑ b, glueQ N (w.val (a,b)))
    (Finset.sum_comm (f := fun a b => glueQ M (w.val (a,b))))

def CWWitness.add {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype A] [Fintype B] [Fintype J] [Fintype R] [Fintype D]
    {Q P : X → Matrix J J ℝ}
    (s : CWWitness (U := A) (R := R) Q) (t : CWWitness (U := B) (R := D) P) :
    CWWitness (U := A × B) (R := (B × R) ⊕ (A × D)) (fun x => Q x + P x) := by
  classical
  refine ⟨cwMeet s.W t.W, cwStack s.V t.V, ?_, ?_⟩
  · intro x w
    rw [cwEnergy_stack, cwForm_split s.W t.W]
    exact add_le_add (Finset.sum_le_sum (fun b _ => s.bound x (cwLeft s.W t.W b w)))
      (Finset.sum_le_sum (fun a _ => t.bound x (cwRight s.W t.W a w)))
  · intro x y hy
    obtain ⟨u, hum, hu, heu⟩ := s.attain x y hy
    obtain ⟨v, hvm, hv, hev⟩ := t.attain x y hy
    let k : A × B → ℝ := fun z => u z.1 * v z.2
    have hl (b : B) :
        (fun a => cwTensor k y (a,b)) = v b • cwTensor u y := by
      funext a j
      change (u a * v b) * y j = v b * (u a * y j)
      ring
    have hr (a : A) :
        (fun b => cwTensor k y (a,b)) = u a • cwTensor v y := by
      funext b j
      change (u a * v b) * y j = u a * (v b * y j)
      ring
    have hm : cwTensor k y ∈ cwMeet s.W t.W :=
      ⟨fun b => hl b ▸ s.W.smul_mem (v b) hum,
       fun a => hr a ▸ t.W.smul_mem (u a) hvm⟩
    refine ⟨k, hm, ?_, ?_⟩
    · simp [k, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, hv, hu]
    · have hL (b : B) : cwLeft s.W t.W b ⟨cwTensor k y, hm⟩ =
          v b • (⟨cwTensor u y, hum⟩ : s.W) := Subtype.ext (hl b)
      have hR (a : A) : cwRight s.W t.W a ⟨cwTensor k y, hm⟩ =
          u a • (⟨cwTensor v y, hvm⟩ : t.W) := Subtype.ext (hr a)
      rw [cwEnergy_stack, glueQ_add]
      simp only [hL, hR, cwEnergy_smul, heu, hev, ← Finset.sum_mul, hv, hu, one_mul]

def CWWitness.ofEmbedding {X E U J R : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype U] [Fintype J] [Fintype R]
    {Q : X → Matrix J J ℝ}
    (K : E →ₗ[ℝ] (U → J → ℝ)) (hi : Function.Injective K)
    (V : R → X →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hb : ∀ x w, (∑ r, (V r x w)^2) ≤ cwForm (Q x) (K w))
    (ha : ∀ x (y : J → ℝ), (∑ j, y j^2) = 1 →
      ∃ (u : U → ℝ) (v : E), K v = cwTensor u y ∧
        (∑ i, u i^2) = 1 ∧ (∑ r, (V r x v)^2) = glueQ (Q x) y) :
    CWWitness (U := U) (R := R) Q := by
  let L : E ≃ₗ[ℝ] K.range := LinearEquiv.ofInjective K hi
  let B := fun r => cwPull (V r) L.symm.toLinearMap
  have hK (w : K.range) : K (L.symm w) = w.val :=
    congrArg Subtype.val (L.apply_symm_apply w)
  have he (x : X) (w : K.range) : cwEnergy B x w = ∑ r, (V r x (L.symm w))^2 := rfl
  refine ⟨K.range, B, ?_, ?_⟩
  · intro x w
    simpa only [he, hK] using hb x (L.symm w)
  · intro x y hy
    obtain ⟨u, v, hv, hu, hE⟩ := ha x y hy
    have hm : cwTensor u y ∈ K.range := ⟨v, hv⟩
    have hw : (⟨cwTensor u y, hm⟩ : K.range) = L v := Subtype.ext hv.symm
    exact ⟨u, hm, hu, by simpa only [he, hw, LinearEquiv.symm_apply_apply] using hE⟩

def CWWitness.scale {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] {Q : X → Matrix J J ℝ}
    (h : CWWitness (U := U) (R := R) Q) (c : ℝ) (hc : 0 ≤ c) :
    CWWitness (U := U) (R := R) (fun x => c • Q x) := by
  let V := fun r => Real.sqrt c • h.V r
  have he (x : X) (w : h.W) : cwEnergy V x w = c * cwEnergy h.V x w := by
    simp only [cwEnergy, V, LinearMap.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt hc, Finset.mul_sum]
  have hf (x : X) (w : h.W) : cwForm (c • Q x) w.val = c * cwForm (Q x) w.val := by
    simp only [cwForm, glueQ_smul, Finset.mul_sum]
  refine ⟨h.W, V, ?_, ?_⟩
  · intro x w
    rw [he, hf]
    exact mul_le_mul_of_nonneg_left (h.bound x w) hc
  · intro x y hy
    obtain ⟨u, hm, hu, huE⟩ := h.attain x y hy
    exact ⟨u, hm, hu, by rw [he, huE, glueQ_smul]⟩

section Has
variable {X J : Type} [AddCommGroup X] [Module ℝ X] [Fintype J]

def HasCW (Q : X → Matrix J J ℝ) : Prop :=
  ∃ (U R : Type) (fU : Fintype U) (fR : Fintype R),
    Nonempty (@CWWitness X U J R _ _ fU _ fR Q)

theorem hasCW_zero : HasCW (0 : X → Matrix J J ℝ) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, ⟨⟨⊤, fun _ => 0, ?_, ?_⟩⟩⟩
  · intro x w
    simp [cwEnergy, cwForm, glueQ]
  · intro x y _
    exact ⟨fun _ => 1, by trivial, by simp, by simp [cwEnergy, glueQ]⟩

theorem hasCW_add {Q P : X → Matrix J J ℝ} (h : HasCW Q) (g : HasCW P) :
    HasCW (Q + P) := by
  obtain ⟨A, R, fA, fR, ⟨s⟩⟩ := h
  obtain ⟨B, D, fB, fD, ⟨t⟩⟩ := g
  exact ⟨A × B, (B × R) ⊕ (A × D), inferInstance, inferInstance, ⟨s.add t⟩⟩

theorem hasCW_scale {Q : X → Matrix J J ℝ} (c : ℝ) (hc : 0 ≤ c) (h : HasCW Q) :
    HasCW (c • Q) := by
  obtain ⟨A, R, fA, fR, ⟨s⟩⟩ := h
  exact ⟨A, R, fA, fR, ⟨s.scale c hc⟩⟩

end Has

private theorem cwArg_mul (c : ℝ) :
    Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => c*t) := continuous_const.mul continuous_id
  simpa only [mul_zero] using h.tendsto 0

section Directions
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def cwDir (S : Set E) (hc : Convex ℝ S) (x : E) (hx : x ∈ S) : Submodule ℝ E where
  carrier := {v | ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S}
  zero_mem' := Eventually.of_forall (fun t => by simpa using hx)
  add_mem' := by
    intro u v hu hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ S at hu
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (u+v) ∈ S
    filter_upwards [(cwArg_mul 2).eventually hu, (cwArg_mul 2).eventually hv] with t h₁ h₂
    have hh := hc h₁ h₂ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) + 1/2 = 1)
    have he : (1/2:ℝ) • (x + (2*t) • u) + (1/2:ℝ) • (x + (2*t) • v) =
        x + t • (u+v) := by module
    exact he ▸ hh
  smul_mem' := by
    intro c v hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (c • v) ∈ S
    filter_upwards [(cwArg_mul c).eventually hv] with t ht
    simpa only [smul_smul, mul_comm t c] using ht

theorem cwDir_le_mix (S : Set E) (hc : Convex ℝ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1) :
    cwDir S hc y hy ≤ cwDir S hc (a • y + b • z) (hc hy hz ha.le hb hab) := by
  intro v hv
  change ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ S at hv
  change ∀ᶠ t : ℝ in 𝓝 0, (a • y + b • z) + t • v ∈ S
  filter_upwards [(cwArg_mul a⁻¹).eventually hv] with t ht
  have hh := hc ht hz ha.le hb hab
  have he : a • (y + (a⁻¹*t) • v) + b • z = (a • y + b • z) + t • v := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    abel
  exact he ▸ hh

theorem cwDir_chord (S : Set E) (hc : Convex ℝ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    y-z ∈ cwDir S hc (a • y + b • z) (hc hy hz ha.le hb.le hab) := by
  change ∀ᶠ t : ℝ in 𝓝 0, (a • y + b • z) + t • (y-z) ∈ S
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) hb] with t ht
  have hh := hc hy hz (by linarith [ht.1] : 0 ≤ a+t) (by linarith [ht.2] : 0 ≤ b-t)
    (by linarith : (a+t)+(b-t)=1)
  have he : (a+t) • y + (b-t) • z = (a • y + b • z) + t • (y-z) := by module
  exact he ▸ hh

private theorem cwDir_lt_stop (S : Set E) (hc : Convex ℝ S)
    {x y z v : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1)
    (he : a • y + b • z = x) (hv : v ∈ cwDir S hc x hx)
    (hstop : ∀ t : ℝ, 0 < t → y+t • v ∉ S) :
    cwDir S hc y hy < cwDir S hc x hx := by
  subst x
  apply lt_of_le_not_ge (cwDir_le_mix S hc hy hz ha hb hab)
  intro h
  have hh : ∀ᶠ t : ℝ in 𝓝 0, y+t • v ∈ S := h hv
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hm⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact hstop t ht hm

end Directions

theorem cwChord_endpoints {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {x v : E} (hx : x ∈ S) (hv0 : v ≠ 0)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S) :
    ∃ (p q : E) (a b : ℝ),
      p ∈ S ∧ q ∈ S ∧ 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • p + b • q = x ∧
      (∀ t : ℝ, 0 < t → p + t • v ∉ S) ∧
      (∀ t : ℝ, 0 < t → q + t • (-v) ∉ S) := by
  let f : ℝ → E := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨m, _, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩ continuous_norm.continuousOn
  let L : ℝ := (‖m‖ + ‖x‖) / ‖v‖
  have hL (t : ℝ) (ht : f t ∈ S) : t ∈ Icc (-L) L := by
    apply abs_le.mp
    apply (le_div_iff₀ (norm_pos_iff.mpr hv0)).2
    calc
      |t| * ‖v‖ = ‖f t - x‖ := by simp [f, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ‖m‖ + ‖x‖ := add_le_add ((isMaxOn_iff.mp hm) _ ht) le_rfl
  let T : Set ℝ := Icc (-L) L ∩ f ⁻¹' S
  have hT : IsCompact T := isCompact_Icc.inter_right (hS.isClosed.preimage hf)
  have memT (t : ℝ) : t ∈ T ↔ f t ∈ S := ⟨fun h => h.2, fun h => ⟨hL t h, h⟩⟩
  have hn : T.Nonempty := ⟨0, (memT 0).2 (by simpa [f] using hx)⟩
  obtain ⟨l, hl, hmin⟩ := hT.exists_isMinOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨u, hu, hmax⟩ := hT.exists_isMaxOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  have lo (t : ℝ) (ht : f t ∈ S) : l ≤ t := (isMinOn_iff.mp hmin) t ((memT t).2 ht)
  have hi (t : ℝ) (ht : f t ∈ S) : t ≤ u := (isMaxOn_iff.mp hmax) t ((memT t).2 ht)
  have hl0 : l < 0 := by
    have hh : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact (lo t hmem).trans_lt ht
  have hu0 : 0 < u := by
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact ht.trans_le (hi t hmem)
  have hd : 0 < u-l := sub_pos.mpr (hl0.trans hu0)
  let a := -l / (u-l)
  let b := u / (u-l)
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  have hz : a*u+b*l=0 := by
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  refine ⟨f u, f l, a, b, (memT u).1 hu, (memT l).1 hl,
    div_pos (neg_pos.mpr hl0) hd, div_pos hu0 hd, hab, ?_, ?_, ?_⟩
  · calc
      a • f u + b • f l = (a+b) • x + (a*u+b*l) • v := by
        simp only [f, smul_add, add_smul, smul_smul]
        abel
      _ = x := by rw [hab, hz, one_smul, zero_smul, add_zero]
  · intro t ht hbad
    have hmem : f (u+t) ∈ S := by simpa only [f, add_smul, add_assoc] using hbad
    linarith only [hi (u+t) hmem, ht]
  · intro t ht hbad
    have he : f (l-t) = f l + t • (-v) := by
      simp only [f, sub_eq_add_neg, add_smul, neg_smul, smul_neg, add_assoc]
    linarith only [lo (l-t) (he ▸ hbad), ht]

theorem cwCompact_extreme_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) (hc : Convex ℝ S) :
    S ⊆ convexHull ℝ (S.extremePoints ℝ) := by
  classical
  have hall : ∀ (n : ℕ) (x : E) (hx : x ∈ S), Module.finrank ℝ (cwDir S hc x hx) = n →
      x ∈ convexHull ℝ (S.extremePoints ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hn
      by_cases hstep : ∃ v : E, v ∈ cwDir S hc x hx ∧ v ≠ 0
      · obtain ⟨v, hv, hv0⟩ := hstep
        obtain ⟨p,q,a,b,hp,hq,ha,hb,hab,he,hpr,hql⟩ := cwChord_endpoints hS hx hv0 hv
        have h₁ := cwDir_lt_stop S hc hx hp hq ha hb.le hab he hv hpr
        have h₂ := cwDir_lt_stop S hc hx hq hp hb ha.le (by linarith : b+a=1)
          ((add_comm _ _).trans he) ((cwDir S hc x hx).neg_mem hv) hql
        have dp : Module.finrank ℝ (cwDir S hc p hp) < n := by
          rw [← hn]
          exact Submodule.finrank_lt_finrank_of_lt h₁
        have dq : Module.finrank ℝ (cwDir S hc q hq) < n := by
          rw [← hn]
          exact Submodule.finrank_lt_finrank_of_lt h₂
        rw [← he]
        exact (convex_convexHull ℝ _) (ih _ dp p hp rfl) (ih _ dq q hq rfl)
          ha.le hb.le hab
      · apply subset_convexHull ℝ _
        refine ⟨hx, ?_⟩
        intro y hy z hz hseg
        obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
        have hdir : y-z ∈ cwDir S hc x hx := by
          subst x
          exact cwDir_chord S hc hy hz ha hb hab
        by_contra hne
        apply hstep
        refine ⟨y-z, hdir, ?_⟩
        intro h0
        have hyz := sub_eq_zero.mp h0
        rw [← hyz, ← add_smul, hab, one_smul] at he
        exact hne he
  exact fun x hx => hall _ x hx rfl

theorem cwTraceBase_reduction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K S : Set E) (τ : E →L[ℝ] ℝ)
    (hK : IsClosed K) (hcK : Convex ℝ K)
    (hscale : ∀ (c : ℝ), 0 < c → ∀ x ∈ K, c • x ∈ K)
    (hpos : ∀ x ∈ K, x ≠ 0 → 0 < τ x)
    (h0 : (0 : E) ∈ S) (hcS : Convex ℝ S)
    (hSscale : ∀ (c : ℝ), 0 < c → ∀ x ∈ S, c • x ∈ S)
    (hext : ({x ∈ K | τ x = 1} : Set E).extremePoints ℝ ⊆ S) :
    K ⊆ S := by
  let B : Set E := {x ∈ K | τ x = 1}
  have hc : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨hcK hx.1 hy.1 ha hb hab, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2, mul_one, hab]
  let T := Metric.sphere (0 : E) 1 ∩ K
  let f : E → E := fun x => (τ x)⁻¹ • x
  have hT : IsCompact T := (isCompact_sphere (0 : E) 1).inter_right hK
  have hnorm {x : E} (hx : x ∈ T) : ‖x‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx.1
  have hτ {x : E} (hx : x ∈ T) : 0 < τ x := by
    apply hpos x hx.2
    intro he
    simpa [he] using hnorm hx
  have hcont : ContinuousOn f T :=
    (τ.continuous.continuousOn.inv₀ (fun _ hx => (hτ hx).ne')).smul continuousOn_id
  have heq : f '' T = B := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hscale _ (inv_pos.mpr (hτ hv)) v hv.2, by simp [f, (hτ hv).ne']⟩
    · rintro ⟨hx, hxτ⟩
      have hx0 : x ≠ 0 := by
        intro he
        simp [he] at hxτ
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨‖x‖⁻¹ • x, ⟨?_, hscale _ (inv_pos.mpr hn) x hx⟩, ?_⟩
      · simp [norm_smul, hn.ne']
      · simp [f, hxτ, smul_smul, hn.ne']
  have hB : IsCompact B := heq ▸ hT.image_of_continuousOn hcont
  have hinc : B ⊆ S := (cwCompact_extreme_hull B hB hc).trans (convexHull_min hext hcS)
  intro x hx
  by_cases hz : x = 0
  · simpa only [hz] using h0
  have hp := hpos x hx hz
  have hn : (τ x)⁻¹ • x ∈ S := hinc ⟨hscale _ (inv_pos.mpr hp) x hx, by simp [hp.ne']⟩
  simpa only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using hSscale _ hp _ hn

abbrev cwCoeff (I J : Type) := I → I → J → J → ℝ

def cwEval {I J : Type} [Fintype I] :
    cwCoeff I J →ₗ[ℝ] (I → ℝ) → Matrix J J ℝ where
  toFun H x a b := glueQ (fun i j => H i j a b) x
  map_add' H G := by
    funext x a b
    exact glueQ_add (fun i j => H i j a b) (fun i j => G i j a b) x
  map_smul' c H := by
    funext x a b
    exact glueQ_smul c (fun i j => H i j a b) x

def cwTrace {I J : Type} [Fintype I] [Fintype J] : cwCoeff I J →ₗ[ℝ] ℝ where
  toFun H := ∑ i, ∑ a, H i i a a
  map_add' H G := by simp [Finset.sum_add_distrib]
  map_smul' c H := by simp [smul_eq_mul, Finset.mul_sum]

def cwCoeffCone (I J : Type) [Fintype I] [Fintype J] : Set (cwCoeff I J) :=
  {H | (∀ i j a b, H i j a b = H j i a b) ∧
       (∀ i j a b, H i j a b = H i j b a) ∧
       ∀ x y, 0 ≤ glueQ (cwEval H x) y}

theorem cwUnit_test {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) (i : I) :
    glueQ M (fun k => if k = i then 1 else 0) = M i i := by
  simp [glueQ, ite_mul, mul_ite]

theorem cwScalar_vanish {I : Type} [Fintype I] (M : Matrix I I ℝ)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ y, 0 ≤ glueQ M y) (hd : ∀ i, M i i = 0) :
    ∀ i j, M i j = 0 := by
  classical
  intro i j
  have h₁ := hp (fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0))
  have h₂ := hp (fun k => (if k=i then 1 else 0) - (if k=j then 1 else 0))
  simp [glueQ, mul_add, add_mul, mul_ite, ite_mul, Finset.sum_add_distrib, hd] at h₁
  simp [glueQ, mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib, hd] at h₂
  linarith only [h₁, h₂, hs i j]

theorem cwTrace_positive {I J : Type} [Fintype I] [Fintype J]
    (H : cwCoeff I J) (hH : H ∈ cwCoeffCone I J) (hne : H ≠ 0) : 0 < cwTrace H := by
  classical
  obtain ⟨hsI, hsJ, hp⟩ := hH
  have hQdiag (x : I → ℝ) (a : J) : 0 ≤ cwEval H x a a := by
    simpa only [cwUnit_test] using hp x (fun k => if k=a then 1 else 0)
  have hdiag (i : I) (a : J) : 0 ≤ H i i a a := by
    have hh := hQdiag (fun k => if k=i then 1 else 0) a
    change 0 ≤ glueQ (fun k l => H k l a a) (fun k => if k=i then 1 else 0) at hh
    simpa [glueQ, ite_mul, mul_ite] using hh
  have hi (i : I) : 0 ≤ ∑ a, H i i a a := Finset.sum_nonneg fun a _ => hdiag i a
  have hnon : 0 ≤ cwTrace H := Finset.sum_nonneg fun i _ => hi i
  apply lt_of_le_of_ne hnon
  intro he
  apply hne
  change 0 = ∑ i, ∑ a, H i i a a at he
  have hd0 (i : I) (a : J) : H i i a a = 0 := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun b => H i i b b)
      (fun b _ => hdiag i b) (Finset.mem_univ a)
    have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun k => ∑ b, H k k b b)
      (fun k _ => hi k) (Finset.mem_univ i)
    exact le_antisymm ((h₁.trans h₂).trans he.ge) (hdiag i a)
  have haa (a : J) : ∀ i j, H i j a a = 0 :=
    cwScalar_vanish (fun i j => H i j a a) (fun i j => hsI i j a a)
      (fun x => hQdiag x a) (fun i => hd0 i a)
  have hzero (x : I → ℝ) : ∀ a b, cwEval H x a b = 0 := by
    refine cwScalar_vanish _ ?_ (hp x) ?_
    · intro a b
      exact congrArg (fun M : Matrix I I ℝ => glueQ M x)
        (funext fun i => funext fun j => hsJ i j a b)
    · intro a
      change glueQ (fun i j => H i j a a) x = 0
      simp [glueQ, haa]
  funext i j a b
  refine cwScalar_vanish (fun k l => H k l a b) (fun k l => hsI k l a b) ?_ ?_ i j
  · intro x
    exact (hzero x a b).ge
  · intro k
    have hh := hzero (fun l => if l=k then 1 else 0) a b
    change glueQ (fun p q => H p q a b) (fun l => if l=k then 1 else 0) = 0 at hh
    simpa [glueQ, ite_mul, mul_ite] using hh

private theorem cwClosedAll {E D : Type} [TopologicalSpace E]
    (p : D → E → Prop) (h : ∀ i, IsClosed {z : E | p i z}) :
    IsClosed {z : E | ∀ i, p i z} := by
  have he : {z : E | ∀ i, p i z} = ⋂ i, {z : E | p i z} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter h

theorem cwCoeffCone_closed (I J : Type) [Fintype I] [Fintype J] :
    IsClosed (cwCoeffCone I J) := by
  have hI : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H j i a b} := by
    refine cwClosedAll _ (fun i => cwClosedAll _ (fun j =>
      cwClosedAll _ (fun a => cwClosedAll _ (fun b => ?_))))
    apply isClosed_eq <;> fun_prop
  have hJ : IsClosed {H : cwCoeff I J | ∀ i j a b, H i j a b = H i j b a} := by
    refine cwClosedAll _ (fun i => cwClosedAll _ (fun j =>
      cwClosedAll _ (fun a => cwClosedAll _ (fun b => ?_))))
    apply isClosed_eq <;> fun_prop
  have hQ : IsClosed {H : cwCoeff I J | ∀ x y, 0 ≤ glueQ (cwEval H x) y} := by
    refine cwClosedAll _ (fun x => cwClosedAll _ (fun y => ?_))
    apply isClosed_le continuous_const
    change Continuous (fun H : cwCoeff I J =>
      ∑ a, ∑ b, y a * (∑ i, ∑ j, x i * H i j a b * x j) * y b)
    fun_prop
  exact hI.inter (hJ.inter hQ)

theorem cwCoeffCone_add {I J : Type} [Fintype I] [Fintype J]
    {H G : cwCoeff I J} (h : H ∈ cwCoeffCone I J) (g : G ∈ cwCoeffCone I J) :
    H + G ∈ cwCoeffCone I J := by
  refine ⟨fun i j a b => congrArg₂ (· + ·) (h.1 i j a b) (g.1 i j a b),
    fun i j a b => congrArg₂ (· + ·) (h.2.1 i j a b) (g.2.1 i j a b), ?_⟩
  intro x y
  rw [map_add]
  change 0 ≤ glueQ (cwEval H x + cwEval G x) y
  rw [glueQ_add]
  exact add_nonneg (h.2.2 x y) (g.2.2 x y)

theorem cwCoeffCone_scale {I J : Type} [Fintype I] [Fintype J]
    (c : ℝ) (hc : 0 ≤ c) {H : cwCoeff I J} (h : H ∈ cwCoeffCone I J) :
    c • H ∈ cwCoeffCone I J := by
  refine ⟨fun i j a b => congrArg (c * ·) (h.1 i j a b),
    fun i j a b => congrArg (c * ·) (h.2.1 i j a b), ?_⟩
  intro x y
  rw [map_smul]
  change 0 ≤ glueQ (c • cwEval H x) y
  rw [glueQ_smul]
  exact mul_nonneg hc (h.2.2 x y)

theorem cwCoeffCone_convex (I J : Type) [Fintype I] [Fintype J] :
    Convex ℝ (cwCoeffCone I J) := by
  intro _ h _ g a b ha hb _
  exact cwCoeffCone_add (cwCoeffCone_scale a ha h) (cwCoeffCone_scale b hb g)

theorem cwCoeff_extreme_iff (I J : Type) [Fintype I] [Fintype J] :
    (∀ H ∈ cwCoeffCone I J, HasCW (cwEval H)) ↔
      (∀ H ∈ ({H ∈ cwCoeffCone I J | cwTrace H = 1} : Set (cwCoeff I J)).extremePoints ℝ,
        HasCW (cwEval H)) := by
  constructor
  · intro hall H hH
    exact hall H hH.1.1
  · intro hext
    let S : Set (cwCoeff I J) := {H | HasCW (cwEval H)}
    let τ : cwCoeff I J →L[ℝ] ℝ :=
      ⟨cwTrace, (cwTrace (I := I) (J := J)).continuous_of_finiteDimensional⟩
    have h0 : (0 : cwCoeff I J) ∈ S := by
      change HasCW (cwEval (0 : cwCoeff I J))
      rw [map_zero]
      exact hasCW_zero
    have hs (c : ℝ) (hc : 0 ≤ c) (H : cwCoeff I J) (h : H ∈ S) : c • H ∈ S := by
      change HasCW (cwEval (c • H))
      rw [map_smul]
      exact hasCW_scale c hc h
    have hconv : Convex ℝ S := by
      intro H hH G hG a b ha hb _
      change HasCW (cwEval (a • H + b • G))
      rw [map_add]
      exact hasCW_add (hs a ha H hH) (hs b hb G hG)
    have hinc := cwTraceBase_reduction (cwCoeffCone I J) S τ (cwCoeffCone_closed I J)
      (cwCoeffCone_convex I J) (fun c hc _ h => cwCoeffCone_scale c hc.le h)
      (fun H hH hn => cwTrace_positive H hH hn) h0 hconv
      (fun c hc H h => hs c hc.le H h) (fun {H} hH => hext H hH)
    exact fun H hH => hinc hH

end
end FibreSum
```
