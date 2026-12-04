```lean
namespace SplitComponents

variable {E B F : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

abbrev Fiber (p : E → B) (b : B) := {x : E // p x = b}

abbrev MarkedComponent (p : E → B) (x : E) :=
  ↥(connectedComponent (⟨x, rfl⟩ : Fiber p (p x)))

private theorem mapsComponent {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X → Y) (hh : Continuous h) (x : X) :
    Set.MapsTo h (connectedComponent x) (connectedComponent (h x)) := by
  intro y hy
  have hc : IsPreconnected (h '' connectedComponent x) :=
    isPreconnected_connectedComponent.image h hh.continuousOn
  exact hc.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩

private def componentEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (T : X ≃ₜ Y) (x : X) :
    ↥(connectedComponent x) ≃ₜ ↥(connectedComponent (T x)) :=
  T.subtype fun y => ⟨fun hy => mapsComponent T T.continuous x hy, fun hy => by
    simpa using mapsComponent T.symm T.symm.continuous (T x) hy⟩

private def chartFiber (p : E → B) (U : Set B) (T : ↥(p ⁻¹' U) ≃ₜ ↥U × F)
    (ht : ∀ z, (T z).1.val = p z.val) {b : B} (hb : b ∈ U) :
    Fiber p b ≃ₜ F := by
  let inU (x : Fiber p b) : ↥(p ⁻¹' U) :=
    ⟨x.val, show p x.val ∈ U from x.property.symm ▸ hb⟩
  let ins (z : F) : ↥U × F := (⟨b, hb⟩, z)
  have he (z : F) : p (T.symm (ins z)).val = b := by
    have h := ht (T.symm (ins z))
    rw [T.apply_symm_apply] at h
    exact h.symm
  let back (z : F) : Fiber p b := ⟨(T.symm (ins z)).val, he z⟩
  have h₁ : Continuous inU := continuous_subtype_val.subtype_mk _
  have h₂ : Continuous ins := continuous_const.prodMk continuous_id
  refine
    { toFun := fun x => (T (inU x)).2
      invFun := back
      continuous_toFun := continuous_snd.comp (T.continuous.comp h₁)
      continuous_invFun :=
        (continuous_subtype_val.comp (T.symm.continuous.comp h₂)).subtype_mk _
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    have hfst : (T (inU x)).1 = ⟨b, hb⟩ := Subtype.ext ((ht _).trans x.property)
    have hpair : ins (T (inU x)).2 = T (inU x) := Prod.ext hfst.symm rfl
    apply Subtype.ext
    change (T.symm (ins (T (inU x)).2)).val = x.val
    rw [hpair, T.symm_apply_apply]
    rfl
  · intro z
    have h : inU (back z) = T.symm (ins z) := Subtype.ext rfl
    change (T (inU (back z))).2 = z
    rw [h, T.apply_symm_apply]
    rfl

private def chartComponent (p : E → B) (U : Set B) (T : ↥(p ⁻¹' U) ≃ₜ ↥U × F)
    (ht : ∀ z, (T z).1.val = p z.val) (z : ↥(p ⁻¹' U)) :
    MarkedComponent p z.val ≃ₜ ↥(connectedComponent (T z).2) :=
  componentEquiv (chartFiber p U T ht z.property) (⟨z.val, rfl⟩ : Fiber p (p z.val))

-- Applied to the polynomial map over its good-value locus, local triviality
-- is the geometric input. Connectedness of the total space, not of a fiber,
-- then forces all fiber components to be homeomorphic.
theorem components_homeomorphic_of_local_products
    [PreconnectedSpace E] [LocallyConnectedSpace F] (p : E → B) (hp : Continuous p)
    (charts : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ T : ↥(p ⁻¹' U) ≃ₜ ↥U × F, ∀ z, (T z).1.val = p z.val)
    (x y : E) : Nonempty (MarkedComponent p x ≃ₜ MarkedComponent p y) := by
  let good (z : E) := Nonempty (MarkedComponent p x ≃ₜ MarkedComponent p z)
  have hlc : IsLocallyConstant good := by
    apply (IsLocallyConstant.iff_exists_open good).mpr
    intro a
    obtain ⟨U, hU, ha, T, ht⟩ := charts (p a)
    let a' : ↥(p ⁻¹' U) := ⟨a, ha⟩
    let W := (fun z : ↥(p ⁻¹' U) => (T z).2) ⁻¹' connectedComponent (T a').2
    have hW : IsOpen W := isOpen_connectedComponent.preimage (continuous_snd.comp T.continuous)
    refine ⟨Subtype.val '' W, (hU.preimage hp).isOpenMap_subtype_val W hW,
      ⟨a', mem_connectedComponent, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change (T z).2 ∈ connectedComponent (T a').2 at hz
    let H : MarkedComponent p z.val ≃ₜ MarkedComponent p a :=
      ((chartComponent p U T ht z).trans
        (Homeomorph.setCongr (connectedComponent_eq hz).symm)).trans
        (chartComponent p U T ht a').symm
    exact propext ⟨fun ⟨h⟩ => ⟨h.trans H⟩, fun ⟨h⟩ => ⟨h.trans H.symm⟩⟩
  have he : good y = good x := congrFun (hlc.eq_const x) y
  exact he.symm ▸ (show good x from ⟨Homeomorph.refl _⟩)

end SplitComponents
```
