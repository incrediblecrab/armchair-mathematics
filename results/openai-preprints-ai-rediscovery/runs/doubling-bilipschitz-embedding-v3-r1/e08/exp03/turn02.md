```lean
namespace AbelianOrbit

variable {G : Type*} [NormedAddCommGroup G]

def Covers (G : Type*) [NormedAddCommGroup G] (b : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : Finset G, C.card ≤ b ∧
    ∀ x : G, ‖x‖ < 2*r → ∃ c ∈ C, ‖x-c‖ < r

private theorem increment_coeff (q : ℕ) (hq : 0 < q) (hexp : ∀ x : G, q • x = 0)
    (C : Finset G) (f : G → ℕ) (hf : ∀ i ∈ C, f i < q) (c : G) (hc : c ∈ C) :
    ∃ g : G → ℕ, (∀ i ∈ C, g i < q) ∧
      (∑ i ∈ C, g i • i) = (∑ i ∈ C, f i • i) + c := by
  classical
  let m := if f c + 1 = q then 0 else f c + 1
  have hm : m < q := by
    have := hf c hc
    dsimp [m]
    split <;> omega
  have he : m • c = f c • c + c := by
    dsimp [m]
    split
    · rename_i h
      rw [← succ_nsmul, h, hexp, zero_nsmul]
    · exact succ_nsmul _ _
  let g := Function.update f c m
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    by_cases h : i = c
    · simpa [g, h] using hm
    · simpa [g, Function.update_of_ne h] using hf i hi
  · have H : (∑ i ∈ C.erase c, g i • i) = ∑ i ∈ C.erase c, f i • i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    calc
      _ = (∑ i ∈ C.erase c, g i • i) + g c • c :=
        (Finset.sum_erase_add C _ hc).symm
      _ = (∑ i ∈ C.erase c, f i • i) + (f c • c + c) := by simp [H, g, he]
      _ = _ := by rw [← add_assoc, Finset.sum_erase_add C _ hc]

theorem ball_closure_bound {b q : ℕ} (hcov : Covers G b)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (r : ℝ) (hr : 0 < r) :
    ∀ x ∈ AddSubgroup.closure {a : G | ‖a‖ < r},
      ‖x‖ < (1 + 3 * ((q-1 : ℕ) : ℝ) * b) * r := by
  classical
  obtain ⟨C₀, hcard₀, cover⟩ := hcov r hr
  let C := C₀.filter (fun c => ‖c‖ < 3*r)
  have hcard : C.card ≤ b := (Finset.card_filter_le ..).trans hcard₀
  have step (a z : G) (ha : ‖a‖ < r) (hz : ‖z‖ < r) :
      ∃ c ∈ C, ∃ w : G, ‖w‖ < r ∧ a+z = c+w := by
    obtain ⟨c, hc, hw⟩ := cover (a+z) ((norm_add_le ..).trans_lt (by linarith))
    have hc' : ‖c‖ < 3*r := by
      have htriangle := norm_add_le (a+z) (-(a+z-c))
      have he : a+z + -(a+z-c) = c := by abel
      rw [he, norm_neg] at htriangle
      linarith [norm_add_le a z]
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hc'⟩, a+z-c, hw, by abel⟩
  let T : Set G := {t | ∃ f : G → ℕ, (∀ i ∈ C, f i < q) ∧
    ∃ z : G, ‖z‖ < r ∧ t = (∑ i ∈ C, f i • i) + z}
  have T0 : (0 : G) ∈ T := ⟨fun _ => 0, fun _ _ => hq, 0, by simpa using hr, by simp⟩
  have stable (a : G) (ha : ‖a‖ < r) (t : G) (ht : t ∈ T) : a+t ∈ T := by
    obtain ⟨f, hf, z, hz, rfl⟩ := ht
    obtain ⟨c, hc, w, hw, he⟩ := step a z ha hz
    obtain ⟨g, hg, hsum⟩ := increment_coeff q hq hexp C f hf c hc
    refine ⟨g, hg, w, hw, ?_⟩
    rw [hsum]
    calc
      _ = (∑ i ∈ C, f i • i) + (a+z) := by abel
      _ = _ := by rw [he]; abel
  let H : AddSubgroup G := {
    carrier := {a | ∀ t ∈ T, a+t ∈ T ∧ -a+t ∈ T}
    zero_mem' := by intro t ht; simpa using And.intro ht ht
    add_mem' := by
      intro a b ha hb t ht
      exact ⟨by simpa [add_assoc] using (ha _ (hb t ht).1).1,
        by simpa [add_assoc, add_comm, add_left_comm] using (ha _ (hb t ht).2).2⟩
    neg_mem' := by
      intro a ha t ht
      simpa using And.intro (ha t ht).2 (ha t ht).1 }
  have hgen : {a : G | ‖a‖ < r} ⊆ (H : Set G) := by
    intro a ha t ht
    exact ⟨stable a ha t ht, stable (-a) (by simpa using ha) t ht⟩
  have hsub : AddSubgroup.closure {a : G | ‖a‖ < r} ≤ H := by
    first
    | exact sInf_le hgen
    | exact (AddSubgroup.closure_le _).mpr hgen
    | exact fun x hx => hx H hgen
    | exact?
  intro x hx
  have hT : x ∈ T := by simpa using ((hsub hx) 0 T0).1
  obtain ⟨f, hf, z, hz, rfl⟩ := hT
  have hn (n : ℕ) (i : G) : ‖n • i‖ ≤ (n : ℝ) * ‖i‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le ..).trans (add_le_add ih le_rfl)
  have hsum : ‖∑ i ∈ C, f i • i‖ ≤ (b : ℝ) * (((q-1 : ℕ) : ℝ) * (3*r)) := calc
    _ ≤ ∑ i ∈ C, ‖f i • i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ C, (((q-1 : ℕ) : ℝ) * (3*r)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hfi := hf i hi
      have hle : f i ≤ q-1 := by omega
      exact (hn ..).trans (mul_le_mul (by exact_mod_cast hle)
        (Finset.mem_filter.mp hi).2.le (norm_nonneg _) (by positivity))
    _ = (C.card : ℝ) * (((q-1 : ℕ) : ℝ) * (3*r)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  linarith only [norm_add_le (∑ i ∈ C, f i • i) z, hsum, hz]

theorem power_cover {b : ℕ} (hc : Covers G b) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : Finset G, C.card ≤ b^n ∧
      ∀ x : G, ‖x‖ < (2:ℝ)^n*r → ∃ c ∈ C, ‖x-c‖ < r := by
  classical
  induction n with
  | zero =>
    exact ⟨{0}, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨D, hD, hd⟩ := hc ((2:ℝ)^n*r) (by positivity)
    let T (d : G) := A.image (fun a => d+a)
    refine ⟨D.biUnion T, ?_, ?_⟩
    · calc
        _ ≤ ∑ d ∈ D, (T d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D, b^n := Finset.sum_le_sum fun d _ =>
          (Finset.card_image_le : (T d).card ≤ A.card).trans hA
        _ = D.card * b^n := by simp [nsmul_eq_mul]
        _ ≤ b * b^n := Nat.mul_le_mul_right _ hD
        _ = b^(n+1) := by rw [pow_succ, mul_comm]
    · intro x hx
      obtain ⟨d, hdD, hxd⟩ := hd x (by rw [pow_succ] at hx; linarith only [hx])
      obtain ⟨a, haA, hxa⟩ := ha (x-d) hxd
      exact ⟨d+a, Finset.mem_biUnion.mpr ⟨d, hdD, Finset.mem_image.mpr ⟨a, haA, rfl⟩⟩,
        by simpa [sub_sub] using hxa⟩

theorem parent_digits {b : ℕ} (hc : Covers G b) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (H J : AddSubgroup G) (hin : ∀ x : G, ‖x‖ < r → x ∈ H)
    (hout : ∀ x ∈ J, ‖x‖ < (2:ℝ)^n*r) :
    ∃ (C : Finset G) (p : G → C), C.card ≤ b^n ∧
      (∀ x ∈ J, x - (p x : G) ∈ H) ∧
      ∀ x y : G, x-y ∈ H → p x = p y := by
  classical
  obtain ⟨C, hC, cover⟩ := power_cover hc n r hr
  let A (x : G) : Set C := {c | x - (c : G) ∈ H}
  have occupied (x : G) (hx : x ∈ J) : (A x).Nonempty := by
    obtain ⟨c, hc', hxc⟩ := cover x (hout x hx)
    exact ⟨⟨c,hc'⟩, hin _ hxc⟩
  let pick (s : Set C) : C :=
    if hs : s.Nonempty then hs.choose else (occupied 0 J.zero_mem).choose
  refine ⟨C, fun x => pick (A x), hC, ?_, ?_⟩
  · intro x hx
    have hs := occupied x hx
    change pick (A x) ∈ A x
    simpa [pick, hs] using hs.choose_spec
  · intro x y hxy
    apply congrArg pick
    ext c
    change x - (c : G) ∈ H ↔ y - (c : G) ∈ H
    constructor
    · intro h
      convert H.sub_mem h hxy using 1 <;> abel
    · intro h
      convert H.add_mem hxy h using 1 <;> abel

end AbelianOrbit
```
