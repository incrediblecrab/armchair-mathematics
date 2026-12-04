```lean
open Filter Topology

-- Walsh basis: the constant function is basis vector 0, and a head of
-- dimension d acts on the residue of the basis index modulo d.
abbrev WalshL2 := lp (fun _ : ℕ => ℂ) 2

-- The (0,i) head matrix unit converges strongly to |0><i|.
-- For i = 0 this is averaging over the head digits.
theorem walsh_row_strong_limit
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (i : ℕ) (x : WalshL2)
    (u : ℕ → WalshL2)
    (hu : ∀ k n, u k n = if n % d k = 0 then x (n + i) else 0) :
    Tendsto u atTop (𝓝 (lp.single 2 0 (x i))) := by
  apply reset_slice_limit x i d hd u
  · intro k
    simp [hu]
  · intro k n hn hnd
    simp [hu, Nat.mod_eq_of_lt hnd, hn]
  · intro k n _
    rw [hu]
    split <;> simp

theorem walsh_unbounded_cut_commutant
    (D : Set ℕ) (hD : ∀ n : ℕ, ∃ d ∈ D, n < d)
    (R : ℕ → ℕ → WalshL2 →L[ℂ] WalshL2)
    (hR : ∀ d ∈ D, ∀ i < d, ∀ (x : WalshL2) (n : ℕ),
      R d i x n = if n % d = 0 then x (n + i) else 0)
    (P : WalshL2 →L[ℂ] WalshL2)
    (hcomm : ∀ d ∈ D, ∀ i < d, Commute P (R d i)) :
    ∃ c : ℂ, ∀ x : WalshL2, P x = c • x := by
  choose d hd hlt using hD
  have hi (i k : ℕ) : i < d (k + i) := by
    have := hlt (k + i)
    omega
  have hlim (i : ℕ) (x : WalshL2) :
      Tendsto (fun k => R (d (k + i)) i x) atTop (𝓝 (lp.single 2 0 (x i))) := by
    apply walsh_row_strong_limit (fun k => d (k + i)) _ i x
    · exact tendsto_atTop_mono (fun k : ℕ => show k ≤ d (k + i) by
        have := hlt (k + i)
        omega) tendsto_id
    · intro k n
      exact hR _ (hd _) i (hi i k) x n
  have hsing (i : ℕ) (x : WalshL2) :
      P (lp.single 2 0 (x i)) = lp.single 2 0 ((P x) i) := by
    have heq : (fun k : ℕ => P (R (d (k + i)) i x)) =
        (fun k : ℕ => R (d (k + i)) i (P x)) := by
      funext k
      exact congrArg (fun A : WalshL2 →L[ℂ] WalshL2 => A x)
        (hcomm _ (hd _) i (hi i k)).eq
    apply tendsto_nhds_unique ((P.continuous.tendsto _).comp (hlim i x))
    change Tendsto (fun k : ℕ => P (R (d (k + i)) i x)) _ _
    rw [heq]
    exact hlim i (P x)
  let e : WalshL2 := lp.single 2 0 1
  let c : ℂ := (P e) 0
  have hs (z : ℂ) : (lp.single 2 0 z : WalshL2) = z • e := by
    apply Subtype.ext
    funext n
    change (lp.single 2 0 z : WalshL2) n = z * (lp.single 2 0 1 : WalshL2) n
    by_cases hn : n = 0
    · subst n
      simp [lp.single_apply]
    · simp [lp.single_apply, Pi.single_apply, hn, Ne.symm hn]
  refine ⟨c, fun x => ?_⟩
  apply Subtype.ext
  funext i
  change (P x) i = c * x i
  calc
    (P x) i = (lp.single 2 0 ((P x) i) : WalshL2) 0 := by simp [lp.single_apply]
    _ = (P (lp.single 2 0 (x i))) 0 :=
      congrArg (fun y : WalshL2 => y 0) (hsing i x).symm
    _ = (x i) * c := by rw [hs, map_smul] <;> rfl
    _ = c * x i := mul_comm _ _

theorem walsh_scalar_projection_identity
    (P : WalshL2 →L[ℂ] WalshL2) (hP : P ≠ 0) (hid : P * P = P)
    (hscalar : ∃ c : ℂ, ∀ x : WalshL2, P x = c • x) : P = 1 := by
  obtain ⟨c, hc⟩ := hscalar
  by_cases h : c = 1
  · ext1 x
    simpa [h] using hc x
  · exfalso
    apply hP
    ext1 x
    have hx := congrArg (fun A : WalshL2 →L[ℂ] WalshL2 => A x) hid
    change P (P x) = P x at hx
    rw [hc (P x)] at hx
    have hz : (c - 1) • P x = 0 := by rw [sub_smul, hx, one_smul, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
```
