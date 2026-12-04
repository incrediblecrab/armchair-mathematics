```lean
namespace TensorLog

open _root_.Problem.Problem.N60Repair

private noncomputable def dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem dirs_cap {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f := by
  change sensitivityAt f x ≤ sensitivity f
  unfold sensitivity
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

private theorem fits_le {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : K → Finset I)
    (p : Fits f x B) : Fintype.card K ≤ blockSensitivity f := by
  classical
  have hn (k : K) : (B k).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    apply p.2 k
    rw [he]
    apply congrArg f
    funext i
    simp [flip]
  have inj : Function.Injective B := by
    intro k l e
    by_contra h
    obtain ⟨i,hi⟩ := hn k
    exact Finset.disjoint_left.mp (p.1 h) hi (e ▸ hi)
  let emb : K ↪ Finset I := ⟨B, inj⟩
  let S := Finset.univ.map emb
  have cover {A : Finset I} (h : A ∈ S) : ∃ k, B k = A := by
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
    exact ⟨k,hk⟩
  let score (U : Finset (Finset I)) : ℕ :=
    if (∀ A ∈ U, ∀ D ∈ U, A ≠ D → Disjoint A D) ∧
        (∀ A ∈ U, A.Nonempty ∧ f (flip x A) ≠ f x)
    then U.card else 0
  have scored : score S = S.card := by
    apply if_pos
    constructor
    · intro A hA D hD hne
      obtain ⟨k,rfl⟩ := cover hA
      obtain ⟨l,rfl⟩ := cover hD
      exact p.1 (fun e => hne (congrArg B e))
    · intro A hA
      obtain ⟨k,rfl⟩ := cover hA
      exact ⟨hn k,p.2 k⟩
  calc
    Fintype.card K = S.card := by simp [S]
    _ = score S := scored.symm
    _ ≤ blockSensitivityAt f x := by
      unfold blockSensitivityAt
      exact Finset.le_sup (f := score) (Finset.mem_univ S)
    _ ≤ blockSensitivity f := by
      unfold blockSensitivity
      exact Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x)

private theorem product_pack {I J K L : Type} [Fintype I] [Fintype J]
    {f : (I → Bool) → Bool} {x : I → Bool} {B : K → Finset I}
    {h : (J → Bool) → Bool} {y : J → Bool} {W : L → Finset J}
    (pf : Fits f x B) (ph : Fits h y W) :
    ∃ (g : (I × J → Bool) → Bool) (z₀ : I × J → Bool),
      Fits g z₀ (fun p : K × L => (B p.1).product (W p.2)) ∧
      sensitivity g ≤ sensitivity f * sensitivity h := by
  classical
  let row (z : I × J → Bool) (i : I) (j : J) := z (i,j)
  let dec (z : I × J → Bool) (i : I) :=
    if h (row z i) = h y then x i else !(x i)
  let g (z : I × J → Bool) := f (dec z)
  let z₀ (p : I × J) := y p.2
  refine ⟨g,z₀,⟨?_,?_⟩,?_⟩
  · intro p q hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hv
    by_cases e : p.1 = q.1
    · have ne : p.2 ≠ q.2 := fun e' => hpq (Prod.ext e e')
      exact Finset.disjoint_left.mp (ph.1 ne) h₂ h₄
    · exact Finset.disjoint_left.mp (pf.1 e) h₁ h₃
  · intro p
    have base : dec z₀ = x := by
      funext i
      simp [dec, row, z₀]
    let R := (B p.1).product (W p.2)
    have rows (i : I) : row (flip z₀ R) i =
        if i ∈ B p.1 then flip y (W p.2) else y := by
      by_cases hi : i ∈ B p.1 <;> funext j <;> simp [row, flip, z₀, R, hi]
    have output : dec (flip z₀ R) = flip x (B p.1) := by
      funext i
      change (if h (row (flip z₀ R) i) = h y then x i else !(x i)) = _
      rw [rows]
      by_cases hi : i ∈ B p.1
      · rw [if_pos hi, if_neg (ph.2 p.2)] <;> simp [flip, hi]
      · rw [if_neg hi, if_pos rfl] <;> simp [flip, hi]
    change f (dec (flip z₀ R)) ≠ f (dec z₀)
    rw [output, base]
    exact pf.2 p.1
  · conv_lhs => unfold sensitivity
    apply Finset.sup_le
    intro z _
    let T (i : I) := ({i} : Finset I).product (dirs h (row z i))
    have same (i k : I) (t : J) (hne : k ≠ i) :
        row (flip z {(i,t)}) k = row z k := by
      funext j
      have miss : (k,j) ≠ (i,t) := fun e => hne (congrArg Prod.fst e)
      simp [row,flip,miss]
    have inner (i : I) (t : J) :
        row (flip z {(i,t)}) i = flip (row z i) {t} := by
      funext j
      simp [row,flip]
    have sub : dirs g z ⊆ (dirs f (dec z)).biUnion T := by
      rintro ⟨i,t⟩ hp
      have hit : f (dec (flip z {(i,t)})) ≠ f (dec z) :=
        (Finset.mem_filter.mp hp).2
      have other (k : I) (hne : k ≠ i) : dec (flip z {(i,t)}) k = dec z k := by
        simp only [dec,same i k t hne]
      have ne : dec (flip z {(i,t)}) i ≠ dec z i := by
        intro e
        apply hit
        apply congrArg f
        funext k
        by_cases hk : k = i
        · subst k; exact e
        · exact other k hk
      have inside : t ∈ dirs h (row z i) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro e
        apply ne
        simp only [dec,inner i t,e]
      have opp {a b : Bool} (hab : a ≠ b) : a = !b := by
        cases a <;> cases b <;> simp_all
      have out : dec (flip z {(i,t)}) = flip (dec z) {i} := by
        funext k
        by_cases hk : k = i
        · subst k
          simpa [flip] using opp ne
        · simpa [flip,hk] using other k hk
      have outside : i ∈ dirs f (dec z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, out ▸ hit⟩
      exact Finset.mem_biUnion.mpr ⟨i,outside,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,inside⟩⟩
    calc
      sensitivityAt g z = (dirs g z).card := rfl
      _ ≤ ((dirs f (dec z)).biUnion T).card := Finset.card_le_card sub
      _ ≤ ∑ i ∈ dirs f (dec z), (T i).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ dirs f (dec z), sensitivity h := by
        apply Finset.sum_le_sum
        intro i _
        simpa [T] using dirs_cap h (row z i)
      _ = (dirs f (dec z)).card * sensitivity h := by simp
      _ ≤ sensitivity f * sensitivity h := Nat.mul_le_mul_right _ (dirs_cap f (dec z))

private def Rate (b s : ℕ) : Prop :=
  ∃ (I K : Type) (fi : Fintype I) (fk : Fintype K)
    (f : (I → Bool) → Bool) (x : I → Bool) (B : K → Finset I),
    b ≤ @Fintype.card K fk ∧ @sensitivity I fi f ≤ s ∧ Fits f x B

private theorem rate_mul {b d s t : ℕ} (a : Rate b s) (a' : Rate d t) :
    Rate (b*d) (s*t) := by
  obtain ⟨I,K,fi,fk,f,x,B,bnum,fs,pf⟩ := a
  obtain ⟨J,L,fj,fl,h,y,W,dnum,ht,ph⟩ := a'
  letI : Fintype I := fi
  letI : Fintype K := fk
  letI : Fintype J := fj
  letI : Fintype L := fl
  obtain ⟨g,z,pg,sg⟩ := product_pack pf ph
  refine ⟨I × J,K × L,inferInstance,inferInstance,g,z,
    (fun p : K × L => (B p.1).product (W p.2)),?_,sg.trans (Nat.mul_le_mul fs ht),pg⟩
  simpa only [Fintype.card_prod] using Nat.mul_le_mul bnum dnum

private theorem rate_iter {b s : ℕ} (h : Rate b s) (k : ℕ) :
    Rate (b^(k+1)) (s^(k+1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [pow_succ b (k+1), pow_succ s (k+1)] using rate_mul ih h

private theorem power_squeeze {b a u v : ℕ}
    (upper : ∀ k : ℕ, 0 < k → b^k ≤ (u*k+v)*a^k) : b ≤ a := by
  by_contra! bad
  by_cases az : a = 0
  · subst a
    have bz : b ≤ 0 := by simpa using upper 1 (by decide)
    omega
  have ap : 0 < a := Nat.pos_of_ne_zero az
  have step : a+1 ≤ b := by omega
  have lower (k : ℕ) : a^k*(a+k) ≤ a*b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a^(k+1)*(a+(k+1)) ≤ (a^k*(a+k))*(a+1) := by
          rw [pow_succ a k]
          nlinarith only [Nat.zero_le (a^k*k)]
        _ ≤ (a*b^k)*b := Nat.mul_le_mul ih step
        _ = a*b^(k+1) := by rw [pow_succ b k]; ring
  let k := a^2*(2*u+v)+1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have lk : a^2*(2*u+v) < k := by dsimp [k]; omega
  have cmp : a^(k+k)*(a+k)^2 ≤ a^(k+k)*(a^2*(u*(k+k)+v)) := by
    calc
      _ = (a^k*(a+k))^2 := by rw [pow_add a k k]; ring
      _ ≤ (a*b^k)^2 := Nat.pow_le_pow_left (lower k) 2
      _ = a^2*b^(k+k) := by rw [pow_add b k k]; ring
      _ ≤ a^2*((u*(k+k)+v)*a^(k+k)) := Nat.mul_le_mul_left _ (upper _ (by omega))
      _ = _ := by ring
  have cut : (a+k)^2 ≤ a^2*(u*(k+k)+v) := by
    by_contra! hlt
    exact (not_lt_of_ge cmp) (Nat.mul_lt_mul_of_pos_left hlt (pow_pos ap _))
  have rem : a^2*v ≤ a^2*v*k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a^2*v) hk
  have finish : a^2*(u*(k+k)+v) < k*k := calc
    _ ≤ (a^2*(2*u+v))*k := by nlinarith only [rem]
    _ < k*k := Nat.mul_lt_mul_of_pos_right lk (by omega)
  have sq : k*k ≤ (a+k)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (not_lt_of_ge (sq.trans cut)) finish

/-- This is exactly the conclusion of `DyadicRows.logarithmic_bound_of_uniform`,
quantified over finite coordinate types. -/
def LogBound (c : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : (I → Bool) → Bool) (r : ℕ),
    sensitivity f ≤ 2^r → blockSensitivity f ≤ (r+1)*(c*(2*sensitivity f)^2)

private theorem rate_square {c b s : ℕ} (near : LogBound c) (h : Rate b s) :
    b ≤ s^2 := by
  classical
  have dyad (q : ℕ) : q ≤ 2^q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ]
      have pos : 0 < 2^q := by positivity
      omega
  apply power_squeeze (u := 4*c*s) (v := 4*c)
  intro k hk
  have iter : Rate (b^k) (s^k) := by
    cases k with
    | zero => omega
    | succ k => exact rate_iter h k
  obtain ⟨I,K,fi,fk,f,x,B,bnum,fs,pf⟩ := iter
  letI : Fintype I := fi
  letI : Fintype K := fk
  have ds : s^k ≤ 2^(s*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (dyad s) k
  have sw : (s^2)^k = (s^k)^2 := by
    rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
  calc
    b^k ≤ Fintype.card K := bnum
    _ ≤ blockSensitivity f := fits_le f x B pf
    _ ≤ (s*k+1)*(c*(2*sensitivity f)^2) := near I f (s*k) (fs.trans ds)
    _ ≤ (s*k+1)*(c*(2*s^k)^2) := by gcongr
    _ = (4*c*s*k+4*c)*(s^2)^k := by rw [sw]; ring

theorem pointwise_of_logarithmic_bound {c : ℕ} (near : LogBound c)
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro S _
  split_ifs with good
  · apply rate_square near
    refine ⟨I,↥S,inferInstance,inferInstance,f,x,(fun b : ↥S => b.val),?_,le_rfl,?_⟩
    · simp
    · refine ⟨?_, fun k => (good.2 k.val k.property).2⟩
      intro a b hab
      exact good.1 a.val a.property b.val b.property (fun e => hab (Subtype.ext e))
  · exact Nat.zero_le _

theorem P_of_logarithmic_bound {c : ℕ} (near : LogBound c) : P := by
  refine ⟨1, ?_⟩
  intro n f
  rw [one_mul]
  exact_mod_cast pointwise_of_logarithmic_bound near f

end TensorLog
```
