REPORT:

Neither `answer_P` nor `answer_notP` was proved. The common-bias stationary selector search did yield a sharp obstruction: **for degree cap \(3\) and \(0<p<1\), the largest stationary mixture gain is \(\varphi=(1+\sqrt5)/2<\sqrt3\)**. The upper bound is an exact Python certificate, not a Lean theorem. The attaining gate, its Fourier degree, its response, and its gain were checked in Lean.

**Attainment.** On five cyclically indexed bits, output one if the cyclic word contains `110`. The five possible occurrences are mutually exclusive. Hence the multilinear response and diagonal absolute derivative mass are
\[
Q(v)=\sum_{i\bmod 5}v_iv_{i+1}(1-v_{i+2}),\qquad
q(p)=5p^2(1-p),\qquad M(p)=5|2p-3p^2|.
\]
At \(p_*=(5-\sqrt5)/10\), the identity \(5p_*(1-p_*)=1\) gives \(q(p_*)=p_*\) and \(M(p_*)=\varphi\). No selector is needed for attainment.

**Why the upper certificate covers all cubic gates.** Turn 17 used the following finite reduction; it did not assume the gates belonged to the seed collection.

1. Write \(w_S=4\widehat f(S)\) for the sign-valued output. These are integers: the bit-valued output has an integer multilinear expansion by Boolean Möbius inversion, and substituting \(x_i=(1-z_i)/2\) into monomials of degree at most three, then converting the output to a sign, leaves denominators dividing four. Each relevant variable has influence at least \(1/4\): its nonzero sign derivative has degree at most two, and fixing variables outside a maximal nonzero monomial leaves that monomial nonzero. Total influence is at most three by Parseval. Thus twelve coordinates suffice, including padding.
2. Normalize \(f(+,\ldots,+)=1\) by output complementation. Record the four scaled level sums \(G=(c,L,B,H)\) and, for each variable, its incident sums \(r_i=(w_i,b_i,h_i)\) at levels one, two, three. These data determine both \(q(p)\) and \(M(p)\). For \(z=1-2p\),
   \[
   8q(p)=4-(c+Lz+Bz^2+Hz^3),\qquad
   4M(p)=\sum_i|w_i+b_i z+h_i z^2|.
   \]
   The complemented output has probability \(1-q\) and the same mass.
3. The root enumeration uses necessary conditions only. Parseval gives \(\sum_S w_S^2=16\). The incident energy \(I_i=\sum_{S\ni i}w_S^2\) is at least \(4|w_i|\), since the unscaled derivative is ternary. Writing \(X=\sum_i w_i^2\), we have \(4\sum_i|w_i|\le\sum_i I_i\le3(16-c^2)-2X\); integrality gives \(X\ge\sum_i|w_i|\), so \(2\sum_i|w_i|\le16-c^2\). The corner sign \(\epsilon=f(-,\ldots,-)\) determines \(B,H\) from \(c,L\). If \(e_i,j_i\) indicate whether flipping \(i\) changes the two corner outputs, respectively, then \(w_i+b_i+h_i=4e_i\) and \(w_i-b_i+h_i=-4\epsilon j_i\). This enumerates the possible rows. The shell checks use that a sum of \(4f\) over \(m\) points lies in \([-4m,4m]\) and is \(4m\bmod 8\). The energy checks use that integer squares dominate absolute values and have the same parity as their entries. There were 3,273 candidate profiles.
4. The hereditary sieve requires both restrictions at each variable to have retained child profiles. Fixing sign \(s\) at \(i\) changes the level totals to \((c+s w_i,L-w_i+s b_i,B-b_i+s h_i,H-h_i)\). For another variable \(j\), let \(W=w_{\{i,j\}}\) and \(T=\sum_{S\supseteq\{i,j\},\,|S|=3}w_S\). Its child row becomes \((w_j+sW,b_j-W+sT,h_j-T)\). The two double-flip corner bits enumerate all possible \(W,T\): if \(u,t\) mark a change from the respective corner under the double flip, then \(W+T=2(e_i+e_j-u)\) and \(W-T=2\epsilon(j_i+j_j-t)\). The code matches the resulting row multiplicities in both children. An actual gate supplies such a match at every restriction, so induction from constant gates cannot discard it. Through arity twelve, 1,105 profiles survived; they need not all be realizable.
5. For **every** surviving profile and both output orientations, turn 17 verified the following inequalities over whole intervals, not a grid. Here \(R=809/500<\varphi\).
   
   | Bias interval | Certified inequality |
   |---|---|
   | \(0<p\le1/4\) | \(pM\le Rp+\frac{2191}{2500}(q-p)\) |
   | \(1/4\le p\le3/8\) | \(p(2+\varphi-5p)(M-\varphi)\le(1+3\varphi-15p)(q-p)\) |
   | \(3/8\le p\le1/2\) | \(pM\le Rp+\frac{181}{1375}(q-p)\) |
   
   The check converted each polynomial to Bernstein controls on its interval. The Bernstein basis is nonnegative and sums to one, so replacing each derivative control by its absolute value majorizes the absolute derivative everywhere on the interval. Control comparisons used integers, including exact sign comparisons in \(\mathbb Q(\sqrt5)\) for the middle interval. Averaging the applicable inequality over the branches cancels \(q-p\) by stationarity. The multiplier of \(M-\varphi\) in the middle interval is positive. For \(p>1/2\), reflecting all inputs and complementing the output reduces to \(1-p\) without changing \(M\).

The interior qualification matters: at \(p=0\), for example, three-bit OR is stationary and has \(M=3\). A Boolean child with output probability exactly zero on the uniform finite cube is constant, however, so it has no bottom-level singleton mass to amplify.

**What remains open.** No strict quartic witness was found. For example, the exact restricted/oriented seed-and-mux search attained \(208695037/120897536<2\) at \(p=11/32\). Some quartic relaxations exceeded two, but their feasible points were aggregate coefficients, not Boolean truth tables. The cubic obstruction closes the degree-three common-bias construction; it does not extend to degree four, heterogeneous biases, or \(P\) itself.

**Lean record.** The following is the accepted pentagon portion of turn 19. The submission as a whole exited with an error only in the subsequent `selector_dyadic_tracking_step`: `rw [sub_mul, hea]` expanded the wrong product. Its intended identity is \(p-((1-w)u+wv)=(a-w)(v-u)\), from \(a(v-u)=p-u\). That separate lemma is not claimed as compiled.

```lean
section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def pentBit (x : Cube (Fin 5)) : Bool :=
  (x 0 && x 1 && !(x 2)) || (x 1 && x 2 && !(x 3)) ||
  (x 2 && x 3 && !(x 4)) || (x 3 && x 4 && !(x 0)) ||
  (x 4 && x 0 && !(x 1))

private def pentInt (b : Bool) : ℤ := if b then -1 else 1

private def pentWalsh (s : Finset (Fin 5)) : ℤ :=
  ∑ x : Cube (Fin 5), pentInt (pentBit x) * ∏ i ∈ s, pentInt (x i)

private theorem pentWalsh_cert :
    (∀ s : Finset (Fin 5), 3 < s.card → pentWalsh s = 0) ∧
    (∃ s : Finset (Fin 5), s.card = 3 ∧ pentWalsh s ≠ 0) := by
  decide

private theorem pentCoeff (s : Finset (Fin 5)) :
    fourierCoeff (fun x => sign (pentBit x)) s =
      (32 : ℝ)⁻¹ * (pentWalsh s : ℝ) := by
  classical
  have h (b : Bool) : (pentInt b : ℝ) = sign b := by
    cases b <;> norm_num [pentInt, sign]
  simp [fourierCoeff, average, character, pentWalsh, Cube, h] <;>
    first
    | rfl
    | exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    | congr!

theorem pentagon_isBoolean : IsBoolean (fun x => sign (pentBit x)) := by
  intro x
  cases h : pentBit x <;> simp [h, sign]

theorem pentagon_degree :
    fourierDegree (fun x => sign (pentBit x)) = 3 := by
  classical
  obtain ⟨hz, s, hs, hn⟩ := pentWalsh_cert
  apply le_antisymm
  · unfold fourierDegree
    refine Finset.sup_le ?_
    intro t ht
    by_contra! h
    exact (Finset.mem_filter.mp ht).2 (by simp [pentCoeff, hz t h])
  · rw [← hs]
    unfold fourierDegree
    apply Finset.le_sup (f := Finset.card)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [pentCoeff]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hn)

private abbrev PentTuple := Bool × Bool × Bool × Bool × Bool

private def pentEquiv : PentTuple ≃ Cube (Fin 5) where
  toFun b := ![b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4)
  left_inv := by rintro ⟨a,b,c,d,e⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

noncomputable def pentPoly (v : Fin 5 → ℝ) : ℝ :=
  v 0 * v 1 * (1-v 2) + v 1 * v 2 * (1-v 3) +
  v 2 * v 3 * (1-v 4) + v 3 * v 4 * (1-v 0) +
  v 4 * v 0 * (1-v 1)

theorem pentagon_response (v : Fin 5 → ℝ) :
    (∑ x : Cube (Fin 5), (if pentBit x then (1:ℝ) else 0) *
      ∏ i, (if x i then v i else 1-v i)) = pentPoly v := by
  let f (x : Cube (Fin 5)) : ℝ :=
    (if pentBit x then 1 else 0) * ∏ i, (if x i then v i else 1-v i)
  change ∑ x, f x = pentPoly v
  rw [← Equiv.sum_comp pentEquiv f]
  simp [PentTuple, Fintype.sum_prod_type, f, pentEquiv, pentBit, pentPoly,
    Fin.prod_univ_succ] <;> ring

noncomputable def pentMass (p : ℝ) : ℝ :=
  ∑ i : Fin 5, |pentPoly (Function.update (fun _ => p) i 1) -
                 pentPoly (Function.update (fun _ => p) i 0)|

theorem pentagon_mass (p : ℝ) : pentMass p = 5 * |2*p - 3*p^2| := by
  have h (i : Fin 5) :
      pentPoly (Function.update (fun _ => p) i 1) -
      pentPoly (Function.update (fun _ => p) i 0) = 2*p-3*p^2 := by
    fin_cases i <;> norm_num [pentPoly, Function.update] <;> ring
  simp [pentMass, h, nsmul_eq_mul]

theorem pentagon_golden_stationary :
    let p : ℝ := (5 - Real.sqrt 5)/10
    0 < p ∧ p < 1/2 ∧ pentPoly (fun _ => p) = p ∧
      pentMass p = (1 + Real.sqrt 5)/2 := by
  dsimp only
  set p : ℝ := (5 - Real.sqrt 5)/10 with hdef
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have hp : 0 < p := by rw [hdef]; nlinarith
  have hh : p < 1/2 := by rw [hdef]; nlinarith
  have he : 5*p*(1-p) = 1 := by rw [hdef]; nlinarith
  have ha : 0 ≤ 2*p-3*p^2 := by
    nlinarith [mul_nonneg hp.le (show 0 ≤ 2-3*p by linarith)]
  refine ⟨hp, hh, ?_, ?_⟩
  · calc
      pentPoly (fun _ => p) = p * (5*p*(1-p)) := by unfold pentPoly; ring
      _ = p := by rw [he, mul_one]
  · rw [pentagon_mass, abs_of_nonneg ha]
    nlinarith [he, hdef]

theorem pentagon_golden_subcritical :
    ((1 + Real.sqrt 5)/2 : ℝ)^2 < 3 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  nlinarith

end
```
