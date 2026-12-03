REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The two-block search found no strict witness. Its strongest finite result is an exact computational exclusion for **all 114 unordered positive splits \(12\le p+q\le24\)**, for every real weight ratio, not just the sampled ratios. A Lean-verified orbit reduction shows that this also excludes witnesses assigning *different weights to individual coordinates* of those gates.

| Family of two-block gates | Result |
|---|---|
| \(12\le p+q\le24\) | Every split excluded at every ratio. |
| \(1+q\) | Excluded for every \(q\), by exact finite computation and a prime-period argument. |
| Fixed \(p\), \(q\to\infty\) | For every fixed \(p\), excluded for all sufficiently large \(q\). No uniform threshold in \(p\) was established. |
| \(p=q\to\infty\) | Excluded for all sufficiently large equal block sizes, at every weight ratio. |
| Other growing splits | Partial exclusions only. Already at total arity 25, the search did not close every split. |

The exclusions in the table are **not Lean theorems**. The two results that compiled without `sorry` are `BlockWeight.orbit_weight_reduction` and `BlockStride.three_stride`, reproduced below.

### Finite exclusion

Write \(u_{\ell k}=(1+f_{\ell k})/2\), where \(\ell,k\) count minus signs in the two blocks. Put \(w_{\ell k}=\binom p\ell\binom qk\), \(N=2^{p+q}\). The two signed block gains are exactly
\[
 A=N^{-1}\sum_{\ell,k} w_{\ell k}(p-2\ell)f_{\ell k},\qquad
 B=N^{-1}\sum_{\ell,k} w_{\ell k}(q-2k)f_{\ell k}.
\]
Reversing all spins in either block changes the sign of its gain without changing Fourier support. Thus one may take \(A,B\ge0\). For block weights \(t,1\), the strict test is
\[
 (tA+B)^2>\max_{(i,j)\text{ supported}}(it^2+j).
\]

The key pruning step used the **Boolean row alphabet**, not just the real Walsh equations:

1. Each symmetric Walsh level \(i\) is a polynomial of degree \(i\) in the block weight. The change to the Newton basis \(\binom{\ell}{i}\) is triangular with nonzero diagonal. Consequently, if a corner \((i,s)\) and its upper quadrant are forbidden, then for every \(h\ge i\), the sequence \(k\mapsto\Delta_\ell^h u(0,k)\) has Newton degree less than \(s\).
2. For \(s=r^a\), \(r\) prime, the sequences \(\binom{k}{j}\), \(j<s\), have period \(s\) modulo \(r\): compare coefficients below degree \(s\) in \((1+X)^{k+s}\equiv(1+X)^k(1+X^s)\). Thus two rows at distance divisible by \(s\) must have identical high-order Newton signatures modulo \(r\).
3. Enumerate the Boolean rows in each signature class. An integer linear functional constant throughout each class gives an **exact equality over the integers** between the two rows. The computation checked each retained functional against every member of every class. Combining these equalities with forbidden Walsh equations gives a matrix \(C\) satisfying \(Cf=0\).
4. On a closed interval of ratios, use the right endpoint for the aligned gain and the left endpoint for each mask cost. For an integer-scaled endpoint objective \(c\), every integer vector \(y\) gives the certificate
   \[
   c\cdot f\le 2^{-m}\|2^m c-yC\|_1.
   \]
   The solver only suggested \(y\); the residual and final comparison were evaluated with integers. An improved upper bound rules out additional mask profiles throughout the interval, so the procedure can iterate before subdividing.
5. The axis lower bounds used the least degree of a symmetric Boolean slice with nonzero gain. This was computed by meeting the zero forward-difference equations in the middle on binary layer values. A nonzero block gain implies at least one such slice. If the other gain is zero, the checked inequality \((\mathbb E|S_n|)^2\le d_{\rm axis}(n)\), with \(S_n\) a sum of independent signs, already suffices.

For smaller block size \(3\) or at least \(5\), Turn 6 closed every interval in both orientations: **1,192 LP calls, 524 closed-interval certificates, no unresolved interval**. For smaller block sizes \(2,4\), Turn 3 enumerated bounded integer Newton sequences for the top small-block difference. Completeness used a unimodular lattice basis change followed by rational Gram–Schmidt sphere enumeration. Even bounding the two gains *separately* over all compatible rows left **zero rectangle survivors** for every split tested. The ratio test included intersections of active cost lines and the stationary point \(t=B'i/(A'j)\) for a gain written \(A'+B't\) over a cost \(i+jt^2\). Smaller block size \(1\) was excluded separately. These arguments avoid having to list the entire nondominated gain frontier.

The orbit lemma matters here: averaging arbitrary nonnegative coordinate weights over permutations within each block preserves the absolute singleton objective *exactly*. Jensen's inequality shows that it cannot increase the maximum supported cost. Thus there is no remaining within-block weight loophole in the finite exclusion.

### Infinite subfamilies

**One selector.** Write \(f(k,z)=g(k)+zh(k)\), \(z\in\{-1,1\}\). Then \(h\) is ternary, \(g=0\) wherever \(h\ne0\), and \(g=\pm1\) elsewhere. If \(h\) is nonconstant of degree \(e\), there is a supported mask of cost \(e+t^2\), with weight \(t\) on the selector. The gain is bounded by \(G(t)=\mathbb E|S_q+t|\). On each linear piece \(G(t)=(a+bt)/2^q\), one has
\[
 G(t)^2-t^2\le \frac{a^2}{4^q-b^2}\quad(b<2^q);
\]
the terminal piece has \(G(t)=t\). This gives an exact integer upper degree cutoff for any strict hit.

For \(2\le q\le500\), Turn 10 reconstructed the ternary sequence from independent layer values over \(\mathbb F_{1009}\), then checked its actual integer degree. Besides cases closed directly by two periods, the reconstruction dimension was one in 154 cases, two in five cases, and three in two cases. The only \(q\) admitting nonconstant \(h\) below the strict cutoff were
\[
\begin{array}{c|rrrrrrr}
q&2&3&5&6&7&8&9\\ \hline
\#h&2&6&4&2&2&2&4 .
\end{array}
\]
In every case the gain bound using only the zero layers of \(h\) for \(g\) failed the strict test; no enumeration of the remaining signs of \(g\) was necessary.

For the large-\(q\) cutoff, \(G(t)^2\le(\mathbb E|S_q|)^2+t^2+1\). To see this first at even integers \(t\), take independent copies \(X,Y\) of \(S_q\). The squared difference of \(|X+t|\) and \(|Y+t|\) equals \(\min((X-Y)^2,(X+Y+2t)^2)\). Conditional on which spins of the two copies agree, \((X-Y)/2\) and \((X+Y)/2\) are independent sign sums. An even shift makes the absolute value of the latter stochastically larger by lattice symmetry and unimodality. Hence \(\operatorname{Var}|X+t|\ge\operatorname{Var}|X|\), proving the estimate without the \(+1\) at even integers. Convex interpolation adds at most \(1\). The exact central-binomial formula then gives the cutoff used in Turn 9.

An integer Newton sequence of degree \(d\) has every prime \(r>d\) as a period modulo \(r\). For ternary values and \(r>2\), this lifts to an actual period. For two periods \(r<s\), \(h(k+s-r)-h(k)\) vanishes on both \([0,q-s]\) and its translate by \(r\). At least \(d\) distinct roots force this polynomial to vanish identically, hence \(h\) is constant. The exact sieve through \(10^6\) left no exception above \(494\).

For \(q\ge10^6\), the cutoff is \(d<0.64q\). The prime interval calculation in Turn 13 supplies two primes in \((0.55q,0.68q]\). Here a prime need not exceed \(d\): \(h(k+r)-h(k)\) is congruent to \(\Delta^r h(k)\), of Newton degree at most \(d-r\) if \(d\ge r\). Its values lie in \([-2,2]\). Since \(5(d-r)<\min(r,q-r+1)\), composing the polynomial modulo \(r\) with \(\prod_{v=-2}^2(Y-v)\) gives more distinct roots than its degree. One factor must vanish identically. Thus the shift difference is constant, and \(\Delta h\) has period \(r\). The two primes yield at least \(d-1\) roots for a shift difference of \(\Delta h\), so \(h\) is affine. A nonconstant integer affine sequence this long cannot be ternary. Constant \(h=\pm1\) gives a dictator; \(h=0\) reduces to the symmetric-axis bound. At \(q=1\), a gate depending on both inputs must have a mixed coefficient, and the full mask suffices by Cauchy–Schwarz and Parseval.

**Fixed smaller block.** Let \(j\) be the highest small-block Newton order varying across rows. If only order zero varies, two distinct rows differ by a nonzero constant; Booleanity then forces every row to be constant. Otherwise, two rows differ by a nonconstant ternary polynomial of degree \(j\). The varying order-\(j\) coefficient is itself an integer sequence of bounded range for fixed \(p\). Its degree is at least \((2/3-o(1))q\): for any cutoff \(cq\), \(c<2/3\), take two primes slightly above \(cq\) by the prime number theorem. They eventually exceed the fixed value range, and the two root intervals above have at least \(cq\) distinct points. Triangularity therefore gives a supported mixed mask with small degree at least \(j\) and large degree at least \((2/3-o(1))q\).

With small-block weight \(\lambda\sqrt q\), the gain divided by \(\sqrt q\) is bounded asymptotically by \(\mathbb E|Z+\lambda S_p|\), \(Z\) standard normal. The error is uniform in \(\lambda\) by Wasserstein-1 convergence of \(S_q/\sqrt q\). Turn 12 compared the envelope against the two axis costs and the mixed cost \(0.665+j\lambda^2\), using rational upper sums for the Gaussian integral. Where the unrestricted envelope was too large, it grouped Boolean rows by their common Newton coefficients above \(j\) and used the smaller envelope of each class. This closed \(2\le p\le100\) except \(86,94,100\).

Turn 13 handled those exceptions and all larger fixed \(p\). Set \(x=\lambda\sqrt p\) and
\[
 \alpha_p=\bigl(0.798(1+6/(5p))\bigr)^2 .
\]
For \(x\le2\), replacing the signs one by one by normals gives squared gain at most \(\alpha_p(1+x^2)\): the first three moments match, and the fourth derivative of \(v\mapsto\mathbb E|Z+v|\) is bounded by \(\sqrt{2/\pi}\). For \(x\ge2\), the gain envelope divided by \(x\) is nonincreasing, so the axis bound at \(2\) suffices. The exact checks were \(j\ge\alpha_p p\), \(\alpha_p<0.665\), and \(4d_{\rm axis}(p)\ge5\alpha_p p\). The first used the ternary two-prime test, with one finite-rank exception through \(10^6\); beyond that, the same explicit prime interval suffices. This excludes every *fixed* \(p\) eventually, but does not permit interchanging the quantifiers on \(p\) and \(q\).

**Equal growing blocks.** The useful finite seed was a \(14\times14\) Boolean **layer table**, not a 14-input gate. For every \(11/20\le w\le1\), forbidding the upper profiles outside
\[
 iw+j\le (224/25)(1+w)
\]
forced additivity. Turn 15 tested the union of the allowed ideals over this entire interval. On the 169 mixed cell differences, successive Boolean row-syndrome lifts gave nullities \(130,83,56,30,14,0\). Full rank modulo \(1009\) implies full real rank for the final integer equations.

For fine blocks of size \(n,n\), take three distinct primes just below \(n/14\). A forbidden fine difference of orders \((ri,rj)\) becomes the coarse difference of orders \((i,j)\) at stride \(r\) modulo \(r\), by Frobenius. On a \(14\times14\) Boolean window the coarse stencil is bounded independently of \(n\), so modular vanishing lifts to integer vanishing for sufficiently large \(n\). The gain envelope squared is \((2/\pi+o(1))n(1+w)\), strictly below the buffered seed cutoff times \(r\). The seed therefore gives mixed flatness on every window at each of the three strides. `BlockStride.three_stride` turns these into unit-stride flatness. A Boolean additive table depends on at most one block: a nonzero difference between two rows is constant and forces those rows to be the two opposite constant rows, after which every row is constant. The reciprocal interval follows by exchanging the blocks; outside the two intervals the larger axis cost already suffices.

The rectangular extension certified fixed limiting aspect ratios in \([15/2,33/4]\) and \([17/2,1000]\), and a seed argument works for every sufficiently large *fixed* aspect ratio. It did **not** close the intervening moderate aspect ratios generally. Small square additive seeds also failed: at the tested cutoffs, sizes \(4+4\) through \(12+12\) retained nonzero mixed dimensions.

**Assessment.** This line yielded exclusions rather than an amplifiable gate. A strict hit is impossible throughout the requested finite search range; increasing the arity without strengthening the certificates left unresolved relaxations, not Boolean witnesses. Even a complete exclusion of two-block sign tables would not prove `answer_P`, because no reduction of arbitrary Boolean functions to two-block tables was established. The orbit lemma reduces the *weights* of an already symmetric gate, not the gate itself.

### Compiled Lean text

Turn 19, the orbit-weight reduction:

```lean
namespace BlockWeight

private theorem coeff_perm {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (e : ι ≃ ι) (hf : ∀ x : Cube ι, f (fun i => x (e i)) = f x)
    (s : Finset ι) :
    fourierCoeff f (s.map e.toEmbedding) = fourierCoeff f s := by
  classical
  let E : Cube ι ≃ Cube ι :=
    { toFun := fun x i => x (e i)
      invFun := fun x i => x (e.symm i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  unfold fourierCoeff average
  congr 1
  calc
    _ = ∑ x : Cube ι, f (E x) * character s (E x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show f (E x) = f x from hf x]
      simp [character, E]
    _ = _ := E.sum_comp (fun x => f x * character s x)

private theorem avg_sq {G : Type*} [Fintype G] [Nonempty G] (v : G → ℝ) :
    (average v)^2 ≤ average (fun g => (v g)^2) := by
  classical
  let c : ℝ := Fintype.card G
  let m := average v
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have he : c * m = ∑ g, v g := by
    change c * (c⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hv : 0 ≤ ∑ g : G, ((v g)^2 - (2*m)*v g + m^2) := by
    apply Finset.sum_nonneg
    intro g _
    nlinarith only [sq_nonneg (v g - m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
  change 0 ≤ (∑ g, (v g)^2) - (2*m)*(∑ g, v g) + c*m^2 at hv
  rw [← he] at hv
  change m^2 ≤ c⁻¹ * (∑ g, (v g)^2)
  apply le_of_mul_le_mul_left (a := c) _ hc
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  nlinarith only [hv]

private theorem avg_linear {ι G : Type*} [Fintype G]
    (s : Finset ι) (w : ι → ℝ) (u : ι → G → ℝ) :
    (∑ i ∈ s, w i * average (u i)) =
      average (fun g => ∑ i ∈ s, w i * u i g) := by
  classical
  unfold average
  calc
    _ = ∑ i ∈ s, (Fintype.card G : ℝ)⁻¹ * (∑ g, w i * u i g) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

theorem orbit_weight_reduction {ι G : Type*} [Fintype ι] [Group G] [Fintype G]
    (f : Cube ι → ℝ) (e : G → (ι ≃ ι))
    (comp : ∀ g h i, e (g*h) i = e g (e h i))
    (hf : ∀ g (x : Cube ι), f (fun i => x (e g i)) = f x)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (D : ℝ)
    (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ D) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ g i, t (e g i) = t i) ∧
      (∑ i, |fourierCoeff f {i}| * t i) = (∑ i, |fourierCoeff f {i}| * r i) ∧
      ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, t i ^ 2) ≤ D := by
  classical
  let a (i : ι) := |fourierCoeff f {i}|
  let t (i : ι) := average (fun g : G => r (e g i))
  have hc : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G).ne'
  have same (g : G) (i : ι) : a (e g i) = a i := by
    simpa [a] using congrArg abs (coeff_perm f (e g) (hf g) {i})
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [t, average]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hr _)
  · intro h i
    let R : G ≃ G :=
      { toFun := fun g => g*h
        invFun := fun g => g*h⁻¹
        left_inv := fun g => by simp [mul_assoc]
        right_inv := fun g => by simp [mul_assoc] }
    dsimp only [t, average]
    congr 1
    calc
      _ = ∑ g : G, r (e (R g) i) := by simp only [R, Equiv.coe_fn_mk, comp]
      _ = _ := R.sum_comp (fun g : G => r (e g i))
  · change (∑ i, a i * average (fun g : G => r (e g i))) = ∑ i, a i * r i
    rw [avg_linear]
    have hg (g : G) : (∑ i, a i * r (e g i)) = ∑ i, a i * r i := by
      calc
        _ = ∑ i, a (e g i) * r (e g i) := by simp only [same]
        _ = _ := (e g).sum_comp (fun i => a i * r i)
    simp only [hg, average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro s hs
    have each (g : G) : (∑ i ∈ s, (r (e g i))^2) ≤ D := by
      have h := cost (s.map (e g).toEmbedding) (by rwa [coeff_perm f (e g) (hf g)])
      simpa using h
    calc
      _ ≤ ∑ i ∈ s, average (fun g : G => (r (e g i))^2) :=
        Finset.sum_le_sum fun i _ => avg_sq _
      _ = average (fun g : G => ∑ i ∈ s, (r (e g i))^2) := by
        simpa only [one_mul] using
          avg_linear s (fun _ => 1) (fun i (g : G) => (r (e g i))^2)
      _ ≤ (Fintype.card G : ℝ)⁻¹ * (∑ _g : G, D) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => each g) (by positivity)
      _ = D := by simp [← mul_assoc, hc]

end BlockWeight
```

Turn 18, the three-stride elimination:

```lean
namespace BlockStride

def Period {α : Type*} (f : ℕ → α) (n s : ℕ) : Prop :=
  ∀ k, k + s < n → f (k + s) = f k

private theorem period_sub {α : Type*} {f : ℕ → α} {n a b : ℕ}
    (ha : Period f n a) (hb : Period f n b) (hab : a < b) (hn : a + b ≤ n) :
    Period f n (b - a) := by
  intro k hk
  by_cases h : k + b < n
  · have eq : k + (b - a) + a = k + b := by omega
    exact (ha (k + (b - a)) (by omega)).symm.trans (eq ▸ hb k h)
  · have h₁ := ha (k - a) (by omega)
    have h₂ := hb (k - a) (by omega)
    rw [show k - a + a = k by omega] at h₁
    rw [show k - a + b = k + (b - a) by omega] at h₂
    exact h₂.trans h₁.symm

private theorem common_period {α : Type*} {f : ℕ → α} {n : ℕ}
    (a b : ℕ) (ap : 0 < a) (bp : 0 < b) (hn : a + b ≤ n)
    (pa : Period f n a) (pb : Period f n b) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ d ∣ b ∧ Period f n d := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨d, hd, da, ds, pd⟩ := common_period a (b - a) ap (by omega)
      (by omega) pa (period_sub pa pb h hn)
    have hh := dvd_add ds da
    rw [show b - a + a = b by omega] at hh
    exact ⟨d, hd, da, hh, pd⟩
  · subst b
    exact ⟨a, ap, dvd_rfl, dvd_rfl, pa⟩
  · obtain ⟨d, hd, db, ds, pd⟩ := common_period b (a - b) bp (by omega)
      (by omega) pb (period_sub pb pa h (by omega))
    have hh := dvd_add ds db
    rw [show a - b + b = a by omega] at hh
    exact ⟨d, hd, hh, db, pd⟩
termination_by a + b
decreasing_by all_goals omega

theorem unit_period {α : Type*} {f : ℕ → α} {n a b : ℕ}
    (ap : 0 < a) (bp : 0 < b) (cop : a.Coprime b) (hn : a + b ≤ n)
    (pa : Period f n a) (pb : Period f n b) : Period f n 1 := by
  obtain ⟨d, _, ha, hb, hp⟩ := common_period a b ap bp hn pa pb
  have hd := Nat.dvd_gcd ha hb
  rw [show a.gcd b = 1 from cop] at hd
  simpa [Nat.dvd_one.mp hd] using hp

private theorem period_const {α : Type*} {f : ℕ → α} {n : ℕ}
    (h : Period f n 1) (k : ℕ) (hk : k < n) : f k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h k hk).trans (ih (by omega))

def Flat (u : ℕ → ℕ → ℤ) (n m s : ℕ) : Prop :=
  ∀ x y, x + s < n → y + s < m →
    u (x + s) (y + s) - u x (y + s) = u (x + s) y - u x y

private theorem double_period {u : ℕ → ℕ → ℤ} {n m a b x y : ℕ}
    (ap : 0 < a) (bp : 0 < b) (cop : a.Coprime b) (hm : a + b ≤ m)
    (pa : Flat u n m a) (pb : Flat u n m b)
    (hx : x + a + b < n) (hy : y + 1 < m) :
    (u (x + a + b) (y + 1) - u (x + a + b) y) - (u (x + b) (y + 1) - u (x + b) y) =
      (u (x + a) (y + 1) - u (x + a) y) - (u x (y + 1) - u x y) := by
  let g (j : ℕ) := u (x + a + b) j - u (x + b) j - u (x + a) j + u x j
  have ha : Period g m a := by
    intro j hj
    have h₁ := pa (x + b) j (by omega) hj
    have h₂ := pa x j (by omega) hj
    rw [show x + b + a = x + a + b by omega] at h₁
    dsimp [g]
    omega
  have hb : Period g m b := by
    intro j hj
    have h₁ := pb (x + a) j hx hj
    have h₂ := pb x j (by omega) hj
    dsimp [g]
    omega
  have eq := unit_period ap bp cop hm ha hb y hy
  dsimp [g] at eq
  omega

private theorem zero_slope {v : ℕ → ℤ} {n a : ℕ} (hn : 3 * a < n)
    (bounded : ∀ k, k < n → -1 ≤ v k ∧ v k ≤ 1)
    (slope : Period (fun k => v (k + a) - v k) (n - a) 1) :
    Period v n a := by
  have c (k : ℕ) (hk : k + a < n) : v (k + a) - v k = v a - v 0 := by
    simpa using period_const slope k (by omega)
  have h₁ := c a (by omega)
  have h₂ := c (a + a) (by omega)
  have b₀ := bounded 0 (by omega)
  have b₃ := bounded (a + a + a) (by omega)
  intro k hk
  have h := c k hk
  omega

theorem three_stride {u : ℕ → ℕ → ℤ} {n m a b c : ℕ}
    (bits : ∀ (x y : ℕ) (_ : x < n) (_ : y < m), u x y = 0 ∨ u x y = 1)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (hn : a + b + c ≤ n) (ha : 3 * a < n) (hb : 3 * b < n)
    (mab : a + b ≤ m) (mac : a + c ≤ m) (mbc : b + c ≤ m)
    (pa : Flat u n m a) (pb : Flat u n m b) (pc : Flat u n m c) :
    Flat u n m 1 := by
  intro x y hx hy
  let v (k : ℕ) := u k (y + 1) - u k y
  have bounded (k : ℕ) (hk : k < n) : -1 ≤ v k ∧ v k ≤ 1 := by
    have h₁ := bits k (y + 1) hk hy
    have h₂ := bits k y hk (by omega)
    dsimp [v]
    omega
  have per {i j : ℕ} (ip : 0 < i) (jp : 0 < j) (cop : i.Coprime j)
      (hm : i + j ≤ m) (pi : Flat u n m i) (pj : Flat u n m j) :
      Period (fun k => v (k + i) - v k) (n - i) j := by
    intro k hk
    have h := double_period ip jp cop hm pi pj
      (x := k) (y := y) (by omega) hy
    dsimp [v]
    rw [show k + j + i = k + i + j by omega]
    exact h
  have va := zero_slope ha bounded (unit_period bp cp bc (by omega)
    (per ap bp ab mab pa pb) (per ap cp ac mac pa pc))
  have vb := zero_slope hb bounded (unit_period ap cp ac (by omega)
    (per bp ap ab.symm (by omega) pb pa) (per bp cp bc mbc pb pc))
  have eq := unit_period ap bp ab (by omega) va vb x hx
  dsimp [v] at eq
  omega

end BlockStride
```
