REPORT:

Neither `answer_P` nor `answer_notP` is proved. The sharp cubic bound was checked in Lean. For quintics, the corner argument gives a further result by hand: **every odd Boolean function of degree at most five on at most 13 bits satisfies \(\lvert\operatorname{singletonSum} f\rvert\le17/8<\sqrt5\)**. The 13-bit profile that passed the exact one-coordinate search in Turn 5 is impossible: counting disagreements that contain exactly one of two specified coordinates rules it out.

### Lean result for cubics

The proof text is the prefix of Turn 4 from `private theorem sg_mul_self` through the following theorem, stopping before `theorem partial_singleton_bound`. Lean reported no error in that prefix; the full submission failed in the later auxiliary material.

```lean
theorem cubic_singleton_bound {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 3) :
    |singletonSum f| ≤ 3 / 2 := by
  classical
  have bd (b : Bool) :
      -3 ≤ 3 * f (fun _ => b) - cornerD f b ∧
        3 * f (fun _ => b) - cornerD f b ≤ 3 := by
    rw [cornerD_bool f hb b]
    have hn : ((sens f b).card : ℝ) ≤ 6 := by exact_mod_cast sens_le_six f hb hd b
    have hz : (0 : ℝ) ≤ (sens f b).card := by positivity
    rcases hb (fun _ => b) with hc | hc <;> rw [hc] <;> constructor <;> linarith
  rw [abs_le]
  constructor <;>
    linarith [(bd false).1, (bd false).2, (bd true).1, (bd true).2, corner_identity f hd]
```

The certificate uses weights \(36,-15,4,0,0,-1,0,6\) on layers \(0,\ldots,7\). Their weighted sum annihilates each character of degree at most three, checked by `decide +kernel`. If seven coordinates were sensitive at a corner, the weighted sum of the restricted function times its corner value would instead be at least
\[
36+7\cdot15-4\binom72-\binom75-6=30.
\]
Thus the sensitivities \(s_+,s_-\) at the two constant corners are at most six. Writing their function values as \(\varepsilon_+,\varepsilon_-\), the Fourier identity proved in Lean is
\[
4\operatorname{singletonSum}f
=\varepsilon_+(3-s_+)-\varepsilon_-(3-s_-).
\]
Indeed, a degree-\(j\) character contributes the multiplier \((3-j)(1-(-1)^j)\), which for \(0\le j\le3\) is zero except at \(j=1\), where it is four. Each corner term has magnitude at most three. Majority on three signs attains the bound, since its polynomial is \((x_1+x_2+x_3-x_1x_2x_3)/2\).

### Quintics: exclusion through 13 bits

This part is an exact argument, not a Lean theorem. It suffices to treat exactly 13 bits, since adding unused coordinates preserves oddness, degree and singleton sum. Negate the output if necessary so the all-plus corner has value \(+1\). Identify an input with the set of its negative coordinates. Let \(N_j\) count the \(j\)-sets where \(f=-1\), and put \(s=N_1\).

The diagonal expectation is \(h(t)=at+bt^3+ct^5\), with \(a=\operatorname{singletonSum}f\). Put \(k=8a\). The disagreement probability \(q(p)=(1-h(1-2p))/2\) satisfies \(q'(0)=s=h'(1)\), and \(h(1)=1\). Substituting these identities into
\[
\sum_j N_j z^j=(1+z)^{13}q\!\left(\frac z{1+z}\right)
\]
and taking coefficients gives
\[
r:=N_2=15+5s-k,\qquad
N_3=115+7s-7k,\qquad
N_4=385-5s-20k.
\]
In particular \(k\) is integral. If \(k\ge19\), nonnegativity of \(N_4,N_3\) requires both \(s\le1\) and \(s\ge3\). If \(k\le-19\), the upper bounds \(N_4\le715,\ N_3\le286\) require both \(s\ge10\) and \(s\le5\). It remains to exclude \(k=\pm18\).

For a coordinate \(i\), let \(A_j\) count disagreeing \(j\)-sets containing \(i\), and write \(u=A_1,\ v=A_2,\ w=A_3\). The one-coordinate identity needed below is
\[
A_4=77u-27v+7w+35s-8r+N_3. \tag{1}
\]
To derive it, write \(Y\) for the disagreement indicator and \(G(p)=\mathbb E[Y(J\cup\{i\})-Y(J)]\), where \(J\) includes each of the other 12 coordinates independently with probability \(p\). Taking the difference lowers degree to at most four, and oddness gives \(G(1-p)=G(p)\). Hence
\[
G(p)=u+Lp+Qp^2-2(L+Q)p^3+(L+Q)p^4.
\]
Its unnormalized layer sums are \(B_j=A_{j+1}+A_j-N_j\). Extracting coefficients from \((1+z)^{12}G(z/(1+z))\) gives
\[
B_1=12u+L,\quad B_2=66u+11L+Q,\quad B_3=220u+53L+8Q.
\]
Eliminating \(L,Q\) gives (1). We also have \(\sum_i A_j=jN_j\) by counting incidences.

For \(k=-18\), the layer bounds force \(s=6\), giving \(r=63,\ N_3=283,\ N_4=715\). Every four-set disagrees, so \(A_4=\binom{12}{3}=220\) at each coordinate. Equation (1) gives \(v\equiv0\pmod7\). Since \(v\le12\), this implies \(\sum_i v\le91\), contradicting \(\sum_i v=126\).

For \(k=18\), the possible sensitivities are \(2\le s\le5\), with \(r=5s-3,\ N_3=7s-11,\ N_4=25-5s\). Three cases already fail (1):

- **\(s=2\):** At each of the eleven coordinates with \(u=0\), \(0\le17-27v+7w\le15\). This forces \(v\ge1\) and then \(w\ge2\), whereas \(\sum_i w=3N_3=9\).
- **\(s=3\):** Here \(0\le77u+19-27v+7w\le10\). The ten coordinates with \(u=0\) have \(v\ge1\); the other three have \(v\ge4\). Since \(\sum_i v=24\), at least eight of the ten have \(v=1\). At each of those, the inequality forces \(w=2,\ A_4=6\). Thus \(\sum_i A_4\ge48>4N_4=40\).
- **\(s=5\):** Here \(N_4=0\). Equation (1) gives \(v\equiv5\pmod7\) at every coordinate, so \(\sum_i v\ge65>2r=44\).

**The remaining case \(s=4\) is exactly where the one-coordinate test fails.** There are five disagreeing four-sets. For distinct coordinates \(i,j\), let \(D_{ij}\) count those containing exactly one of \(i,j\). I claim \(5\mid D_{ij}\).

Fix \(i,j\) to opposite signs and average the two orientations, obtaining a function \(g\) on the other 11 signs. It is odd, has degree at most five, and has dyadic rational Fourier coefficients. For a three-set \(J\) of the remaining coordinates, \(1-g(J)\) counts the disagreements among \(J\cup\{i\}\) and \(J\cup\{j\}\). Therefore
\[
D_{ij}=\binom{11}{3}-\sum_{|J|=3}g(J).
\]
A degree-\(d\) character sums on this layer to
\[
\sum_{\ell=0}^3(-1)^\ell\binom d\ell\binom{11-d}{3-\ell}.
\]
For \(d=1,3,5\) these values are \(75,-5,-5\); no other degrees occur in \(g\). Since \(\binom{11}{3}=165\), it follows that \(D_{ij}\in5\mathbb Z[1/2]\). As it is an integer, it is divisible by five.

Now form the incidence matrix whose rows are the five disagreeing four-sets. The Hamming distance between columns \(i,j\) is \(D_{ij}\), hence is zero or five. Every column is identical or complementary to the first column. The matrix can therefore have at most two distinct rows, contradicting the five distinct sets. This excludes the last case and proves \(|a|\le17/8\).

Two consequences delimit the result. First, the odd lift \(z f(zx)\) and its reflection in \(z\) give the same bound for **arbitrary** Boolean quintics on at most **12** bits: the lifts have degree at most five and singleton sums \(a\pm\mathbb E f\). Second, the specific **15-bit** profile in the notes is also impossible for an odd quintic. The same row extraction with 14 remaining coordinates gives \(A_4=156u+15-44v+9w\). At a coordinate with \(u=0\), one has \(w\le N_3=1\): if \(v=0\) then \(A_4\ge15>N_4=14\), and if \(v\ge1\) then \(A_4<0\).

Thus conditioning on coordinates gives constraints that the diagonal profile misses. The pair count rules out even a profile that passed all the one-coordinate incidence tests. It does not bound quintics in arbitrary arity or singleton sums in unbounded degree, so it does not decide \(P\).
