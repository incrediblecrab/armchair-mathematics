I don’t have a Lean proof of `answer_P` or `answer_notP`. I can rule out the **entire six-bit tie-rule family in the third attack** by hand: every proposed 18-bit function has degree at least **12** after every invertible XOR recoding. There is an explicit affine-flat witness for each tie rule, so no search over bases is needed. This is a partial result, not a Lean-verified settlement of \(P\).

### XOR recoding: a uniform flat witness

Use bit \(1\) for sign \(-1\). Take as the baseline \(h_0\) majority on the first five coordinates, ignoring coordinate 6. It agrees with six-bit majority off the ties. Encode an antipodal tie rule by a graph \(E\) on \([5]\): include \(ij\) exactly when the rule flips \(h_0\) on the negative-coordinate set \(\{i,j,6\}\) and its complement. This parametrizes all \(2^{10}\) rules.

Parametrize odd Walsh masks by \((u,z)\), where \(u\in\mathbb F_2^5\) and \(z=1+|u|\pmod 2\). Write \(a(u)=16\widehat h(u,z)\), \(t=|E|\), and let \(c(u)\) count edges crossing the cut specified by \(u\). Each flipped pair contributes \(-(-1)^{z+u_i+u_j}\) to \(a(u)\), so
\[
a(u)=16\widehat h_0(u,z)-(-1)^z\bigl(t-2c(u)\bigr).
\]
The baseline term is zero for \(z=1\); for \(z=0\) it is \(6,-2,6\) at weights \(1,3,5\), respectively.

* If \(t\) is odd, \(a(u)\) is odd for every \(u\). The entire odd-mask 5-flat is supported.
* If \(t\) is even, let \(v_i=1+\deg_E(i)\pmod 2\). Dividing the identity by two and reducing modulo two gives
  \[
  a(u)/2\equiv t/2+v\cdot u\pmod 2,
  \]
  since \(c(u)\equiv\sum_i\deg_E(i)u_i\pmod 2\). The vector \(v\) is nonzero: its coordinate sum is \(5+2t\equiv1\pmod 2\). Thus **\(v\cdot u=1+t/2\pmod 2\)** specifies a supported affine 4-flat.

Now \(\mathrm{Maj}_3(x,y,z)=(x+y+z-xyz)/2\). The product of three supported 4-flats is a supported 12-flat: its masks are nonempty in every block, so the three linear terms cannot cancel the product coefficient. Invertible recoding preserves affine dimension. In any coordinates a 12-flat projects surjectively onto some 12 pivot coordinates, hence contains a mask of weight at least 12. Meanwhile every 18-bit Boolean function, recoded or not, satisfies
\[
L\le \mathbb E\left|\sum_{i=1}^{18}X_i\right|
=\frac{18\binom{18}{9}}{2^{18}}<\sqrt{12}.
\]
Thus this family cannot amplify, even without the sharper \(45/16\) basis-sum bound.

### Bernstein simulation: what the classical results give

The relevant classical notion is **Lorentz degree**: here one needs nonnegative degree-\(m\) Bernstein representations of *both* the smoothed polynomial \(Q\) and \(1-Q\). Pólya’s positivity theorem gives eventual positivity for strictly positive polynomials on a simplex, not the desired degree bound. The Bernoulli-factory results of Keane–O’Brien and Nacu–Peres concern variable stopping times; they do not supply a deterministic coin budget of the stated size.

The proposed implication works. If \(R\sim\mathrm{Bin}(m,1/2)\) and \(Y\) is the simulator’s acceptance bit, the score identity gives
\[
Q'(1/2)=\operatorname{Cov}(Y,4R-2m),\qquad |L|/2=|Q'(1/2)|\le\sqrt m.
\]
For a balanced seed, disjoint \(k\)-fold composition raises \(L\) to \(L^k\), has degree at most \(d^k\), and uses \(n^k\) inputs. The proposed budget would give \(|L|^{2k}\le d^k\,O(\mathrm{poly}(k))\), hence \(|L|\le\sqrt d\). For general \(f\), the antipodal lift \(g(x,z)=z f(zx)\) has degree at most \(d+1\); orienting the new input gives \(L(g)=L(f)+|\mathbb Ef|\). This yields \(P\), since \(d=0\) is trivial.

**Boolean structure is essential to the missing budget estimate.** The classical Bernstein inequality applied to the diagonal sign-bias polynomial gives the unconditional bound \(|L|\le d\). For odd \(d\), the bounded probability polynomial \(q(p)=(1+T_d(2p-1))/2\) has \(|q'(1/2)|=d\), so even after the proposed smoothing its simulation needs \(m\ge d^2/4\). Range and degree alone therefore cannot prove the estimate. Odd majority gives the known lower order \(L\sim\sqrt{2d/\pi}\).

### Cylinder flips: a useful distinction

A **monochromatic subcube partition** of width \(w\) gives a genuine special case: \(L^2\le w\), without assuming a depth-\(w\) decision tree. Indeed, let \(A\) be the cell containing the uniform input and \(S=\sum_iX_i\). Then \(\operatorname{Var}(S\mid A)=n-\operatorname{codim}(A)\), so total variance gives \(\operatorname{Var}(\mathbb E[S\mid A])=\mathbb E[\operatorname{codim}(A)]\). Since \(f\) is cell-measurable, Cauchy–Schwarz bounds \(L^2=\operatorname{Cov}(f,S)^2\) by this expected codimension. A **sequence of overlapping flips** need not yield such a partition of comparable width, so this argument does not rule out the septic search.

I don’t know an established theorem giving the required Bernstein budget or settling the unrestricted \(O(\sqrt d)\) bound. I have no computed simulation minima or septic flip trace to report.
