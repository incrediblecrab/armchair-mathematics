REPORT:

**No counterexample. The split-cubic criterion holds in every characteristic, and it proves \(u_{11}(3,4)=37\).** It also rules out a 40-point counterexample at \(r=10\) lying on a quadric. The case there that remains open in this test is a 40-point set with no quadric and \(h_Z(3)=10\).

**Exact computation.** Among all order ideals \(D\subseteq\{0,1,2\}^4\), the minima were:

| \(|D|\) | 14 | 16 | 37 | 38 | 39 | 40 |
|---|---:|---:|---:|---:|---:|---:|
| \(\min_D\#\{v\in D:|v|\le3\}\) | 13 | 14 | 24 | 25 | 25 | 26 |

Here \(|v|\) is total degree. One exhaustive computation enumerated the 980 ternary downsets and optimized over three nested slices \(D_0\supseteq D_1\supseteq D_2\). For all 82 possible lengths, the minimum agreed with the count in the ascending lexicographic prefix of that length.

**Why the box bound applies.** After Artinian reduction, write \(S=\kappa[x_1,\dots,x_4]\) and \(I\) for the reduced ideal, choosing the reduction hyperplane to avoid the finite cubic base. Then \(I_3\) is basepoint-free. If \(h_T(3)\le9\), then \(\dim\mathbb P(I_3)\ge10\). The products of three linear forms form a closed 9-dimensional variety in \(\mathbb P^{19}\): the multiplication map from \((\mathbb P^3)^3\) has finite fibers by unique factorization. The projective dimension theorem therefore gives a product \(L_1L_2L_3\in I_3\). Basepoint-freeness lets us complete it to a regular sequence with three other cubics. Modulo **each** \(L_i\), those other cubics still form a ternary regular sequence.

For the ternary input, let \(U=I_2\), \(k=\dim U\), and \(C\) be the span of a regular cubic triple. Then \(\dim(C\cap S_1U)\le\operatorname{ht}(U)\), since any independent subcollection of \(C\) is regular. The lower bounds for \(\dim S_1U-\operatorname{ht}(U)\), for \(k=0,\ldots,6\), are
\[
(0,2,4,5,6,7,7).
\]
These bounds are characteristic-free. At height one, two or more independent quadrics share a linear factor, giving product dimensions \(5,6\) for \(k=2,3\). At height two, a regular quadratic pair gives six products, and a linear nonzerodivisor modulo the pair gives at least \(k-2\) more. At height three, a regular quadratic triple gives nine products, and any extra quadric reaches the remaining cubic socle by perfect pairing. The singleton case gives three products.

The seven bounds **exactly equal** the minimum upper-shadow sizes for \(k\) degree-two monomials in the ternary cube. Thus they prove the required \(2\to3\) inequality. The \(0\to1\) and \(1\to2\) inequalities are ordinary polynomial-ring bounds. Annihilator duality in the socle-six cubic complete intersection gives the complementary three degree pairs, since it sends a quotient profile \(h(j)\) to \(N_j-h(6-j)\), with \(N_j\) the ternary cube layer size.

For the lifting step, fix a target transition \(t\to t+1\). Start with \(I_0=I\); at step \(i=0,1,2\), choose a remaining factor \(L\) maximizing the degree-\((t-i)\) Hilbert value of \(S/(I_i,L)\), then set \(I_{i+1}=I_i:L\). Let \(a_i,b_i\) be the trace values in degrees \(t-i,t+1-i\). The colon exact sequences give \(h(t)=\sum a_i\), \(h(t+1)=\sum b_i\), since \(I_3=S\) at the end of this filtration. If \(g_j\) is the ternary box growth cap, then \(b_i\le g_{t-i}(a_i)\). Crucially, \(b_i\le a_{i-1}\) for \(i=1,2\): the current factor was available at the preceding maximization in that same degree, and the colon ideal has only grown. This argument uses neither distinct factors nor division by a characteristic-dependent integer.

For each fixed \(\sum a_i\), maximizing
\[
g_t(a_0)+\min\{g_{t-1}(a_1),a_0\}
          +\min\{g_{t-2}(a_2),a_1\}
\]
gave exactly the four-variable box cap in **all eight adjacent degree pairs** (with \(g_{-1}(0)=1\) at the lower boundary and zero growth outside the layers otherwise). Independently, all 657,442 four-variable degree subsets were checked: in every layer an ascending lex prefix attains the cap, and its allowed next monomials form a prefix. Taking prefixes of the actual Hilbert values therefore gives one downset realizing the **entire** Hilbert function, not merely a bound on its length.

**Application.** The paper’s eighth tuple is \((1,1,0,1,0)\), giving \(27+9+1=37\). An excess at \(r=11\) gives 38 points \(Z\) with \(H_Z(3)\le35-11=24\). Without a quadric, \(H_Z(2)=15\), so \(h_Z(3)\le9\); the criterion and the size-38 row require \(H_Z(3)\ge25\). With a quadric, link in a \((2,3,3,3)\) complete intersection \(X\). Its length is 54, its socle degree is seven, and \(H_X(3)=27\). The residual \(T\) has length 16 and
\[
H_T(3)=27-38+H_Z(3)\le13.
\]
Macaulay growth then gives \(h_T(3)\le5\). The residual has finite cubic base because it lies in \(X\), so the size-16 row requires \(H_T(3)\ge14\). Both branches contradict excess; Proposition 1.4 supplies the matching lower bound.

At \(r=10\) the seventh tuple gives 39. In the quadric branch the same link leaves length \(54-40=14\) with \(H_T(3)\le27-40+25=12\), hence \(h_T(3)\le4\). The size-14 minimum is 13, again a contradiction. Without a quadric the budget gives only \(h_Z(3)\le10\); at equality the dimension argument no longer forces a split cubic.
