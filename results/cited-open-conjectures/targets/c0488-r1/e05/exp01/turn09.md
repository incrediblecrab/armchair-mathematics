REPORT:

**The 35-point residual is ruled out.** The exact computation gives \(u_9(3,4)=45=H'_6(3,4)\), not a counterexample. The decisive step was to split by \(\ell\) and by \(Q\) **in both orders**. This works for a split quadric, a double plane, and an irreducible cone. It does not settle the conjecture at other parameters.

Suppose nine independent cubics with finite base locus vanish on a set \(Z\) of 46 distinct points. Choose four of the cubics forming a complete intersection and take an Artinian reduction. Its Hilbert vector is \(U=(1,4,10,16,19,16,10,4,1)\). The Artinian link \(A=R/I\) of \(Z\) has length \(81-46=35\), and its Hilbert vector \(a\) satisfies
\[
\sum_{i\ge5}a_i=\sum_{j=0}^3 U_j-h_Z(3)\ge 31-(35-9)=5.
\]
Thus \(\sum_{i=0}^4a_i\le30\). This reduction does **not** require the complete intersection to be reduced.

**Exact enumeration.** For a complete-intersection type \(t\), I computed \(U(t)\) from \(\prod_{d\in t}(1+\cdots+z^{d-1})\). I tested \(0\le h\le U(t)\), \(h_0=1\) for nonzero vectors, and Macaulay growth, strictly from degree \(i\ge2\) whenever \(h_i>0\) (Corollary 2.12). I repeated these tests to depth three on the following necessary cases:

- The link, with vector \(U(t)_i-h_{s-i}\), where \(s=\sum_{d\in t}(d-1)\).
- The same quotient in its \(e=h_1\) essential variables, with type \((3)^e\), and also type \((2,3^{e-1})\) if \(h_2<\binom{e+1}{2}\). These types are valid because the cubics have no projective base point, so they can extend any nonzero quadric to a regular sequence.

Starting with **all** length-35 vectors satisfying the cumulative bound, without assuming \(I_2=0\) or bounding the degree-six tail, left the seven rows below. Every row has \(a_3\le10\). Hence \(\mathbb P(I_3)\) meets the closed family of cubics \(\ell Q\) in the hypothesis: the family has dimension \(3+2+5=10\) in \(\mathbb P^{19}\), and a general member determines its vertex, plane, and irreducible quadric uniquely.

Let \(b,c,e,g\) be the vectors of \(R/(I,\ell),R/(I:\ell),R/(I,Q),R/(I:Q)\), respectively. I enumerated the two decompositions \(a=b+zc=e+z^2g\), using type \((3,3,3)\) for \(b,g\) and \((2,3,3,3)\) for \(c,e\). Crucially, \(\ell Q\in I\) gives **both** \(g\le b\) and \(c\le e\) degree by degree.

| \((a_2,a_3,a_4,a_5)\), with \(a=(1,4,\ldots,0,0,0)\) | Forward pairs | Reverse pairs | Combinations with \(g\le b\) | Also \(c\le e\) |
|---|---:|---:|---:|---:|
| \((7,9,9,5)\) | 2 | 14 | 10 | 2 |
| \((10,7,7,6)\) | 3 | 2 | 0 | 0 |
| \((10,7,8,5)\) | 0 | 8 | 0 | 0 |
| \((10,8,6,6)\) | 4 | 1 | 0 | 0 |
| \((10,8,7,5)\) | 5 | 6 | 7 | 0 |
| \((10,9,6,5)\) | 8 | 2 | 0 | 0 |
| \((10,10,5,5)\) | 5 | 1 | 1 | 0 |

The original one-order tests, including \(B\twoheadrightarrow C/\ell C\), left 73 numerical triples under the hypothesis’s filters. The two-order test eliminates **every quadric-free row**, without needing different exclusions for split and irreducible \(Q\).

The sole remaining vector, \((1,4,7,9,9,5)\), is impossible independently of the split. Its ideal has three independent quadrics. If two are coprime, extend them by two cubics: the \((2,2,3,3)\) complete intersection has degree-four dimension **8**, below the required **9**. Otherwise all three quadrics share a linear factor \(L\): the space of quadrics cannot be a finite union of proper subspaces defined by divisibility by individual factors of one fixed quadric. Their three independent linear cofactors lie in \(I:L\). Splitting by \(L\) then gives
\[
\operatorname{length} A\le 3^3+3=30<35.
\]

**Sharpness control.** Over \(\overline{\mathbb Q}\), in coordinates \([t:x:y:z:w]\), take \(v(v-t)(v-2t)\) for \(v=x,y,z,w\), together with \((x-2t)(y-2t)u\) for \(u=t,x,y,z,w\). The computed coefficient rank is **9**. The first four forms cut out the affine \(3^4\) grid with no points at infinity; the other five retain exactly the **45** points with \(x=2\) or \(y=2\) in the chart \(t=1\). Their cubic evaluation rank is **26**. The construction works over any algebraically closed field by choosing three distinct grid scalars. From the paper’s ordering, \(\omega'_6=(1,2,0,0,0)\), giving \(H'_6=27+18=45\).
