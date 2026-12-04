REPORT: The six-dimensional fan hypothesis is ruled out. Every complete six-dimensional rational simplicial fan with a \(C_{12}\)-action has \((A^3)^{C_{12}}\ne0\), even without projectivity. The exact character screen below covers all rational representation types, not just the example fans. This eliminates the proposed local obstruction; it does not settle Question 4.36.

**Degree-two exclusion.** Let \(X\) be the toric variety of a complete simplicial fan of dimension \(e\ge2\). Pullback to a smooth equivariant projective toric refinement \(Y\) is injective on \(A^1_{\mathbb R}(X)\): a piecewise-linear function that becomes globally linear on a refinement was already globally linear. Such a refinement can be obtained by first taking the projective arrangement fan of the wall hyperplanes, then resolving equivariantly. Choose an invariant ample class \(u\) on \(Y\).

If \((A^2(X))^G=0\), averaging \(xy\) gives \(\int_Y xy\,u^{e-2}=0\) for every pair of pulled-back divisor classes. By Hodge index this real totally isotropic subspace has dimension at most one. But the sum \(D\) of all ray divisors is invariant and nonzero: no linear functional takes value \(1\) on all the positively spanning primitive rays. In rank one, \(D\) therefore generates \(A^1\), and \(D^2\ne0\) because the ring is generated in degree one and \(A^e\ne0\). This is a contradiction. Poincaré duality gives the same exclusion in degree \(e-2\).

In particular, **a \(G\)-stable cone on one, two, or three rays rules out a six-fan hit immediately**. Its complete link has dimension five, four, or three, respectively, and has an invariant in degree three by the degree-two exclusion, the invariant divisor \(D\), or the invariant top class. The closed-star restriction surjects onto the reduced link ring, so this invariant lifts.

**Orbit and signature checks.** Write \(W\) for the six-dimensional lattice representation and \(b_i=\dim(A^i)^G\). If \(R,E\) are the numbers of ray and edge orbits, the degree-one and degree-two Stanley–Reisner monomials give
\[
 b_1=R-\dim W^G,\qquad
 b_2=R+E-\sum_{[v]\text{ ray orbit}}\dim W^{G_v}+\dim(\wedge^2W)^G.
\]
The equivariant signature identity gives
\[
 \operatorname{sign}\bigl((A^3_{\mathbb R})^G\bigr)
 =\sum_{i=0}^6(-1)^i b_i=2(1-b_1+b_2)-b_3.
\]
Indeed, the signature index of the compact complex toric orbifold is its equivariant \(\chi_y\) at \(y=1\), and its Dolbeault cohomology is diagonal with \(H^{i,i}=A^i_{\mathbb C}\). Thus the proposed necessary test \(b_3=0\Rightarrow b_2=b_1-1\) holds.

Here are two exact checks with **negative generator trace**. Use plane fans \(S,H,T\) whose rays are the orbit of \((1,0)\) under the square quarter-turn, \(D(x,y)=(x-y,x)\), and \(C(x,y)=(-y,x-y)\), respectively; cones join consecutive rays. The first action is the product of the indicated rotations. On the second product use \(g(v,w,z)=(w,Dv,Cz)\). Write \(c_q=\operatorname{tr}(g^{12/q}\mid A^3)\).

| Fan | \((R,E,\sum\dim W^{G_v},\dim(\wedge^2W)^G)\) | \((b_1,b_2,b_3)\) | \((c_1,c_2,c_3,c_4,c_6,c_{12})\) |
|---|---|---|---|
| \(S\times H\times H\) | \((3,13,10,5)\) | \((3,11,12)\) | \((52,52,10,8,10,-4)\) |
| \(H\times H\times T\), twisted | \((2,8,8,3)\) | \((2,5,5)\) | \((34,14,7,2,-1,-1)\) |

For a plane factor the trace polynomial is \(1+(\#\text{fixed rays}-\operatorname{tr}W_{\rm plane})t+t^2\); a swapped pair uses the trace polynomial of the return map at \(t^2\). As an independent signature check on the first row, the product of the three plane signature characters is \(18\) at each generator and zero elsewhere. Its average is \(6=2(1-3+11)-12\).

**Exhaustive six-fan screen.** For an element \(h\), a fixed Stanley–Reisner monomial has constant exponents on each ray cycle of its support. Slice the fan by \(W^h\) and partition that complete slice into half-open maximal cones using a generic displacement. For a maximal slice with carrier \(\tau\), multiplication by \(\det(1-th\mid W)\) cancels one denominator \(1-t^\ell\) per ray cycle of length \(\ell\). Its contribution is therefore
\[
 t^j\det(1-th\mid W/\langle\tau\rangle),
\]
where \(j\) is the sum of the cycle lengths on the open sides. The quotient has no fixed direction. Consequently all coefficients are nonnegative if every nontrivial eigenvalue of \(h\) has prime-power order. If \(W^h=0\), the entire trace polynomial is simply \(\det(1-th\mid W)\). Also \(c_1>0\), since the ring is generated in degree one with nonzero degree six.

First take a faithful action. If \(W^g\ne0\), a ray of the fixed slice has a carrier consisting of a single ray cycle. Unless the small-cone exclusion applies, its length must be four or six. Six would exhaust \(W\) with an action of order six. Four forces \(W=\mathbb Q[C_4]\oplus U\), with \(U\) of type \(\Phi_3\) or \(\Phi_6\). There are no nonconstant fixed monomials through degree three, so \(c_{12}=[t^3](1-t^4)\det(1-tg\mid U)=0\). Moreover \(g^2\) has only orders \(1,2,3\) as eigenvalue orders, so \(c_6\ge0\). The full average is positive.

It remains to screen \(W^g=0\). The table gives every type containing \(\Phi_{12}\), and every other faithful type with \(c_{12}<0\). Products denote determinant polynomials.

| Type of \(W\) | \(c_{12}\) | \(c_6\) | Additional exact trace |
|---|---:|---:|---|
| \(\Phi_{12}\Phi_3\) | \(-1\) | \(-1\) | \(c_3=7\) |
| \(\Phi_{12}\Phi_6\) | \(1\) | \(-1\) | \(c_3=7\) |
| \(\Phi_{12}\Phi_4\) | \(0\) | \(2\) | |
| \(\Phi_{12}\Phi_2^2\) | \(-2\) | \(3r-10\ge2\) | \(c_4=4\) |
| \(\Phi_4^2\Phi_6\) | \(-2\) | \(14\) | |
| \(\Phi_4\Phi_6^2\) | \(-4\) | \(10\) | |

In the variable row, \(g^2\) fixes a plane and its moving part is \(\Phi_6^2\). Every stable cone is pointwise fixed: any nontrivial ray cycle would require an eigenvalue of order two or three. The fixed plane fan has \(r\ge4\) rays since \(g\) acts antipodally. Thus \(c_6=[t^3](1+(r-2)t+t^2)\Phi_6^2=3r-10\). All omitted faithful types have \(c_{12}\ge0\) by multiplying the degree-six cyclotomic factors, and have \(c_6\ge0\) because squaring introduces no order-six eigenvalue. In every row,
\[
 12b_3=c_1+c_2+2c_3+2c_4+2c_6+4c_{12}>0.
\]

Finally, a nonfaithful image has prime-power order, is trivial, or has order six. Only the last needs checking. With a fixed direction and no small stable cone, the generator must have a six-cycle carrier, giving trace zero in degree three. Without a fixed direction its determinant is \((1+t)^s\Phi_3^a\Phi_6^b\), with \(s+2a+2b=6\). For \(s>0\) its cubic coefficient is nonnegative by expansion. For \(s=0\) its absolute value is at most \([t^3]\Phi_3^3=7\), while each of the two order-three elements has trace exactly \(7\). The identity contribution again makes the average strictly positive.
