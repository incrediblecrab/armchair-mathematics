REPORT:

The hypothesis is **true and sharp** over every algebraically closed field: the minimum \(H_T(2)\) for a length-19 scheme in a finite cubic base in \(\mathbb P^4\) is **10**. Consequently, the length-35 residual \(Y\) with \(H_Y(4)\le30\) cannot lie on a quadric. This rules out that case, not the general conjecture.

Suppose \(H_T(2)\le9\). Since \(\dim S_2=15\), choose a six-dimensional space \(V\subset I_T(2)\). Height one is impossible: quadrics divisible by a fixed linear form span only five dimensions, and those divisible by a fixed irreducible quadric span only one.

**Height at least three.** Three quadrics from \(V\) and a general cubic from the finite base form a \((2,2,2,3)\) complete intersection \(X\). Its length is 24, its Artinian socle degree is 5, and \(H_X(2)=15-3=12\). The residual \(R\) has length 5, but linkage gives
\[
H_R(2)=12-19+H_T(2)\le2.
\]
This is impossible: the Hilbert function of a finite scheme starts at 1 and increases strictly until it reaches its length, so \(H_R(2)\ge3\).

**Height two.** Take an integral surface component \(D\) of the common zero locus of \(V\). If \(D\) is nondegenerate, project from a smooth point \(p\in D\). The image closure is a nondegenerate integral surface in \(\mathbb P^3\): if its dimension were smaller, \(D\) would be swept out by lines through \(p\), all contained in the tangent plane at \(p\). The image is therefore a hypersurface of degree at least two, with at most one independent quadric equation. Quadrics through \(D\) singular at \(p\) descend to quadrics through this image; the differentials of the remaining quadrics lie in the two-dimensional conormal space at \(p\). Thus \(\dim I_D(2)\le1+2=3\), excluding this case.

If \(D\) spans a hyperplane \(L=0\), it is a hypersurface there. Since \(\dim LS_1=5<6\), a quadric from \(V\) restricts nontrivially, so \(D\) has degree two and \(V=LS_1+\langle Q\rangle\). Saturation of \(I_T\) gives \(L\in I_T\) from \(LS_1\subset I_T\). Hence \(T\subset D\) scheme-theoretically, and two general restricted cubics give \(\deg T\le2\cdot3\cdot3=18\).

**Plane component.** Write its ideal as \((L,M)\), and put \(k=\dim(V\cap LS_1)\). On \(H=V(L)\), the restricted quadrics are \(\bar M\) times a space of \(6-k\) independent linear forms. Since \(H\simeq\mathbb P^3\), this gives \(2\le k\le5\).

Let \(B=\operatorname{Res}_L(T)\), \(E=T\cap H\), and \(C=\operatorname{Res}_{\bar M}(E)\) inside \(H\). The \(k\) independent quotients by \(L\) belong to \(I_T:L\), so \(B\subset\mathbb P^{4-k}\). Likewise the \(6-k\) independent quotients by \(\bar M\) belong to \(I_{E,H}:\bar M\), so \(C\subset\mathbb P^{k-3}\). These are ideal containments, valid for nonreduced schemes. The two residual exact sequences give
\[
\deg T=\deg B+\deg C+\deg(T\cap V(L,M)).
\]
A subscheme of the finite cubic base contained in \(\mathbb P^n\) has length at most \(3^n\), by cutting with \(n\) general restricted cubics; \(\mathbb P^{-1}\) is empty. The plane term is at most 9, giving the exhaustive caps:

| \(k\) | \(\deg B\le\) | \(\deg C\le\) | \(\deg T\le\) |
|---:|---:|---:|---:|
| 2 | 9 | 0 | 18 |
| 3 | 3 | 1 | 13 |
| 4 | 1 | 3 | 13 |
| 5 | 0 | 9 | 18 |

**Sharpness certificate.** Choose \(t\notin\{0,1\}\) and \(A=\{0,1,t\}\). Take the 18 points \([1:a:b:c:0]\) with \(a,b\in A\), \(c\in\{0,1\}\), then add \([1:0:0:t:0]\). All lie in the finite cubic grid cut out by \(\prod_{s\in A}(x_i-sx_0)\), \(1\le i\le4\). On the 18-point grid the only affine quadratic relation in \(a,b,c\), up to scalar, is \(c(c-1)\): after division by it the coordinate degrees are below the respective grid sizes, so interpolation is injective. At the added point this relation evaluates to \(t(t-1)\ne0\). Thus the quadratic ranks are exactly **9 at length 18** and **10 at length 19**.

Finally, a quadric \(Q\) through the proposed \(Y\), together with three general base cubics, would give a \((2,3,3,3)\) link. Its residual has length \(54-35=19\) and lies in a finite cubic base: use the three cubics and all linear multiples of \(Q\). Linkage gives \(H_T(2)=14-35+H_Y(4)\le9\), contradicting the proved bound. Hence \(I_Y(2)=0\); no counterexample to Conjecture 1.2 arises from this case.
