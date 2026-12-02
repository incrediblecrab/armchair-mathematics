REPORT:

**The two-translate Hall-deficiency hypothesis is false for every \(n,B,h\).** The exact search found zero deficiencies in 1,151,618 affine pair classes: all pairs through \(n=18\), and all pairs with \(s\le8\) for \(19\le n\le23\). In 911,222 classes the core contained no third translate; in the remaining 240,396, explicit rankwise matchings were perfect. The following argument explains why this construction can never beat the star.

Write \(A=U\setminus V\), \(C=V\setminus U\), and \(s=|A|=|C|\). First match \(U\) to \(V\): their intersection is too small to contain a translate. The remaining vertices split into balanced ranks \(1\le k<s\). Match a left vertex \(U\cup X\) to a right vertex \(V\cup(A\setminus D)\), where \(X\subset C\), \(D\subset A\), and \(|X|=|D|=k\). Their intersection is \((U\setminus D)\cup X\), of size exactly \(|B|\). Thus a cell \((X,D)\) is forbidden **for the matching** precisely when this intersection equals a translate \(T=B+g\).

The key bound is that each row and column has at most \(s/2\) forbidden cells. To see it, put \(W=B+h-g\). Since \(U\cap V\subseteq T\subseteq U\cup V\), the symmetric-difference distances from \(T\) to \(U,V\) sum to \(|U\triangle V|\). For \(W\) those two distances are interchanged, so \(U\cap V\subseteq W\subseteq U\cup V\) as well. Splitting \(C\) and \(A\) along \(W\), then translating by \(g\), gives
\[
 C+g=(C\setminus X)\,\dot\cup\,(X+h),\qquad
 A+g=(A\setminus D)\,\dot\cup\,(D+h).
\]
For either \((P,E)=(C,X)\) or \((A,D)\), fixing \(E\) therefore fixes \(P+g\). At most \(|\operatorname{Stab}(P)|\) shifts can give that translate. This stabilizer size divides \(s\), and it cannot equal \(s\) when a forbidden cell exists: then \(P\) would be a single coset, whereas the displayed identity makes \(P+g\) meet **both** disjoint cosets \(P\) and \(P+h\), since \(0<k<s\). This proves the bound. An independent labelled enumeration through \(n=13\) checked the identities on all 31,520 intermediate shift triples; the largest forbidden fraction of a rank was exactly \(1/2\).

Each rank has \(m=\binom{s}{k}\ge s\) vertices per side. Its conflict graph thus has minimum degree at least \(m-s/2\ge m/2\), which guarantees a perfect matching by Hall’s theorem. Pairing each matched core pair with complementary outside masks preserves its incompatibility. Including the core \(K=U\cup V\), the exact maximum among families whose members all contain \(U\) or \(V\) is therefore
\[
2^s\,2^{n-|K|}=2^{n-|B|},
\]
attained by the \(U\)-star. This rules out the proposed counterexample mechanism, not counterexamples among unrestricted families.
