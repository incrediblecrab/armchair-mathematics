**The proposed \(E_8/E_7\) search can be ruled out exactly:** none of the maximal tops of codimension \(1\) through \(4\) gives a counterexample. In codimension \(1\), the degrees \(119\) and \(120\) occur at \(w_J\) and \(s_7w_J\), so the latter is a detector. In codimensions \(2\) through \(4\), zero defect at \(x\) forces zero defect everywhere in \([x,w]\). I do not have a certified counterexample or a null result for either affine search.

**1. Finite \(E_8\): the highest-root orbit gives the exclusion.** This is a deduction from the classical root tables (Bourbaki, *Groupes et algèbres de Lie*, Chapters IV–VI) and the parabolic representative machinery in Humphreys, *Reflection Groups and Coxeter Groups* (1990), not a claim that either source discusses this conjecture.

Normalize roots to squared length \(2\), let \(\theta\) be the highest root, and encode the coset of \(u\) by \(a(u)=-u\theta\). Locally name the simple roots \(\alpha_0,\alpha_1,\ldots\) along the long arm, starting with the paper’s node \(7\) and walking inward. Put \(R_i=\theta-\sum_{j<i}\alpha_j\). The useful entries of the root table, for \(c=\sum c_j\alpha_j\), are
\[
(c,R_0)=c_0,\qquad (c,R_i)=c_i-c_{i-1}\quad(1\le i\le3).
\]
In particular, \(R_i\) has just one positive simple-root pairing for \(0\le i\le3\), at \(\alpha_i\), and reflecting there gives \(R_{i+1}\). Since \(w_0=-1\), growing a minimal representative \(w_0u\) by left simple reflections starts its orbit root at \(\theta\) and moves at positive pairings. Thus there is a unique coset at each codimension through \(4\). For the top of codimension \(k\), the omitted cosets are exactly \(R_0,\ldots,R_{k-1}\): every longer minimal representative has a reduced suffix of length \(k\), and multiplication by \(w_0\) reverses Bruhat order.

For \(a=a(x)\) inside the interval, exactly one reflection sends \(a\) to an omitted root \(R_i\) if \((a,R_i)=1\) or \(a=-R_i\), and none does otherwise. Hence \(q_w(x)=0\) precisely when all \(k\) omitted roots are reached. They have pairwise inner product \(1\), so for \(k\ge2\) an antipode cannot reach the others. Consequently \((a,R_i)=1\) for every \(i<k\), giving \(a_i=i+1\) for \(0\le i<k\).

Now take **any** \(x\le z\le w\) and write \(b=a(z)\). Dominance of \(\theta\) gives \(b-a\) coefficientwise nonnegative along an upward Bruhat chain. But \(b\ne R_i\), so \((b,R_i)\le1\). The displayed formulas force \(b_0=1\), then successively \(b_i=i+1\). Thus \(b\) still reaches every omitted root and \(q_w(z)=0\). The same proof works for \(k=1\) except at \(a=-\theta\). Its maximal lift is \(x=w_J\); the upward maximal lift \(s_7w_J\) has orbit root \(-R_1\), which cannot reach the omitted \(\theta\) by reflection. This gives the stated degrees directly from \(d_w\).

**2. Affine \(A_3\): use affine permutation windows and strong exchange.** Björner–Brenti, *Affine permutations of type A* (1996), provides the window model; Dyer, *On the “Bruhat graph” of a Coxeter system* (1991), is relevant for reflection edges. In a window \([h_1,h_2,h_3,h_4]\) with \(h_{i+4}=h_i+4\), the exact maximal-lift test for this \(J\) is
\[
h_4-4>h_1,\qquad h_2>h_3.
\]
For each upper endpoint \(v\), deleting each position of **one** reduced word and evaluating the resulting group element gives every downward reflection neighbor exactly once, by strong exchange. Do not discard nonreduced deletion words: those give precisely the edges a cover-only scan misses. Count degrees before applying the window test; apply it only to the potential detectors. This tests the proposed parity mechanism without assuming it is the only way detection can fail.

**3. Affine \(G_2\): use the spherical dominance polygon as an independent degree calculation.** The classical spherical affine-Grassmannian construction used in Lusztig, *Singularities, character formulas, and a \(q\)-analog of weight multiplicities* (1983), gives a shortcut for these particular tops. The orbit points below the maximal double-coset representative are
\[
P=Q^\vee\cap\operatorname{conv}(W_{\mathrm f}\lambda):
\]
equivalently, the dominant translate of the point is at most \(\lambda\) in coroot dominance order. In \(G_2\) the coweight and coroot lattices agree. Intersect each of the six coroot lines through \(p\) with this polygon and count its lattice points other than \(p\). Their sum plus \(6\) is \(d_w\): there is one affine reflection per other point on a line and one fixing \(p\) per direction.

The polygon computes **degrees, not detectors**. For \(q=p+n\beta^\vee\ne p\), the only possible reflection between the lifts is \(r_{\beta,\langle\beta,p\rangle+n}\), in the convention \(r_{\beta,k}(p)=p+(k-\langle\beta,p\rangle)\beta^\vee\). Test its product with the maximal lift of \(p\) for equality with the maximal lift of \(q\), then test upward orientation. This separates an exact neighborhood certificate from a degree rise visible only in the quotient.
