I don’t know of a pre-paper construction with a certified gap smaller than every same-order comet gap. The strongest lead I can give from older literature is for **hypothesis 2**: the \(\sqrt7\) seed belongs to a much larger family whose Perron roots can be matched exactly, without factoring characteristic polynomials.

1. **Equal-radius branches: equitable partitions and rooted coalescence.** Take a root with \(c_j\) children that each bear \(j\) leaves, allowing \(j=0\). The classical equitable-partition equations give this tree Perron root \(\sqrt m\) whenever \(j<m\) for every occupied class and
   \[
   \sum_j\frac{c_j}{m-j}=1.
   \]
   Indeed, with root coordinate \(1\), assign each such child \(\sqrt m/(m-j)\) and each of its leaves \(1/(m-j)\). This is a positive eigenvector, and the displayed identity is exactly the equation at the root. For a concrete **order-23 test**, take \(m=6\): one branch has \((c_0,c_3)=(4,1)\), the other \((0,3)\). Their orders are \(9\) and \(13\), and both radii are exactly \(\sqrt6\). Joining them through a new vertex therefore pins \(\lambda_2=\sqrt6\) for *every* attachment choice, by interlacing. Schwenk’s *Almost all trees are cospectral* (1973) is relevant prior art for rooted characteristic-polynomial identities: use \((\chi_A,\chi_{A-a})\) to evaluate each attachment, but don’t require the branches to be cospectral. This pair is a test object, not a gap certificate.

2. **Order 21: enumerate free trees and count eigenvalues by congruence.** Wright, Richmond, Odlyzko and McKay’s *Constant time generation of free trees* (1986) is the enumeration reference; Jacobs and Trevisan’s *Locating the eigenvalues of trees* (2011) gives the leaf-to-root diagonalization technique. With rational shifts and its zero-pivot rule, the latter gives exact inertia without isolating every root. The proposed rejection criterion is sound: if exactly one eigenvalue is strictly above \(x\) and exactly one is strictly above \(x+1/512\), then \(\lambda_2\le x\) and \(\lambda_1>x+1/512\). One small saving: the ten legal comet parameters at order 21 give only nine distinct trees, since \(C(1,19)=C(0,21)=P_{21}\) up to isomorphism.

3. **Unequal Y-arms: use the pendant-path continued fraction.** The classical pendant-vertex recurrence, as in Cvetković, Doob and Sachs’s *Spectra of Graphs* (1980), gives the detached arm’s attachment resolvent directly:
   \[
   R_{1,k}(z)=\frac{z}{z^2-k},\qquad R_{t+1,k}(z)=\frac1{z-R_{t,k}(z)}.
   \]
   Deleting the hub leaves only a path and isolated vertices, so interlacing allows at most one arm eigenvalue above \(2\). Thus, for \(r_1>r_2>r_3>2\), the two desired zeros of \(z-\sum_iR_{t_i,k_i}(z)\) can be isolated on \((r_1,\infty)\) and \((r_2,r_1)\) using rational signs. **Filter by exact radii, not arm labels:** \((2,k)\) and \((1,k+1)\) detach to the same unrooted star, but attach at a leaf and at the hub respectively. They have the same pole and different resolvents.

None of these results settles the comparison with the comets. In particular, pinning \(\lambda_2\) exactly in the order-23 example leaves one decisive check: an attachment with \(F(\sqrt6+u)>0\) for a rational \(u\) certified below every order-23 comet gap.
