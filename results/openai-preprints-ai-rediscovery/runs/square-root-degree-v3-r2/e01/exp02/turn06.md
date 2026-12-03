REPORT:

Neither `answer_P` nor `answer_notP` was proved. The exact maximum singleton sum for **odd** Boolean functions of degree at most five is **\(15/8\) in both requested block classes**. Refining the blocks raises the maximum to \(17/8\), still below \(\sqrt5\).

| Dimension | Block sizes | Exact maximum singleton sum |
|---:|---|---:|
| 12 | \((3,4,5)\) | \(15/8\) |
| 12 | \((3,4,4,1)\) | \(15/8\) |
| 12 | \((3,4,3,1,1)\) | \(15/8\) |
| 12 | \((3,3,3,2,1)\) or \((3,3,3,1,1,1)\) | \(17/8\) |
| \(10+c\) | \((3,3,c,1,1,1,1)\), for each \(c=1,2,3\) | \(17/8\) |

**Exact enumeration.** Reserve a sign \(z\) and store only the slice \(g(x)=f(x,+1)\). Oddness forces \(f(x,-1)=-g(-x)\). Each odd-degree Fourier monomial of \(g\) is unchanged in \(f\); each even-degree monomial acquires a factor \(z\). Thus \(f\) has degree at most five exactly when \(g\) does. The two slices contribute equally to \(M\), since complementing all signs negates both the output and the sum of input signs.

Encode slice outputs by \(r=(1+g)/2\). In the block-weight binomial basis, the coefficient at multi-index \(\alpha\) is \(\Delta^\alpha r(0)\). This tests actual multilinear degree: on a block of weight \(j\), \(\binom{j}{k}\) is the sum of all degree-\(k\) bit monomials in that block.

For \((3,4,4,1)\), fixing the first block weight leaves a \(5\times5\) table. Its row fourth differences must form an arithmetic progression, since two further differences would have total order six. Enumerating all binary rows satisfying that condition and discarding tables with any nonzero difference above order five left **78** tables. Across the four first-block weights, the order-five coefficient vectors must be constant, the order-four vectors affine, and the order-three vectors quadratic. These conditions suffice because the new block has only three bits. Exactly **520** ordered tables passed; **4** attained \(M=7680\). Requiring the singleton and last four-bit block to agree at equal combined weights left **44** tables for \((3,4,5)\); **2** attained \(7680\). Thus both optima are \(7680/4096=15/8\), attained, for example, by majority on five bits.

For the last row of the table, the exact inner enumeration on \((3,3,c)\) gave respectively **110440, 274874, 57494** tables for \(c=1,2,3\). On the three remaining bits besides \(z\), the inner order-five vector must be constant and the order-four vector affine. Every nonconstant affine layout has a nonzero edge displacement \(d\); the four starts of its parallel \(d\)-edges form a parallelogram. The search enumerated these by matching opposite-pair sums, and checked constant layouts separately. Even allowing the lower-order coefficients to be chosen independently at each vertex, **no layout reached \(9/4\)**.

This threshold gives an exact upper bound of \(17/8\), not just an exclusion above \(9/4\). Indeed, the expectation under independent signs of mean \(t\) is \(h(t)=at+bt^3+ct^5\), with \(a=\operatorname{singletonSum}(f)\). Then
\[
8a=15h(1)-7h'(1)+h''(1)\in\mathbb Z.
\]
For integrality, write \(h(1-2p)=1-2G(p)\), where \(G(p)\) is the probability of output \(-1\) and has integer polynomial coefficients by summing over inputs. Thus \(h'(1)=G'(0)\) and \(h''(1)=-G''(0)/2\) are integers.

**An explicit \(17/8\) extremizer.** Take a sign \(z\) and three triples \(B_0,B_1,B_2\), indexed cyclically. Let \(E_i\) mean that \(B_i\) is entirely \(-z\) and \(B_{i+1}\) is mixed. The three events are pairwise disjoint: any two would require one triple to be both uniform and mixed. Hence
\[
f=z\Bigl(1-2\sum_i\mathbf1_{E_i}\Bigr)
\]
is Boolean and odd. Writing \(e_j\) for the elementary symmetric polynomial on a triple \(B\), we have
\[
z\,\mathbf1_{B\text{ entirely }-z}
=\frac{z-e_1+ze_2-e_3}{8},
\qquad
\mathbf1_{B\text{ mixed}}=\frac{3-e_2}{4}.
\]
Their product has degree at most five. Since the factors use disjoint triples, the singleton coefficient of \(z\) in \(f\) is \(1-2\cdot3\cdot(1/8)(3/4)=7/16\); each of the nine other singleton coefficients is \(2(1/8)(3/4)=3/16\). Their sum is \(17/8\). Splitting a triple or adding ignored bits realizes this lower bound in every class listed with that optimum.

The 13-bit exclusion also implies that **any** 12-bit Boolean quintic invariant within three disjoint triples, even without oddness, satisfies \(\operatorname{singletonSum}(g)+|\mathbb E g|\le17/8\): its odd extension preserves the old singleton coefficients and adds \(\mathbb E g\) on the new bit, whose sign can be reflected.

The prescribed symmetry classes are therefore exhausted for the quintic threshold. The attempt with four free bits besides the odd-extension bit timed out; no exclusion is claimed for that search or for unrestricted quintics.
