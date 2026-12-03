REPORT:

**No counterexample occurs in either family.** Every transitive permutation action of a simple \(\mathrm{PSL}_3(q)\) or \(\mathrm{PSU}_3(q)\) has \(\delta\ge 2/7\). This is sharp: \(\mathrm{PSL}_3(2)\) on the seven nonzero vectors of \(\mathbb F_2^3\) has exactly \(8\cdot6=48\) derangements among 168 elements. The family minimum exceeds \(89/325\) by \(27/2275\); the calculation does not settle Question 2.24 for other families.

**Divisibility test.** Write \(\epsilon=1\) for the linear group and \(-1\) for the unitary group, \(d=\gcd(3,q-\epsilon)\), and \(N=(q^2+\epsilon q+1)/d\). For \(D=\gcd(N,\exp H)\), exactly \(N-D\) elements of each Singer torus have order not dividing \(\exp H\), so cannot fix a coset of \(H\). Distinct Singer tori intersect trivially and their normalizers have order \(3N\). Thus
\[
\delta(G/H)\ge\frac{N-D}{3N}.
\]
Every prime dividing \(N\) is \(1\bmod 3\): the factor \(d\) removes the entire 3-part, and \(\epsilon q\) has order three modulo every remaining prime divisor. Hence \(D<N\) gives \(N/D\ge7\) and \(\delta\ge2/7\).

Applying this to the classified maximal-subgroup lists for \(\mathrm{L}_3(q)\) and \(\mathrm{U}_3(q)\) leaves the following cases. The reducible, imprimitive and conic stabilizers have orders supported on primes dividing \(6q(q^2-1)\), which is coprime to \(N\). For a subfield or unitary-form subgroup over \(s\), with \(q=s^r\), \(r\ge2\), the part of its order shared with \(N\) divides \(s^2+\eta s+1\), where \(\eta\) is the subgroup’s sign: the other order factors divide powers of \(3s(s^2-1)\). For \(s\ge3\),
\[
N\ge (s^4-s^2+1)/3>s^2+s+1.
\]
For \(s=2\), the only survivor is \(\mathrm{PSL}_3(2)<\mathrm{PSL}_3(4)\). Among the exceptional rows, only \(\mathrm{PSL}_2(7)\) and \(A_7\) can supply a prime dividing \(N\), and their 7-part is just 7. Thus they require \(N=7\), occurring only at \((q,\epsilon)=(2,+),(4,+),(3,-),(5,-)\).

**Exact exceptional counts.** I enumerated ambient conjugacy classes in the projective-point or isotropic-point representations. For each subgroup type I enumerated class maps preserving orders and powers, requiring \(|C_H(h)|\mid |C_G(h)|\) and integral fixed-coset counts. Every admissible map gave the same missing-class counts below. The notation \((o,c)\times k\) means \(k\) missing classes of order \(o\) and centralizer order \(c\); their contribution is exactly \(k/c\). The table includes the order-168 case even when maximality is not needed.

| \(G\) | \(H\) | Missing classes \((o,c)\) | Exact \(\delta(G/H)\) |
|---|---|---|---:|
| \(\mathrm{PSL}_3(4)\) | \(\mathrm{PSL}_3(2)\) | \((4,16)\times2,\ (5,5)\times2\) | \(21/40\) |
| \(\mathrm{PSU}_3(3)\) | \(\mathrm{PSL}_2(7)\) | \((3,108),\ (4,96)\times2,\ (6,12),\ (8,8)\times2,\ (12,12)\times2\) | \(229/432\) |
| \(\mathrm{PSU}_3(5)\) | \(\mathrm{PSL}_2(7)\) | \((5,25)\times3,\ (5,250),\ (6,12),\ (8,8)\times2,\ (10,10)\) | \(209/375\) |
| \(\mathrm{PSU}_3(5)\) | \(A_7\) | \((5,25)\times2,\ (5,250),\ (8,8)\times2,\ (10,10)\) | \(217/500\) |

**Singer normalizers.** The cyclic \((2,1)\)-torus has order \(M=(q^2-1)/d\). Outside its subgroup of order \(B=(q-\epsilon)/d\), its elements have distinct eigenvalues and lie in a unique torus of this type. Put \(C=\gcd(M,3N)\le3\). Removing both the order-\(B\) subgroup and the elements of order dividing \(3N\) leaves exactly
\[
R=M-B-C+\gcd(B,C)
\]
witnesses per torus. Its normalizer has order \(2M\), so their derangement proportion is \(R/(2M)\). For \(q\ge6\) this is at least \(\tfrac12(1-\tfrac15-\tfrac6{35})=11/35>2/7\). For smaller simple parameters, the only witness counts below \(2/7\) were \((2,+),(3,-),(4,-)\). Directly marking the classes meeting the Singer normalizer gave exact derangement proportions \(63/168,\ 3647/6048,\ 39039/62400\), respectively. All exceed \(2/7\).

This exhausts the maximal stabilizers. Passing to a smaller stabilizer can only increase the derangement proportion, since a class missing the larger subgroup also misses the smaller one.
