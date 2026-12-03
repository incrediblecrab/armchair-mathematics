REPORT:

**No counterexample occurs in either family.** Every faithful transitive action of \(\mathrm{PSL}_3(q)\) or simple \(\mathrm{PSU}_3(q)\) has \(\delta\ge 2/7\). This is sharp: \(\mathrm{PSL}_3(2)\) on the seven nonzero vectors has exactly \(48\) derangements out of \(168\). The minimum across the two families therefore exceeds \(89/325\) by exactly \(27/2275\). This rules out the proposed counterexample search, not a counterexample in another family.

**Maximal-subgroup screen.** Write \(d=\gcd(3,q-\varepsilon)\) and \(T=(q^2+\varepsilon q+1)/d\), with \(\varepsilon=1\) for linear groups and \(-1\) for unitary groups. Applying \(T\mid |H|\) to the dimension-three maximal-subgroup lists gives exactly these surviving maximal rows:

| \(G\) | Maximal stabilizer \(H\) | Parameters |
|---|---|---|
| \(\mathrm{PSL}_3(q)\) | Singer normalizer \(C_T:C_3\) | All prime powers \(q\ge2\) except \(4\) |
| \(\mathrm{PSL}_3(q)\) | Subfield \(\mathrm{PSL}_3(2)\) | \(q=4\) |
| \(\mathrm{PSU}_3(q)\) | Singer normalizer \(C_T:C_3\) | All prime powers \(q\ge3\) except \(3,5\) |
| \(\mathrm{PSU}_3(q)\) | \(\mathrm{PSL}_2(7)\) | \(q=3\) |
| \(\mathrm{PSU}_3(q)\) | \(A_7\) | \(q=5\) |

The screen has no field-size cutoff. Every prime \(r\mid T\) gives \(\varepsilon q\) order three modulo \(r\), so \(r\ge7\) and \(\gcd(T,6q(q^2-1))=1\). This eliminates the reducible, triangle and conic rows. For a subfield or unitary-form row with \(q=s^k\), the subgroup order divides \(s^3(s^2-1)(s^3\pm1)\), so survival requires \(T\le s^3+1\). The bound \(T\ge(q^2-q+1)/3\) excludes \(k\ge3\), and also \(k=2,\ s\ge4\). Checking \(s=2,3\) leaves only \(\mathrm{PSL}_3(2)<\mathrm{PSL}_3(4)\). Among the exceptional rows only orders \(168\) and \(2520\) can survive, both requiring \(T=7\).

When \(T\nmid |H|\), at most \(\gcd(T,|H|)\le T/7\) elements of each Singer torus can be conjugate into \(H\). The remaining elements belong to unique Singer tori. Counting the \(|G|/(3T)\) tori gives \(\delta\ge2/7\).

**Singer normalizers.** In the cyclic mixed \(2+1\) torus of order \(M=(q^2-1)/d\), the repeated-eigenvalue subgroup has order \(A=(q-\varepsilon)/d\). The subgroup of elements whose orders divide \(3T\) has order \(B=\gcd(M,3T)\). Thus exactly
\[
R=M-A-B+\gcd(A,B)
\]
elements per torus are regular and have orders absent from the stabilizer. Their mixed torus is unique and has normalizer order \(2M\), so they contribute \(R/(2M)\) to \(\delta\). Since \(B\le3\), for \(q\ge7\) this gives
\[
\delta\ge \frac12\left(1-\frac1{q-1}-\frac6{q^2-1}\right)\ge\frac{17}{48}>\frac27.
\]
For the remaining maximal linear normalizers at \(q=3,5\), the mixed contribution is \(3/8\) in both cases. Where the mixed count alone is insufficient, the **full** maximal-normalizer counts are \(63/168=3/8\) for \(\mathrm{PSL}_3(2)\) and \(39039/62400=1001/1600\) for \(\mathrm{PSU}_3(4)\). In the latter, the nonderangements are the identity, \(1600\cdot12\) nonidentity Singer elements, and one order-three class of size \(4160\).

**Small embeddings.** I enumerated the determinant-one matrices modulo central scalars, partitioned them into ambient conjugacy classes, and summed the classes missing each stabilizer. For a fixed order-seven subgroup, the computation found three subfield embeddings in \(\mathrm{PSL}_3(4)\), one \(\mathrm{PSL}_2(7)\) in \(\mathrm{PSU}_3(3)\), and three \(A_7\)'s in \(\mathrm{PSU}_3(5)\). All embeddings in each row gave the same sum.

| \(G/H\) | Missing ambient class sizes summed to \(D\) | \(D/|G|\) | \(325D-89|G|\) |
|---|---:|---:|---:|
| \(\mathrm{PSL}_3(4)/\mathrm{PSL}_3(2)\) | \(2(1260)+2(4032)=10584\) | \(21/40\) | \(1\,645\,560\) |
| \(\mathrm{PSU}_3(3)/\mathrm{PSL}_2(7)\) | \(56+2(63)+504+2(756)+2(504)=3206\) | \(229/432\) | \(503\,678\) |
| \(\mathrm{PSU}_3(5)/A_7\) | \(504+2(5040)+2(15750)+12600=54684\) | \(217/500\) | \(6\,558\,300\) |

The order-\(168\) subgroups in \(\mathrm{PSU}_3(5)\) also pass divisibility, but each lies in two of the computed \(A_7\)'s and is not maximal. Their independent count was \(D=70224\), \(\delta=209/375\), with margin \(11\,608\,800\). No nonmaximal stabilizer can lower the minimum: a fixed coset for a subgroup projects to a fixed coset for every overgroup.
