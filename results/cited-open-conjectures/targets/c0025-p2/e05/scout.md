**None of the four named actions is a counterexample.** Classical class-table and maximal-torus counts give lower bounds strictly above \(89/325\) in every case. The closest of these bounds is \(29/105\) for Higman–Sims. This rules out the proposed examples, not a counterexample elsewhere.

**\(G_2(4)\) on \(G_2(4)/J_2\): order 15 already decides it.** The ordinary class tables in the 1985 *ATLAS of Finite Groups* give four \(G_2(4)\)-classes of order 15, each with centralizer 15, but only two \(J_2\)-classes of order 15. Thus at least two ambient classes miss every conjugate of \(J_2\), regardless of the fusion. The omitted order-13 and order-21 classes contribute \(12/78+12/126=68/273\), as proposed. Since a class with centralizer \(c\) has proportion \(1/c\),
\[
\delta\ \ge\ \frac{68}{273}+\frac{2}{15}=\frac{174}{455}>\frac{89}{325}.
\]
I would not name the remaining omitted classes from memory. For the full certificate, the GAP Character Table Library route is to take the complement of the stored fusion image, **not** the complement of the set of element orders:
```gap
g := CharacterTable("G2(4)");;  h := CharacterTable("J2");;
miss := Difference([1..NrConjugacyClasses(g)], GetFusionMap(h,g));;
List(miss, i -> [ClassNames(g)[i], SizesCentralizers(g)[i]]);
Sum(miss, i -> 1/SizesCentralizers(g)[i]);
```

**Unitary decomposition actions: use primes absent even from the exchanging stabilizer.** Wall’s 1963 work on unitary conjugacy classes and Carter’s *Finite Groups of Lie Type* (1985) give the relevant torus method. In each row below, \(p\) does not divide \(\lvert U_m(q)\wr S_2\rvert\). Every element of the indicated torus \(T\leq SU_{2m}(q)\) with order divisible by \(p\) is therefore a derangement. These elements are regular semisimple: the \(p\)-part has an eigenvalue orbit under \(\lambda\mapsto\lambda^{-q}\) of length \(3,3,5,6\), respectively. Each lies in a unique maximal torus, so counting torus conjugates gives the exact contribution shown.

| Group | Torus partition | \(\lvert T\rvert\) | \(p\) | \([N(T):T]\) | Contribution |
|---|---|---:|---:|---:|---:|
| \(SU_4(3)\) | \(3+1\) | 28 | 7 | 3 | \(24/(28\cdot3)=2/7\) |
| \(SU_4(4)\) | \(3+1\) | 65 | 13 | 3 | \(60/(65\cdot3)=4/13\) |
| \(SU_6(2)\) | \(5+1\) | 33 | 11 | 5 | \(30/(33\cdot5)=2/11\) |
| \(SU_6(2)\) | \(6\) | 21 | 7 | 6 | \(18/(21\cdot6)=1/7\) |

The last two contributions are disjoint, giving \(25/77\) for that lower bound. All three bounds exceed \(89/325\), and passing to \(PSU\) preserves the derangement proportion because the central scalars fix every decomposition.

**Higman–Sims: the 22 letters suffice; no hexad tally is needed.** Use the original Higman–Sims graph construction and the *ATLAS* table of \(H=M_{22}\). In \(H\), the order-5 proportion is \(1/5\) (one class, centralizer 5), and the order-7 proportion is \(2/7\) (two classes, centralizer 7). On 22 letters an order-5 element fixes at least two letters and an order-7 element at least one, by reduction modulo the prime. Including the base vertex, their fixed-vertex counts \(j\) are therefore at least 3 and 2. The proposed stabilizer-weighting identity now gives
\[
\delta=\frac1{|H|}\sum_{h\in H}\left(1-\frac1{j(h)}\right)
\ \ge\ \frac15\left(1-\frac13\right)+\frac27\left(1-\frac12\right)
=\frac{29}{105}>\frac{89}{325}.
\]
Every omitted term in this last bound is nonnegative, so no assumption about setwise-fixed hexads enters the exclusion.
