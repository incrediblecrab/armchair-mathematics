**None of the three proposed families gives a counterexample.** Classical subgroup and conjugacy methods give lower bounds above \(89/325\) in all three cases. This is evidence for Question 2.24, not a proof of it in general. The sources of the methods are Carter’s treatment of root subsystems and rational tori, Steinberg’s connected-centralizer theorem, Jordan’s prime-cycle theorem, and rational canonical form. The numerical bounds below are deductions, not claims that those sources considered this question.

### 1. \(F_4(2)\): the missing mass comes from elements with a specified \(7\)-part

There are **two nonconjugate kinds of cyclic subgroups of order \(7\)** that matter here. Take a Singer element \(s\) in the split long-root \(A_2(2)=\mathrm{SL}_3(2)\), and take its image under the exceptional graph automorphism interchanging long and short roots. Both have finite centralizer
\[
C_G(s)\cong C_7\times\mathrm{SL}_3(2),
\]
but their cyclic subgroups are not \(G\)-conjugate.

Here is a root-system check of the distinction and the centralizer. In the usual \(F_4\) coordinates, take the long \(A_2\) with simple roots \(e_1-e_2,e_2-e_3\). Diagonalizing its Singer element gives exponents \((1,2,4,0)\) modulo \(7\). No long root evaluates trivially. The short roots evaluating trivially are \(\pm e_4\) and the four half-roots whose first three signs agree. They form the commuting short \(A_2\). The algebraic centralizer is connected, so it is the product, up to central isogeny, of this split \(A_2\) and the Singer torus of the long \(A_2\). Their rational points give the stated centralizer: the factors have orders \(168\) and \(7\), with trivial intersection. For the graph image the centralizer roots are **long** instead. Inner conjugacy preserves root lengths, and taking a nonidentity power does not change either centralizer.

Now \(7\) divides \(|H|\) only to the first power, so all subgroups of order \(7\) in \(H=\Omega_8^+(2):S_3\) are conjugate in \(H\). Thus at least one of the two kinds is missed by every conjugate of \(H\). Choose \(s\) of that kind. **Every element whose \(7\)-part is conjugate to \(s\) is a derangement**, since a point stabilizer containing an element contains its \(7\)-part.

Exactly \(168-48=120\) elements of \(\mathrm{SL}_3(2)\) have order prime to \(7\): its eight Sylow \(7\)-subgroups account for the other \(48\). Hence exactly \(120\) elements have \(7\)-part equal to the specified \(s\), obtained by multiplying \(s\) by a \(7'\)-element of its centralizer. Summing over \(s^G\) gives mass \(120/(7\cdot168)=5/49\). This is disjoint from the supplied order-\(13\) and order-\(17\) losses, so
\[
\delta(G/H)\ \ge\ \frac{43}{221}+\frac5{49}
=\frac{3212}{10829}>\frac{89}{325}.
\]
This argument applies to the **full triality normalizer**; no choice of class fusion is needed.

### 2. \(A_n\): Jordan’s theorem rules out the whole primitive-stabilizer search

Let \(H<A_n\) be primitive on the original \(n\) letters. By Jordan’s theorem, \(H\) cannot contain a \(p\)-cycle for any prime \(p\le n-3\). Consequently it misses an entire cycle type whenever **the only cycle of length divisible by \(p\) is a single \(p\)-cycle**: raising the permutation to the least common multiple of the other cycle lengths produces a \(p\)-cycle.

The minimum mass certified by this sieve for \(8\le n\le24\) is
\[
\frac{12029}{42525}>\frac{89}{325},
\]
at \(n=12\). Here is reproducible SageMath code for the exact finite sum. Split classes need no special handling because the power test excludes both halves.
```python
from collections import Counter

def jordan_mass(n):
    mass = QQ(0)
    for t in Partitions(n):
        if (n - len(t)) % 2:
            continue
        if any(p in t and sum(k % p == 0 for k in t) == 1
               for p in prime_range(3, n - 2)):
            z = prod(k**a * factorial(a) for k, a in Counter(t).items())
            mass += QQ(2) / z
    return mass

assert min((jordan_mass(n), n) for n in range(8, 25)) == (QQ(12029)/42525, 12)
```
For a hand check at \(n=12\), the individual masses for \(p=3,5,7\) are \(26/243,4/25,1/7\); their pairwise overlaps are \(1/45,1/21,2/35\), with no triple overlap. For the \(A_8/\mathrm{AGL}_3(2)\) calibration, the \(\mathrm{GL}_4(2)\) types without eigenvalue \(1\) have mass \(3/15+1/12+1/180=13/45\), giving exactly **5,824** derangements.

### 3. \(\mathrm{PSL}_{2m}(3)\): an unpaired odd-degree factor excludes both cosets

A single multiplicity-one irreducible factor \(f\) of odd degree \(d\) obstructs \(\mathbb F_9\)-linearity: its primary space has odd \(\mathbb F_3\)-dimension. It also obstructs the **semilinear coset** if the factor with negated roots is absent. Indeed, conjugation by multiplication by a scalar \(u\in\mathbb F_9^\times\) with \(u^3=-u\) takes a Frobenius-semilinear map \(g\) to \(-g\). Its factors must therefore occur with their negated partners. An odd-degree irreducible with nonzero constant term is distinct from its partner.

Write \(a_d\) for the number of degree-\(d\) monic irreducibles over \(\mathbb F_3\) divided by \(3^d-1\). The needed values are \(a_3=4/13,\ a_5=24/121,\ a_7=156/1093\). For \(m<d<2m\), the mass in \(\mathrm{SL}_{2m}(3)\) having such a factor is exactly \(a_d\): its centralizer factor is \(3^d-1\), and half the complementary matrices have the required determinant. There is no room for the negated partner. For odd \(d=m\), requiring the complementary \(m\)-dimensional characteristic polynomial to be reducible gives mass \(a_m(1-a_m)\); negation pairs the two determinant signs on the reducible complements.

| \(m\) | Disjoint certified derangement masses |
|---:|---:|
| 2 | \(4/13\) |
| 3 | \(24/121+(4/13)(9/13)\) |
| 4 | \(24/121+156/1093\) |
| 5 | \(156/1093+(24/121)(97/121)\) |

Each row exceeds \(89/325\). These are lower bounds, not full derangement proportions: they count only types that **neither** mask can hit. Passing to the projective quotient preserves the proportions since the scalars belong to the stabilizer.
