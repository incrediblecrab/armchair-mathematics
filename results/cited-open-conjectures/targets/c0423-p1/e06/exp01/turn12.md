REPORT:

**No counterexample for \(n>1\).** The plane hypothesis gives new, unbounded families of represented integers. It also has a provable limitation: in each surviving branch there are prime progressions on which **none** of the planes with squared normal length at most \(500\) can represent \(20n+2\). In the finite searches, every target left uncovered by the planes had an independent \(P\)-representation.

### Exact exclusions

Write \(m=10n+1\) and \(h=\gcd(m,21)\). I restricted to squarefree \(m\), \(n\bmod3\in\{1,2\}\), and \(n\bmod7\in\{0,1,2,5\}\), as in the research log. Of the **958** primitive normal orbits of squared length at most \(500\), **423** passed the sign-vector test. Their even-coordinate-sum lattices gave **342** distinct reduced binary forms of **265** discriminants.

The table gives the complete intersection with the surviving branches for the genera fully realized by these planes. Here \(d\) means discriminant \(-d\). The last two columns are exact fractions of the compatible prime residue classes for \(m=hp\), excluding primes dividing the moduli; they are **not** fractions of all squarefree integers.

| \(h\) | \(d\): one class per genus | Additional \(d\): several classes, all realized in the relevant genus | Prime coverage, first list | Prime coverage, both lists |
|---:|---|---|---:|---:|
| 1 | 4, 67, 88, 163, 187 | 1912 | \(59/64\) | \(121/128\) |
| 3 | 3, 51, 123, 132, 228, 267, 408, 708 | 552, 564, 852, 984, 1128, 1572, 1716, 1992 | \(123/128\) | \(507/512\) |
| 7 | 187, 532 | 203, 259, 308, 868, 952, 1288 | \(11/32\) | \(201/256\) |
| 21 | 3, 132, 483, 1092, 1428, 1848 | 203, 308, 552, 852 | \(25/32\) | \(115/128\) |

For example, in the **\(h=1\) prime branch**, the newly excluded candidates are precisely the union of the following tests for these fully realized genera. Write \(\chi_q=(p/q)\). They are \(p\equiv1\bmod4\) (\(d=4\)); \(\chi_{67}=1\); \(p\equiv1,7\bmod8\) and \(\chi_{11}=1\) (\(d=88\)); \(\chi_{163}=1\); \(\chi_{11}=\chi_{17}=1\) (\(d=187\)); or \(p\equiv3,5\bmod8\) and \(\chi_{239}=-1\) (\(d=1912\)). The last test adds \(3/128\) beyond the singleton-genus union.

**Exact squarefree-composite criterion.** For a listed plane form \(Q=[A,B,C]\), set \(d=4AC-B^2\). For positive odd squarefree \(m\), the following tests are necessary and sufficient for representation by its **genus**:

1. \(m\bmod8\) is among the values of \(Q(x,y)\bmod8\), computed with \(0\le x,y<8\).
2. For every prime \(q\mid m\) with \(q\nmid d\), \(\left(\frac{-d}{q}\right)=1\). This test is **factor by factor**; a Jacobi symbol of the product does not suffice.
3. At each odd \(q\mid d\), choose \(e=A\) if \(q\nmid A\), otherwise \(e=C\). If \(q\nmid m\), require \(\left(\frac m q\right)=\left(\frac e q\right)\). If \(q\mid m\), require \(q\parallel d\) and
   \[
   \left(\frac{m/q}{q}\right)=\left(\frac{e(d/q)}q\right).
   \]

The ramified test follows by completing the square, \(4A Q=(2Ax+By)^2+d y^2\), after swapping variables if needed. At 2, odd units in the same class modulo 8 differ by a 2-adic square. These are all the local conditions; local representation gives representation by some class in the genus. For every genus in the table, that class has a good plane identity. I checked the criterion against direct binary-form enumeration in **826,710** odd-squarefree comparisons, including **47,277** with a shared prime \(q\) satisfying \(q^2\mid d\), with **zero disagreements**.

### Plane identities and certificates

Here are the normals needed to rebuild the identities. Multiple normals after a discriminant supply distinct forms in the same genus.

```text
   d : normal(s)                     d : normal(s)
   3 : (1,1,1)                       4 : (0,0,1)
  51 : (1,5,5)                      67 : (3,3,7)
  88 : (2,3,3)                     123 : (1,1,11)
 132 : (1,4,4)                     163 : (1,9,9)
 187 : (3,3,13)                    203 : (1,9,11)
 228 : (2,2,7)                     259 : (3,5,15)
 267 : (7,7,13)                    308 : (2,3,8)
 408 : (2,7,7)                     483 : (1,11,19)
 532 : (4,6,9)                     552 : (1,4,11)
 564 : (4,5,10)                    708 : (2,2,13)
 852 : (1,4,14)                    868 : (3,8,12)
 952 : (6,9,11)                    984 : (5,5,14), (5,10,11)
1092 : (1,4,16)                   1128 : (7,8,13)
1288 : (3,12,13)                  1428 : (2,8,17)
1572 : (1,14,14), (4,11,16)       1716 : (2,5,20)
1848 : (2,13,17)                  1912 : (1,6,21), (6,9,19)
1992 : (11,11,16), (4,11,19)
```

For \(a=(i,j,k)\), choose \(rj+sk=g=\gcd(j,k)\). Start with \(u=(0,k/g,-j/g)\), \(v=(g,-ir,-is)\). If both coordinate sums are odd, replace \(v\) by \(v-u\); then double whichever basis vector still has odd sum, if any. The identity is
\[
2Q(x,y)=\|xu+yv\|^2.
\]
It certifies representation because a bad vector of norm \(20n+2\) must be \(2s\bmod5\), \(s\in\{\pm1\}^3\), whereas \(a\cdot s\ne0\bmod5\) for all eight signs. Thus a represented target has a coordinate divisible by 5, exactly as required by Proposition 7.1.

Two explicit outcomes distinguish the original hypothesis from the extra coverage:

- **The proposed \(d=88\) plane works for composites.** \(10\,000\,631=3041^2+22\cdot185^2=19\cdot31\cdot16979\). The proposed identity gives the vector \((3411,2671,1110)\) of norm \(20\,001\,262\), and **\(1\,000\,063=P(267,452,230)\)**.
- **Two planes can do more than singleton genera.** For \(d=1912\), the reduced forms are \([13,8,38]\) and \([19,8,26]\), up to changing the sign of the middle coefficient, in the relevant genus. Their plane columns \((u,v)\) are respectively \(((3,-4,1),(-6,-6,2))\) and \(((2,5,-3),(-6,4,0))\). The prime \(10\,005\,251=[19,8,26](-407,580)\) gives \((-4294,285,1221)\), hence **\(1\,000\,525=P(122,-401,-458)\)**. None of the singleton genera covers this target.

### What the planes leave open

| Inclusive \(n\) range | Branch tested | Eligible squarefree targets | On a bounded good plane | Off those planes, independently represented |
|---|---|---:|---:|---:|
| \(2\)–\(100\,000\) | both | 29,682 | 29,680 | 2 |
| \(1\,000\,001\)–\(1\,100\,000\) | \(n\equiv1\bmod3\) | 17,805 | 17,781 | 24 |
| \(100\,000\,001\)–\(100\,100\,000\) | \(n\equiv2\bmod3\) | 11,873 | 11,828 | 45 |

The largest least slice among these off-plane targets was \(w=20\):
\[
20(1\,012\,774)+2=(-4479)^2+(-429)^2+25(20)^2,\qquad
1\,012\,774=P(-448,-33,-53).
\]

The limitation is not just numerical. For any fixed normal-length-squared bound \(B\ge7\), take a prime \(p>B\) with \(p\equiv7\bmod8\), \(p\equiv h^{-1}\bmod5\), and \(p\equiv-1\bmod q\) for every other odd prime \(q\le B\), except take \(p\equiv1\bmod7\) when \(h=1\). CRT and Dirichlet give infinitely many such \(p\) in each branch. Put \(m=hp\). For a primitive normal of squared length \(N\le B\) coprime to the exceptional primes, reciprocity gives \((N/p)=1\), so its plane is anisotropic modulo \(p\) since \((-N/p)=-1\). A vector in that plane cannot have norm \(2hp\) of \(p\)-valuation one. If \(5\mid N\), the plane norms modulo 5 are negative squares and cannot equal \(2m\equiv2\); the same argument modulo 7 handles \(7\mid N\) when \(h=1\), since then \(2m\equiv2\bmod7\) is not a negative square.

Thus the hypothesis is **productive for ruling out candidates but cannot settle the conjecture with any fixed plane bound**. The evidence favors Sun’s conjecture; no uncovered target supplied a counterexample certificate.
