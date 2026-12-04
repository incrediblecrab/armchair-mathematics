REPORT:

**No counterexample.** For the specified \(B\subset\mathbb Z/39\), the exact unrestricted maximum is **\(268{,}435{,}456=2^{28}\)**, of density \(2^{-11}\). Only the 39 families consisting of all supersets of a fixed translate attain it. More generally, the punctured Singer pullback hypothesis is ruled out for **every** order \(q\ge2\) and fiber size \(m\ge1\). This does not settle the conjecture for other \(B\).

**Seed certificate.** Put \(f=x^{11}+x^9+x^6+x^3+1\) over \(\mathbb F_2\), and let column \(i\) be the 11-bit coefficient vector of \(x^i\bmod f\), for \(0\le i<39\). For \(B=\{1,3,9,13,14,16,22,26,27,29,35\}\), binary elimination gave rank 11 on **every** \(B+t\). Thus two distinct vectors in the same row-space coset differ somewhere on every translate: their corresponding sets cannot both contain a common translate. There are \(2^{39-11}\) cosets, and the family of all supersets of \(B\) attains that bound.

The independent hole census found **19,735** nonempty witness masks and **181,613,433** holes witnessing at least two residues. For a fixed residue, the one-residue mask admitting all three lifts weighed **125,160,994**; each mask admitting just one specified lift weighed **127,643,866**. A family containing a one-lift mask is confined to that translate’s star. Without such a mask, the upper bound was **153,939,314** if a one-residue mask occurred, and **56,508,064** by minimum-residue anchor counting otherwise. Both are strictly below \(2^{28}\), certifying uniqueness up to translation.

**Why larger parameters cannot win.** Write \(H=2^{mq^2}\), so a star has size \(2H\). For a fixed witness residue \(r\), let \(I\) count holes witnessing both \(r\) and \(s\), summed over \(s\ne r\) with multiplicity. Two Singer lines meet once, leaving \(q^2-q\) free fibers. For \(2q\) choices of \(s\), the meeting point is one of the two puncture residues, so only one puncture fiber may be nonempty; for the remaining \(q(q-1)\), both may be empty or singleton. Hence
\[
\frac IH=\frac{2q(m+1)+q(q-1)(m+1)^2}{2^{mq}}.
\]
If \(I\le H\), a family without a one-lift mask cannot win. If it has a one-residue mask at \(r\), every hole must witness \(r\): at most \(H\) have that fiber empty, and every remaining hole must have another witness residue, giving at most \(H+I\). Otherwise choose a hole with the minimum number \(k\ge2\) of witness residues. Every family member meets those \(k\) residues in at least one witness and has at least \(k-1\) other witnesses. Summing \(I\) over the anchor residues bounds the family by \(kI/(k-1)\le2H\).

The ratio decreases with \(m\); at \(m=1\) it is \(4q^2/2^q\le1\) for \(q\ge8\). The finite exceptions were checked by the same binary-rank certificate as the seed: **210 pointed instances, 8,292 translate ranks**, all full. The table gives the moduli sufficient to reproduce the checks, with bit \(j\) denoting the coefficient of \(x^j\).

| \((q,m)\) | Pointed instances | Moduli (hex) |
|---|---:|---|
| \((2,1),(2,2)\) | 6 each | `07`; `23`, respectively |
| \((3,1),(3,2)\) | 16 each | `0b`; `87` or `89`, respectively |
| \((4,1)\) | 10 | `13` or `17` |
| \((5,1)\) | 60 | `23` |
| \((6,1)\) | 0 | No cyclic perfect difference set |
| \((7,1)\) | 96 | `95` or `d7` |

To reproduce the finite coverage, enumerate \((q+1)\)-sets containing \(0,1\) with every nonzero ordered difference occurring once. This normalization loses no line, since its ordered pair at difference 1 is unique. Move each possible puncture to zero and form \(B\). For each instance, some listed \(f\) and unit \(u\bmod n\) give columns \(x^{(ui\bmod n)}\bmod f\) of rank \(|B|\) on every \(B+t\).
