REPORT:

**No counterexample.** Every one of the **5,196,627** ordered four-row motifs has a zero-sum subsequence of length \(2r+1\) at every proposed rank \(r=4(9j+4)\), \(j\ge0\). The binary-tail and doubled-circulant variants also admit target-length zero sums. These constructions are ruled out; the general conjecture is not decided.

**Three-state pilot.** Fix the all-ones singleton bit \(b\). Selecting multiplicities \((a,h,c,d)\) at a site gives a transition \(p\to q\) exactly when
\[
p+b+a-h+c+d\equiv0,\qquad q\equiv c-d\pmod3.
\]
Its degree is \(a+h+c+d\), and its coefficient is the product of the four binomial multiplicities. If \(P_b\) is the four-row transition product, the indexed target count for bit \(b\) is \([z^{8t+1-b}]\operatorname{tr}(P_b^t)\).

For **5,170,680** motifs, a closed bit-1 period of degree 8 can be repeated \(t\) times. Another **25,940** have bit-0 closed periods of degrees 8 and 9 at the same boundary state: use degree 9 once and degree 8 thereafter. The remaining **7** motifs give three representatives up to cyclic row rotation. Their exact bit-0 counts are:

| Four rows, in order | One period, degree 9, boundary \(0\to0\) | Three periods, degree 24, boundary \(0\to0\) | Rank-16 \(N_{33}\), singleton excluded |
|---|---:|---:|---:|
| `0002 0220 0202 2022` | 86 | 46,807,626 | 101,939,082,296 |
| `0020 2022 0020 2022` | 70 | 40,230,855 | 96,199,102,224 |
| `0220 0220 0220 0220` | 86 | 46,890,670 | 100,508,550,400 |

All three have **zero** rank-16 count with the singleton included. That vanishing is not an obstruction: without it, concatenate one degree-9 walk with \((t-1)/3\) degree-24 walks. They use exactly \(t\) periods and select \(8t+1\) terms.

**Squarefree binary tails.** For all \(\binom84=70\) choices of four distinct tails in \(\{0,1\}^3\) following a leading 1, the 27-state transfer matrix found, **for each singleton bit** \(b\), a seven-site closed walk of degree \(15-b\) and a nine-site closed walk of degree 18 at the same boundary state. Concatenation covers every \(r=7+9j\). At rank 7 the exact total \(N_{15}\) ranged from **23,800 to 44,585**.

**Doubled circulant bases.** Explicit multiplicity witnesses passed for all **18** invertible stencils at rank 3, all **13,122** at rank 9, and **26,235** structured fold/moment tests at rank 27. The witness construction also explains why this family fails at every \(r=3^a\), \(a\ge1\). Here the target is \(2r+3\). Write \(C\) for cyclic convolution by the stencil \(c\), and \(x,y\in\{0,1,2\}^r\) for the selections from the two doubled bases.

- If \(\sum c_i=2\bmod3\), use all three appended terms, of total sum \(H\). Solve \((C-I)y=-H-2\mathbf1\) and take \(x=2\mathbf1-y\). The inverse exists because \(X^r-1=(X-1)^r\) over \(\mathbb F_3\). The local length is exactly \(2r\), for **any** \(H\).
- If \(\sum c_i=1\bmod3\), use no appended terms. Put \(s=r/3\), fold \(A_i=\sum_{j=0}^2c_{i+js}\bmod3\), and set \(y_{i+js}=u_i+jv_i\bmod3\), \(x=-Cy\bmod3\), using digits \(0,1,2\). The corresponding \(x\)-triple has slope \(-(A*v)_i\); every nonconstant triple has digit sum 3. If \(A\) has at least two nonzero entries, choose all \(v_i\ne0\) with \((A*v)_0=0\), possible by choosing signs modulo 3. Since \(A\) is invertible, varying \(u\) prescribes the \(x\)-intercepts: set them all to 1 except for 2 at site 0. This gives exactly \(2r+3\).
- For a monomial fold, shift columns so \(A=\delta_0\). Set \(B_0=0\) and \(B_i=c_{i+s}+2c_{i+2s}\bmod3\) otherwise. Wherever \(v_i=0\), both triples are constant and their digits satisfy \(x_i+y_i\equiv(B*v)_i\). Choose \(v_0=0\) and all other slopes nonzero with \((B*v)_0=0\), unless \(B\) has singleton support \(\{l\}\). In that case also set \(v_{-l}=0\) and \(v_{-2l}=2/B_l\), with indices modulo \(s\). Choose \((x_0,y_0)=(2,1)\) and, at the optional second zero slope, \((x_{-l},y_{-l})=(2,0)\). Site 0 then contributes 9 terms across its two triples and every other site contributes 6, giving \(6s+3=2r+3\).
