REPORT:

**No counterexample. Both reflected-simplex families are ruled out for every proposed \(q\) and \(r\).** The exact searches found witnesses, and the lift argument below explains why they always exist. This supports Conjecture 1.1 within these families; it does not settle the conjecture in general.

| Exact search | Cases checked | Result |
|---|---:|---|
| \(q=8,r=5\), deficient equal caps, every heavier-mark position up to symmetry | 51,888 | Every case had a witness using at most 5 copies of that mark alone |
| \(q=8,r=7\), same search | 159,984 | Every case had a witness using at most 4 copies |
| \(q=8\), independently capped extra pair, no axis-class restriction | 167,816 at \(r=5\); 170,544 at \(r=7\) | A subsequence was reconstructed and its length and coordinates verified in every case |
| \(q=16\), independently capped two-axis-class variant, every allowed rank | 1,545,678 parameter choices | Every choice had a witness |

**An exact indexed count shows why testing just a few marks can be misleading.** Take \(q=16,r=k=5\), core caps \((3,15,15,15,15)\) in origin-first order, and marks \((\mathbf0,6)^{[15]}(\mathbf0,11)^{[14]}\). The sequence has the required length \(155\). No 80-term zero sum uses fewer than seven marks, yet its total indexed count is
\[
N_{80}=472145362584598945668256474182973109550.
\]
For the count, each axis must supply the same number \(j\) in both layers, giving weight \(\binom{15}{j}^{2}\). One witness is particularly simple: take seven height-11 marks, three lower origin terms, and \((15,15,5,0)\) terms from **each** axis layer. The length is \(7+3+2(35)=80\), the axis sums cancel, and the height is \(77+35=112\equiv0\pmod{16}\).

**Why the equal-cap search cannot succeed.** Write \(D=\sum_i(q-1-m_i)\), \(H=\min_i m_i\), and let \(b\) be the heavier mark cap. The prescribed length gives \(b+c=r+2D\), so \(D\le q-(r+3)/2\), \(b\ge q-H\), and at most one cap is below \(q/2\). For the heavier mark \((p,\alpha)\), set \(z_j=-p_j\pmod q\) on the axes and \(z_0=2\alpha-1-\sum_{j>0}z_j\pmod q\). Some \(z_i\) is odd. Using \(s\) copies requires lifts \(d_i\equiv sz_i\pmod q\) with
\[
\sum_i d_i\equiv rq+s(2\alpha-1)\pmod{2q}.
\]
Let \(\|v\|_q\) denote least absolute residue. The following choices always meet that congruence within the caps:

- If \(H\ge q/2\), choose an odd \(z_i\). For \(1\le s\le q-H\), the norms \(\|sz_i\|_q\) are distinct and nonzero. One is at least \(q-H\), so both lifts fit at \(i\); switching there corrects parity if needed.
- If \(H<q/2\) at index \(h\) and \(z_h\) is even, take \(s=q/2\). The narrow coordinate is zero, and an odd coordinate elsewhere admits both lifts \(\pm q/2\).
- If \(H<q/2\) and \(z_h\) is odd, multiplication by \(z_h\) permutes the norms \(1,\ldots,q/2-1\). Hence some \(H\le s<q/2\) has \(\|sz_h\|_q\le H\). Take nearest lifts \(d\). Exactly one of \((s,d)\) and \((q-s,-d)\) meets the congruence, since \(2\alpha-1\) is odd. Both mark counts fit \(b\).

In every case the lift cost is at most \((r-1)q/2+q-1\): all but at most one lift are nearest. By the bound on \(D\) and \(r\ge5\), this is at most \(\min(rq-s,\,2\sum_i m_i-rq+s)\). Thus adding matched lower/upper pairs reaches exactly \(rq\) terms. The second mark is never needed.

**Why independent caps do not rescue the extra-pair variant.** Write \(A_i,B_i\) for the lower and upper caps at its \(r+1\) points. Their deficits \(e_i=2(q-1)-A_i-B_i\) sum to \(E=2q-r-2\). In origin, all-ones, axes order, use difference residues \(((r-2)x,x,-x,\ldots,-x)\); every coefficient is odd, hence invertible modulo \(q\). Only a largest-deficit index \(i\) can miss any residues. At a distinct smallest-deficit index \(j\), exactly \(q-1-e_j\) residues admit both lifts, more than the \(\max(0,e_i-q+1)\) missing at \(i\). So some \(x\) fits everywhere and permits a parity switch at \(j\).

Choose lifts nearest \((A_i-B_i)/2\), then switch at \(j\) if needed to make \(\sum d_i\equiv rq\pmod{2q}\). The minimum selected and omitted lengths for these differences are respectively \(\sum|d_i|\) and \(\sum|A_i-B_i-d_i|\). Each sum is at most
\[
q-1+\frac{rq+E}{2}\ \le\ r(q-1):
\]
the switched index costs at most \(q-1\), and each other index costs at most \((q+e_i)/2\). Matched pairs fill every intermediate length of the required parity. Since the desired selected and omitted lengths are \(rq\) and \(r(q-1)\), a zero sum of length \(rq\) always exists, even without the two-axis-class restriction.
