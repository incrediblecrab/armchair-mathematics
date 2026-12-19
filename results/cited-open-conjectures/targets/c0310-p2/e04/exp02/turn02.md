REPORT:

**No counterexample.** The quadratic coefficient \(c_2=[a^2b^{D-2}]\det[P_{i+j+1,1}(a,b)]\) was strictly positive in all nine multiscale-gap minors and all six close-gap controls. By symmetry, \(c_{D-2}=c_2\). The evidence favors the conjecture; it does not prove it.

For rows \(i=0,\ldots,r-1\), the table gives the exact integer \(\lfloor c_2/c_0\rfloor\), where \(c_0=(\prod_v j_v!)\prod_{u<v}(j_v-j_u)>0\). The gap columns use \(j_v=v+N\mathbf1_{v\ge r/3}+N^2\mathbf1_{v\ge2r/3}\); the controls use \(j_v=s+v+\lfloor v/3\rfloor\).

| \(r\) | Gap \(N=8\) | Gap \(N=16\) | Gap \(N=32\) | Control \(s=0\) | Control \(s=r^2\) |
|---:|---:|---:|---:|---:|---:|
| 9 | 707182 | 11045381 | 227960437 | 21436 | 5679653 |
| 15 | 2877136 | 34720083 | 656034013 | 264229 | 170439405 |
| 21 | 7840680 | 76402441 | 1328394650 | 1302624 | 1568072259 |

I obtained \(A_q\) by multiplying the factors of \(f_n(t)=\prod_{h=1}^n(n+1-h+ht)\) modulo \(t^3\), then used the rational trace formula for \(c_2/c_0\). For example, at \(r=9\), \(J=(0,1,2,4,5,6,8,9,10)\), the exact ratios are
\[
c_1/c_0=814837/3840,\qquad c_2/c_0=51860104771/2419200.
\]

**The linear exclusion is general.** After extracting \(j!\) from column \(j\), put \(R_i(j)=(j+1)\cdots(j+i)\). The linear entry is \((j+1)(H_{j+1}-1)R_i(j+1)\) plus \(R_{i+1}(j)\sum_{s=2}^{i+1}(j+s)^{-1}\). The latter is a polynomial of degree at most \(i\) with coefficient \(i\) at degree \(i\), so its contribution to \(c_1/c_0\) sums to \(\binom r2\). The shifted-column contribution has Vandermonde ratio \(p_v(1)\ge0\): the shift can cause a collision but cannot cross the next integer column. Thus \(c_1\ge0\) for consecutive rows, and the degree-preserving Littlewood–Richardson reduction extends this to all shapes. Symmetry excludes \(c_{D-1}<0\) as well.

Increasing the gaps did not make the quadratic test look promising. Relative to the diagonal-product normalization in the log, \(R_2/R_0\) **exceeded one in every case**. At each tested order it decreased as \(N\) grew; the closest case was \(r=9,N=32\), with the exact bound \(1.000952\le R_2/R_0<1.000953\). The quadratic coefficient approached the edge on this scale, not zero.
