REPORT:

**The proposed obstruction is false: \(D(42,4)\) has girth exactly 46.** A weighted 23-cycle has the required Jordan chain, and its move word gives a 46-cycle when replayed directly under equation (1). Thus \((42,4)\) is not a counterexample to Conjecture 1.

**Explicit certificate.** Write \(2=\omega\), \(3=\omega+1\) in \(\mathbb F_4\), where \(\omega^2=\omega+1\). Take \(v\) to be one `1`, then seven `2`s, then fifteen `3`s, in cyclic order. For this \(v\), the preimage recurrence with \(w_0=0\) completed all 22 steps: \(u_1=v\ne0\), \(Mu_1=0\), and \(Mu_{j+1}=u_j\) for \(1\le j<23\). Independently, the path continuant with seam weight \(e_{23}\) gave \(P_e(x)=x^{23}\), using \(e_i=v_i v_{i+1}\) cyclically.

To rebuild the graph cycle, start at the all-zero edge and use the following **coordinate-0 increments**, alternating left then right continuously:
\[
(h,h),\qquad h=(1,\underbrace{3,\ldots,3}_{7},\underbrace{2,\ldots,2}_{15}).
\]
Hold the opposite endpoint fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\). After 46 moves **both endpoints returned to zero**. The cyclic vertex list had **46 distinct side-labeled vertices**, and all \(46\cdot41=1{,}886\) incidence residuals were zero, including on the closing edge. This gives the upper bound 46 directly from the definition; the paper’s lower bound \(42+4\) gives equality.

**Census.** Of 273,748,356 normalized fillings passing the multiplicity parity condition, **590** reached chain length 23, corresponding to **47,610 labeled tuples** before rotation and multiplicity normalization. These are tuple counts, not graph-cycle counts. The table fixes labels in sorted multiplicity order and takes the rarest label’s position set up to rotation; it does not prune reflections. Entries count fillings reaching *at least* the indicated length. Lengths 1 and 2 had the same counts as 3, and each other even length had the same count as the following odd length.

```text
multiplicities     3          5        7        9       11      13     15    17   19   21  23
(1,1,21)          22         10        4        4        2       2      2     2    0    0   0
(1,3,19)        1540        780      272       74       40      20      6     6    6    0   0
(1,5,17)       26334      13122     3524      772      190      44     10    10    0    0   0
(1,7,15)      170544      85392    21152     5576     1488     396     92    20    6    2   2
(1,9,13)      497420     248500    61496    15672     3956     988    262    48    6    2   0
(1,11,11)     705432     352968    89248    22556     5960    1524    438   150   54   18   4
(3,3,17)       87780      43820    11884     2754      828     232     56    28    0    0   0
(3,5,15)     1193808     597104   149044    37400     9548    2280    540   158   50   14   6
(3,7,13)     5969040    2984240   739708   185128    46548   11876   2838   674  164   50   6
(3,9,11)    12932920    6466600  1621972   404468   100872   25066   6244  1502  382  120  28
(5,5,13)    12534984    6266424  1561480   393072   100636   25752   6398  1766  476  132  34
(5,7,11)    46558512   23282448  5827596  1453464   366484   92180  23000  5784 1376  324  58
(5,9,9)     71131060   35560972  8905192  2231544   559524  140776  35634  9294 2494  610 158
(7,7,9)    121938960   60966448 15218328  3800712   957356  242108  61054 15488 4272 1138 294
```
