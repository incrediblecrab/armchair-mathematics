REPORT:

**None of the three affine stabilizers gives a counterexample.** The smallest derangement proportion occurs at \(n=32\), and even there \(\delta>7/8>89/325\). This also excludes every point stabilizer contained in a conjugate of one of these three subgroups: shrinking the stabilizer can only increase the derangement proportion. The computation does not settle Question 2.24 in general.

For \(H=\operatorname{AGL}(d,p)\cap A_n\), the exact covered mass \(C\) is the proportion of \(A_n\) fixing a coset of \(H\), so \(\delta=1-C\).

| \(n\) | \((d,p)\) | \(\lvert H\rvert\) | \(H\)-classes | Exact covered mass \(C\) | \(\delta\) (approx.) |
|---:|:---:|---:|---:|---:|---:|
| 25 | (2,5) | 6,000 | 22 | \(3418852468899661567261/96945062770818662400000\) | 0.965 |
| 27 | (3,3) | 151,632 | 22 | \(8204444812235638541775521/907405787534862680064000000\) | 0.991 |
| 32 | (5,2) | 319,979,520 | 52 | \(129139816449171792779809036058903/1061011439248764234545233920000000\) | 0.878 |

**Covered cycle types on the vector labels.** Semicolons separate types. All are unsplit except the two explicitly marked at \(n=32\).

```text
25 (12 types):
1^25; 1^5 2^10; 1 2^12; 1 3^8; 1 4^6; 1^5 5^4;
5^5; 1 6^4; 1 2^2 10^2; 5 10^2; 1 12^2; 1 4 20

27 (12 types):
1^27; 1^3 2^12; 1^9 3^6; 1^3 3^8; 3^9; 1^3 4^6;
1^3 2^3 6^3; 3 6^4; 1 2 8^3; 9^3; 3 12^2; 1 13^2

32 (30 types):
1^32; 1^16 2^8; 1^8 2^12; 2^16; 1^8 3^8; 1^2 3^10;
1^8 2^4 4^4; 1^4 2^6 4^4; 2^8 4^4; 1^4 2^2 4^6; 2^4 4^6; 4^8;
1^2 5^6; 1^4 2^2 3^4 6^2; 2^4 6^4; 1^2 3^2 6^4; 2 6^5; 1^4 7^4;
1^2 2 4^3 8^2; 8^4; 2 10^3; 1^2 2 3^2 4 6 12; 4^2 12^2;
1^2 2 7^2 14; 2^2 14^2; 1^2 15^2; 1 3 7 21 [+ only];
4 28; 2 30; 1 31 [both halves]
```

**Certificate.** An element fixes a coset exactly when its \(A_n\)-class meets \(H\). To enumerate \(x\mapsto Ax+b\), the computation took each even linear part \(A\) in rational canonical form, retaining both even-linear conjugacy classes when its full linear class split. For each such \(A\), the even linear centralizer acts on \(V/(I-A)V\); its orbits give the translation parts \(b\) up to affine conjugacy. The resulting class sizes sum to the displayed \(\lvert H\rvert\) in each case.

For split types, vector \(x\) has label \(\sum_{j=0}^{d-1}p^j x_j\), and \(+\) denotes even conjugacy to the permutation whose cycles run through consecutive labels, shortest cycle first. After deduplication, each unsplit type contributes \(2/z\) and each covered split half contributes \(1/z\), with \(z=\prod_i i^{m_i}m_i!\). In particular, type \((1,3,7,21)\) contributes only \(1/441\), whereas \((1,31)\) contributes \(2/31\).
