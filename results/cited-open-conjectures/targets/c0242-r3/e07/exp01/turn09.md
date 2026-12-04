REPORT:
The unrestricted search found **no counterexample at \(n=8266\)** and establishes **\(\Delta(8266)\le 3\)**. Both the symmetric and asymmetric branches exhausted. This closes the reported gap at 8266; it does not prove the conjecture for all \(n\).

After normalizing \(F(0)=F(4133)=F(8266)=0\), the joined rows for \(8263,4129,4127\) admitted only the all-zero assignment on their 39 positions. Further exact modular joins forced \(F=0\) on \([0,1668]\), \([3299,4967]\), and \([6598,8266]\). That left 1,630 reflection pairs, indexed by \(1669\le k\le3298\).

| Branch | Exact exhaustion | Nonconstant survivors |
|---|---|---:|
| \(D\ne0\) | By reflection, the largest nonzero \(D_k\) can be set to \(+1\). The odd centered moments and divided constraints left only \(3254\le k\le3298\) after initial pruning. The full search visited 2,278 nodes. | 0 |
| \(D=0\) | The even centered moments and divided \(S\)-constraints rejected all 1,630 choices of largest occupied pair at the initial node. | 0 |

The moment pruning used integer bounds: for each tested linear combination of the two branch moments, a partial sum was rejected only if the remaining coefficients could not cancel it. Thus the only normalized profile with \(M_0=M_1=M_2=M_3=0\) is the zero profile. Undoing complementation adds only the other constant.
