REPORT:

**The four-point hypothesis is ruled out at every order.** No latin quandle admits an idempotent \(u=e_p+e_q-e_r-e_s\) on four distinct points. Of 10,080 distinct product matchings, only 32 pass the initial row and column checks. In every surviving case, a single instance of right distributivity forces two support points to coincide. This excludes the proposed witness, not augmentation-zero idempotents of other forms.

Label \(p,q,r,s\) by \(0,1,2,3\), and write \(4=0*1,\ 5=1*0,\ 6=2*3,\ 7=3*2\). These four product labels are **not** assumed to denote distinct points. After canceling diagonal terms, \(u^2=u\) says exactly that the mixed cells, in order \(02,03,12,13,20,21,30,31\), contain the multiset \([4,5,6,7,2,2,3,3]\), where \(xy\) denotes the cell \(x*y\).

I enumerated all \(8!/(2!2!)=10{,}080\) permutations and discarded any that repeated a label in a row or column of the support table. The 32 survivors form the following ten orbits under independent swaps of the positive and negative labels. A triple \(xyz\) invokes \((x*y)*z=(x*z)*(y*z)\); the last column follows by row or column cancellation.

| Mixed cells | Orbit size | Triple | Equality from distributivity | Forced collision |
|---|---:|---|---|---|
| `32473526` | 4 | `202` | \(7=6\) | \(1=2\) |
| `32473562` | 4 | `020` | \(6=2\) | \(2=3\) |
| `32673542` | 4 | `020` | \(4=2\) | \(1=3\) |
| `35423726` | 4 | `020` | \(2=5\) | \(1=3\) |
| `35423762` | 2 | `020` | \(6=5\) | \(1=3\) |
| `35427326` | 2 | `021` | \(6=4*3\) | \(1=2\) |
| `35623742` | 4 | `020` | \(4=5\) | \(1=3\) |
| `35627342` | 4 | `021` | \(2=4*3\) | \(0=1\) |
| `37623542` | 2 | `020` | \(4=7\) | \(1=3\) |
| `37624325` | 2 | `202` | \(4*2=6\) | \(0=1\) |

For example, in `35427326`, triple `021` gives \(6=(0*2)*1=(0*1)*(2*1)=4*3\). Since \(6=2*3\), column \(3\) forces \(4=2\). Now \(1*2=4=2=2*2\), so column \(2\) forces \(1=2\). No completion of this partial table can repair the collision; the same reasoning applies to each listed orbit without any bound on the ambient order.
