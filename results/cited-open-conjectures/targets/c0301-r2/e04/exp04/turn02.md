REPORT:
**No counterexample found.** At boundary \((0,2,0)\), the admissible-array series and the conjectured product agreed at every degree from \(0\) through \(5220\), both before and after multiplication by \((q;q)_\infty(q^2;q^2)_\infty\).

| \(t\) | \(N=(17^{2t}-1)/16\) | \(C_+\) | \(C_-\) | Normalized array coefficient | Raw coefficient on both sides |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 0 | \(+1\) | 1 |
| 1 | 18 | 1 | 2 | \(-1\) | 271 |
| 2 | 5220 | 3 | 2 | \(+1\) | 1592538434528858139547197247556845686647719096351717088636583265388 |

The **product-side cancellation holds for every \(t\)**. The signed theta exponent is \(N=4r^2-r+4s^2\), so \(16N+1=(1-8r)^2+(8s)^2\), with sign \((-1)^{r+s}\). Since \(17=(1+4i)(1-4i)\), Gaussian factorization gives exactly \(2t+1\) representatives up to units. The representative indexed by \(j\) is \(1+8(j-t)i\bmod 16\), so it already has the unique admissible unit orientation and its sign is \((-1)^{j-t}\). Thus the unsigned count grows as \(2t+1\), while the signed count is exactly \((-1)^t\).

The **array calculation was independent** of this factorization. From outer pair \((a,b)\), the six-state recurrence allowed precisely the first-block frequencies \((u,i,j)\) satisfying \(u+\max(a,i)+\max(b,j)\le2\). At length \(L\), deleting that block and lowering the remaining sizes by two gives state \((i,j)\), length \(L-u-i-j\), and weight shift \(2L-u\). This reproduced the predicted cancellation at all three tested family members. The family therefore looks unpromising as a counterexample; array agreement for \(t\ge3\) remains untested.
