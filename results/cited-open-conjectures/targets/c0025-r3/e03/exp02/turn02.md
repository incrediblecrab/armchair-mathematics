REPORT:

**The action of \(\Omega_8^+(2)\) on cosets of \(A_9\) is not a counterexample.** Exactly \(96{,}324{,}991\) of its \(174{,}182{,}400\) elements are derangements. Thus
\[
\delta=\frac{13{,}760{,}713}{24{,}883{,}200}
=\frac{89}{325}+\frac{90{,}305{,}077}{323{,}481{,}600}.
\]
This rules out the proposed action but does not settle Question 2.24.

On the even-weight subspace of \(\mathbb F_2^9\), start with \(X=\{\mathbf1+e_i:1\le i\le9\}\). Set \(a=e_1+e_2\) and \(s_u(v)=v+(v\cdot u)u\). Closing \(X\) under the maps \(s_u s_a\) for all \(u\) of weight \(2\) or \(6\) gives **960 distinct frames**. Testing each \(A_9\)-class representative for *setwise* stabilization gives, in particular, three fixed frames for a 9-cycle in either split class, even though it fixes no member of \(X\).

The exact certificate below groups the class counts by \(f\), the number of fixed frames: \(N_f\) is the number of elements of the stabilizer \(A_9\) fixing exactly \(f\) frames.

| \(f\) | \(N_f\) | \(f\) | \(N_f\) |
|---:|---:|---:|---:|
| 1 | 34,992 | 12 | 10,920 |
| 2 | 39,312 | 16 | 945 |
| 3 | 40,320 | 24 | 2,240 |
| 4 | 41,580 | 72 | 168 |
| 5 | 3,024 | 96 | 378 |
| 8 | 7,560 | 960 | 1 |

Every frame has a conjugate stabilizer, and an element fixing \(f\) frames occurs in exactly \(f\) of those stabilizers. Hence the number of nonderangements is \(960\sum_f N_f/f=77{,}857{,}409\), giving the derangement count above.
