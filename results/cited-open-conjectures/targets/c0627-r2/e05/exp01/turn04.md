REPORT:

Every length-85 sequence on nine distinct points of \(C_9^5\) has a 45-term zero sum. The exact search found **no counterexample**. Together with the eight-point exclusion, this means a counterexample at \(q=9,\ k=r=5\) would need at least ten distinct points. It does not settle Conjecture 1.1 in general.

The enumeration covered all 473 permutation classes of reduced rank-three kernels, accounting for 25,095,280 labeled subspaces. Writing \(m_i=9b_i+c_i\) and \(B=\sum b_i\), the exact counts were:

| \(B\) | Kernel representatives × labeled deficit allocations | Misses at \(z=3v\) | Miss classes after symmetry | Classes missing in all 13 directions for some lift |
|---:|---:|---:|---:|---:|
| 2 | 608,751 | 1,782 | 90 | 0 |
| 3 | 145,772,451 | 634,635 | 53,912 | 0 |

In fact, **no three-direction join was needed**. Each of the 54,002 remaining classes had a single projective direction \(a\) such that, for **every** one of the \(3^5=243\) shifts \(Xa\), at least one of the 54 choices \(z=\pm a+3v\) worked. Its kernel residue \(x=[Wz]_9\) satisfied \(x_i\le c_i\) and \(45-9B\le\sum_i x_i\le45\). Since the tagged kernel forces \(9\mid\sum_i x_i\), adding exactly \((45-\sum_i x_i)/9\) of the available nine-copy blocks gives feasible counts \(n_i\) of length 45 and sum zero. These contribute \(\prod_i\binom{m_i}{n_i}>0\) to the paper’s indexed coefficient.

The other block totals leave no gap: \(B<2\) cannot reach length 85, and for \(B\ge4\), setting aside four blocks leaves 49 tagged terms. Since \(D(C_9^6)=49\), those terms contain a zero sum of length \(9j\), \(1\le j\le5\); restoring \(5-j\) blocks gives length 45. Nonspanning supports are covered as well: after translation, Smith form factors their \(5\times8\) difference matrix as \(U[D\ 0]V=(UD)[I_5\ 0]V\). A witness on the spanning preimage projects to one on the original support, and undoing translation preserves its sum because \(9\mid45\).
