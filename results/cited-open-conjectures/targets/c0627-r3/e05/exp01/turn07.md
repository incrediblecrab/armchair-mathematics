REPORT:

**The exhaustive search found no counterexample: \(s_{15}(C_3^5)=25\).** The minimum indexed count \(N_{15}\) at length 25 is exactly **1**, attained by 15 zeros and two copies of each of the five standard basis vectors. Each selected basis count must be divisible by 3 but is at most 2, so the 15 zeros are the unique choice. Deleting one zero gives \(N_{15}=0\) at length 24.

The exact Fourier sieve retained **11 of 65** sorted fibre profiles at \(B\le-27{,}015\). Two disjoint zero triples already force a solution: among the remaining 19 terms, lifting to \(C_3^5\oplus C_9\) gives a zero sum of length 9 or 18. Inside an 18-term zero sum, applying the Davenport bound to 13 terms in the length-tracking lift \(C_3^6\), then taking the complement if needed, gives length 9, 12, or 15. The reserved triples complete each to 15.

That left **32 profile–target cases**: a triple-free 25-term sequence requiring length 15, or a triple-free 22-term remainder requiring length 12 or 15. The largest layer had affine rank at least three. Exact sumset tests eliminated every rank-three case. At rank four, enumeration of **9,891 cap support orbits** and their allowed multiplicities left **1,009** profile–template pairs after cardinality and zero-membership pruning. All 1,009 were eliminated by the full-fibre test: for every possible pair of outer-layer scalar histograms, an admissible length split had its entire required 27-point fibre in the largest layer’s attainable sumset.

There were **zero survivors**. This settles the tested parameter \((q,r,k)=(3,5,5)\) in favor of the conjecture, not the general statement.
