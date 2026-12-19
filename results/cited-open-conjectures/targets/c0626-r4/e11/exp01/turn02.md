REPORT:

**The 18-core hypothesis holds.** All **28,048,800** labeled 23-site subsets of \(G/2G\) contain a certified core. Their nine-site complements gave 29 fiber-size orbits and **107 site-set orbits** under translations and induced automorphisms. Every representative yielded a core within 21 trials; none required the exhaustive fallback.

For each core, exact truncated multiplication over \(\mathbb F_2\) gave \(t^7x_1^3x_2^3x_3^3y_1y_2\) with coefficient 1. Higher-degree terms vanish, so changing the lifts cannot change the tagged product. Thus every one of the 2,048 tagged targets has an odd indexed count for **every** lift.

In particular, target \((0,4)\in G\oplus C_8\) gives a zero sum of length 4 or 12 inside the 18-term core. A four-term zero sum also forces a twelve-term one in the ambient 23 terms: remove the four and apply \(D(G\oplus C_4)=15\) to 15 remaining terms tagged by 1. A length 8 or 12 finishes immediately; a second four leaves 15 terms, where any of 4, 8, or 12 finishes using the removed fours as needed.

One reproducible example uses sites \(\{0,\ldots,23\}\setminus\{20\}\), encoded as \(4a+b\) with the low-to-high bits of \(a,b\) giving the three \(C_4\) parities and two \(C_2\) coordinates. A certified core is \(\{0,1,2,3,4,5,7,8,9,11,12,13,16,17,19,21,22,23\}\). With all \(C_4\) high bits zero, exact indexed DP gives \((N_4,N_{12})=(1,124)\) on the core and \((5,8314)\) on the full sequence.

**No counterexample:** a length-23 sequence in \(C_4^3\oplus C_2^2\) with \(N_{12}=0\) would have to repeat a site modulo \(2G\). The computation does not settle those sequences or the general conjecture.
