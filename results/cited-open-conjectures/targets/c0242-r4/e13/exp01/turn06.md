REPORT: The unrestricted search at \(n=8194\) found no counterexample. It excluded every nonconstant profile with \(M_0=M_1=M_2=M_3=0\), so \(\Delta(8194)\le 3\).

After normalizing \(F(0)=0\), the endpoint ties forced the first and last four bits to zero. The shifted 8192nd differences modulo 4 forced \(F(4096)=F(4097)=F(4098)=0\). Modulo 8 they forced \(F(2048+i)=F(6144+i)\) for \(i=0,1,2\). Thus the first occupied shell \(S_d=F(d)+F(8194-d)>0\) had to lie at \(4\le d\le4095\), with \(d=2050\) impossible because \(S_{2050}=S_{2048}\). This left **4,091 possible first depths**, without assuming reflection symmetry.

The folded \(M_0,M_2\) lattice and dyadic tests excluded 3,851 depths. Successive odd-prime joins excluded 192 more, and streaming every matching prefix through further joins excluded the final 48. The dyadic constraints made a measurable difference: at depths 3048–3050 they reduced 840,941 first-prime matches to 311,201; the next two primes left seven and then zero.

No nonempty shell support survived to require orientation or a four-integer-moment check. The sole normalized survivor was the empty support, whose four moments are zero but whose profile is constant. This settles the proposed \(n=8194\) search in favor of the conjecture, not the conjecture for all \(n\).
