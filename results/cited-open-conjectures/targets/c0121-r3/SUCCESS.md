Verifier confirmed a counterexample.

CONSTRUCTION:
Use a decagon with vertices 0,...,9 in cyclic order. Write pij for the diagonal (i,j), set boundary edges to 1, and use p_ik p_jl=p_ij p_kl+p_il p_jk for i<j<k<l. Triangulations give seeds of the same coefficient-free type A7 algebra. Set M=p18^19 p36. The bad seed is (a,b,c,d,e,f,h)=(p02,p24,p04,p57,p79,p59,p05); the good seed is {p13,p16,p17,p18,p19,p35,p36}. In the bad seed vary only h, fixing the exponents of (a,b,c,d,e,f) to (-10,6,-7,2,-19,6).

VERIFIER:
VERDICT:
{"refutes":true,"reason":"Conjecture 1.1(2) is false, and the answer to Question 8.2 is no. The same type A7 cluster monomial M=p18^19 p36 is log-concave and unimodal in one seed and neither in the other.","certificate":"Both listed sets consist of seven pairwise noncrossing decagon diagonals, so both are triangulations. The good seed contains p18 and p36, hence every nonzero coordinate slice of M has a single entry equal to 1. In the bad seed (a,b,c,d,e,f,h)=(p02,p24,p04,p57,p79,p59,p05), recursive Ptolemy expansion with boundary edges set to 1 and exact integer multiplication give [a^-10 b^6 c^-7 d^2 e^-19 f^6]M = 157966380 h^-10 (120+116h+119h^2). At q=-9, cancelling the common factor reduces the log-concavity test to 116^2=13456 < 14280=120*119. The strict decrease from 120 to 116 followed by the increase to 119 also rules out unimodality."}

