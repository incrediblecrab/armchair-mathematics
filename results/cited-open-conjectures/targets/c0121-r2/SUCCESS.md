Verifier confirmed a counterexample.

CONSTRUCTION:
Use the coefficient-free type A7 polygon model: decagon vertices 0,...,9 in cyclic order, boundary edges 1, and pij the diagonal (i,j). Take M=p18^19 p36. The comparison triangulation {13,36,68,18,16,35,08} contains both factors; every nonzero coordinate slice there is a singleton. For the failing seed use (a,b,c,z,d,e,f)=(p02,p24,p04,p05,p57,p79,p59). Vary only the exponent q of z, fixing the exponents of (a,b,c,d,e,f) to (-11,8,-9,4,-19,3).

VERIFIER:
VERDICT: {"refutes":true,"reason":"Both seeds triangulate the same type A7 decagon. In the seed (13,36,68,18,16,35,08), M=p18^19 p36 is a single monomial, so every nonzero coordinate slice is a singleton. In the other seed, the same M has a slice that is neither log-concave nor unimodal.","certificate":"In coordinates (a,b,c,z,d,e,f)=(p02,p24,p04,p05,p57,p79,p59), Ptolemy recursion reconstructs p18 across (02,04,05,59,79) and p36 across (24,04,05,59,57). Exact integer convolution of their Laurent terms gives the entire slice [a^-11 b^8 c^-9 d^4 e^-19 f^3]M = C z^-9(27+26z+27z^2), where C=5370856920. At q=-8 the log-concavity determinant is (26^2-27^2)C^2=-53C^2<0. The strict drop from 27C to 26C followed by a rise to 27C also rules out every mode."}

