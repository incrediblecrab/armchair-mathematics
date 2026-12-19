REPORT:

**No counterexample exists at \(n=8200\): the exhaustive pair-sum sieve proves \(\Delta(8200)\le 3\)** without assuming reflection symmetry. This supports the conjecture but does not settle it for other \(n\).

After normalizing \(F(4100)=0\), the order-8198 difference modulo \(4099\) forced \(H(1)=0\) and \(H(0)=H(2)=H(4099)\). The sieve retained every ternary prefix satisfying both even centered moments modulo each descending prime. Its largest frontier had **414,959,491** prefixes at \(p=5591\); the next three primes reduced that to 786,358, then 162, then one.

At the final prime \(4111\), exactly two prefixes survived through \(k=4089\). Both were zero through \(4073\); their blocks on \(4074,\ldots,4089\) were the zero block and \((0,1,1,1,0,2,0,1,1,0,2,2,1,2,1,2)\). Since \(H(4099)=H(0)=0\), each had exactly \(3^9=19,683\) center extensions.

The exact integer zeroth moment \(\sum_{k=0}^{4099}(-1)^k\binom{8200}{k}H(k)\) vanished for **only one** of those 39,366 extensions: the all-zero prefix with the all-zero tail. Thus no singleton pairs remained to orient. The unique normalized support was empty, with exact order-8197 windows \((0,0,0,0)\). Undoing normalization adds only the constant-one profile; neither constant counts toward \(\Delta(8200)\).
