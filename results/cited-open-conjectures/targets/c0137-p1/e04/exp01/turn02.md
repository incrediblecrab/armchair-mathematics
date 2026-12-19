REPORT:

No counterexample was found. **None of the 4,998,094,414 unordered pairs** \(3\le n<m\le100000\) with \(\varphi(n)\ne\varphi(m)\) admits an irreducible non-cyclotomic quartic unit factor of \(\Phi_n+\Phi_m\).

Of the 1,377 quartics in the coefficient box, 1,191 were irreducible over \(\mathbb Q\), 506 of those had no real roots, and 502 remained after excluding the four cyclotomic quartics. For each survivor, I evaluated the Möbius product at a modular root of order greater than 100,000. The first prime produced 2,515 opposite-value collisions across 496 quartics. **Every collision failed at a second prime.** This is an exact exclusion: if the monic quartic divided the sum over \(\mathbb Q\), the sum would vanish at its modular roots at both primes.

For example, \(x^4-4x^3+3x^2+2x+1\) matched \((n,m)=(23447,97934)\) at \(x=52014951\bmod 1000000021\): the residues summed to \(736672780+263327241\equiv0\). But at its root \(x=475342060\bmod 1000000087\), they summed to \(99162890+817063233=916226123\not\equiv0\).

The quartic-unit route is exhausted on this grid. The result is consistent with Nicol’s conjecture but does not exclude other factor degrees or larger indices.
