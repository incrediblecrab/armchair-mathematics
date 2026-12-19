REPORT:

**No Fano counterexample was found.** Writing \(N=\left|\bigcup_i 2^{H_i}\right|\), the maximum ratio \(N/2^{|C|}\) is exactly **1** in each of three regimes:

- **Arbitrary shifts, \(n\le18\).** The search covered all \(C\), including periodic sets by reduction to their period. The arbitrary-shift search at \(n=19\) was incomplete.
- **Arbitrary shifts and \(n\), \(|C|\le4\).** The search reduced all possible strict wins to 1,514 local relation signatures; none gave \(N>2^{|C|}\).
- **Arbitrary \(n,C\), shifts contained in ten consecutive residues.** For span nine, 224,725,200 cycle/profile evaluations beyond cycle length 18 gave no gain. This covers words of every length: restricting a hole set to the pieces of a simple-cycle decomposition bounds \(N\) by the product of the cycle counts, while the targets \(2^{|C|}\) multiply exactly.

**Exact tie:** Take \(G=\mathbb Z/7\), \(C=\{0,1,3\}\), \(B=\{2,4,5,6\}\), and \(t_j=j\). Then \(H_i=\{i\}\), so the allowed holes are the empty set and seven singletons. Any two holes lie in one translate of \(C\), since every nonzero residue is a difference of two elements of \(C\). Their complements therefore intersect in a translate of \(B\). The density is \(8/128=1/16=2^{-|B|}\), not a strict gain.

The Fano perturbation looks unpromising: equality is attainable, but no tested perturbation beat it. This supports the conjectured bound without settling it for unrestricted shifts or other families.
