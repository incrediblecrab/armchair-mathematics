I don’t know an explicit counterexample or a pre-paper result that settles Conjecture 7.3. The strongest shortcut I see is for the **three-line duals**: one classical circuit-hyperplane relaxation gives the exact change in \(H^*\) for every added transversal, independently of the three line sizes.

1. **Binary tensor restrictions — finite Segre geometry.** The 21 columns form the binary Segre variety \(\mathrm{PG}(1,2)\times\mathrm{PG}(2,2)\) in \(\mathrm{PG}(5,2)\); Hirschfeld’s *Projective Geometries over Finite Fields* is a classical reference. There is a direct rank oracle independent of the subspace enumeration. If \(U,V,W\) are the spans in \(\mathbb F_2^3\) of the three masks, then
   \[
   r(A,B,C)=\dim U+\dim V+\dim W-\dim(U\cap V\cap W).
   \]
   Indeed, the kernel of \((u,v,w)\mapsto(u+w,v+w)\) consists of the diagonal triples from that intersection. This works for **every submask**, so it can independently reconstruct the flats of any candidate. A check on the full configuration: 21 ambient hyperplanes meet it in 13 points and 42 meet it in 9, according as the defining \(2\times3\) binary matrix has rank one or two.

2. **Three-line duals — circuit-hyperplane relaxation.** Write \(N_t\) for the primal matroid and \(r=n-3\). The new triple is a circuit-hyperplane of \(N_{t+1}\); relaxing it gives \(N_t\). Relaxation commutes with duality by taking the complementary circuit-hyperplane, a standard construction in Oxley’s *Matroid Theory*. This gives the exact identity
   \[
   H^*_{N_t^*}=H^*_{N_0^*}
   +t\left(H^*_{\,U_{r-1,r}\oplus U_{1,1}}-H^*_{\,U_{r,r+1}}\right).
   \]
   The reason is that relaxing a circuit-hyperplane \(D\) replaces the single hyperplane \(D\) by the \(r\) hyperplanes \(D-e\). Every changed flat chain passes through one of these old or new hyperplanes; below it, the proper subflats are just subsets, and above it there is only the top. Thus the change in every rank-selected chain count depends only on \(r\). The paper’s inversion is linear in those counts: expand the inverse over strict chains, then expand each Möbius factor over refining chains. The displayed difference can therefore be computed on the model \(U_{r-1,r}\oplus U_{1,1}\), whose relaxation is \(U_{r,r+1}\). This supplies an independent check on both the **sign and magnitude** of the proposed affine slope. Bonin–Kung’s work on the \(\mathcal G\)-invariant and catenary data gives another route to the flag counts.

3. **Global cycle budget — matroid union and edge exposure.** The elongation is the Edmonds matroid union \(M(mK_v)\vee U_{k,E}\): an independent set is a forest plus at most \(k\) other edges **in total**, not per component. For an independent check on the unsaturated-flat counts, expose distinguishable edge copies in order. After \(j\) edges, with component sizes \(s_1,\ldots,s_h\), exactly \(m\sum_i\binom{s_i}{2}-j\) next choices preserve the partition, and exactly \(m s_i s_q\) merge a specified pair \(i,q\). Start at \(1^v\), aggregate by partition, and divide the length-\(j\) counts by \(j!\) to obtain subset counts. The nullity is \(j-v+h\), so the unsaturated calculation can discard a branch as soon as it reaches \(k\); the same recurrence works inside each prescribed block.

These are reductions and cross-checks, not root certificates. In particular, the relaxation identity proves affinity for the second family but does not imply real-rootedness between its endpoints.
