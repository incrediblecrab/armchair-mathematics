I have no Lean proof of `answer_P` or `answer_notP`. From memory, the question is open already for \(r=4\). The classical general bound, due to Shearer, is
\[
\alpha(G)=\Omega_r\!\left(\frac{n\log d}{d\log\log d}\right)
\]
for fixed \(r\) and large \(d\). The gap is the unbounded factor \(\log\log d\), not the dependence of the constant on \(r\).

**Regularization and the settled cases.** The cases \(r\le 2\) are vacuous under \(d\ge2\). For \(r=3\), Shearer’s triangle-free bound is already in terms of *average* degree:
\[
\alpha(G)\ge n\,\frac{d\log d-d+1}{(d-1)^2}.
\]
It implies the requested order for every \(d\ge2\). The proposed doubling reduction also works: a matching across the cut prevents any mixed triangle, and restricting an independent set to the two copies shows its density cannot increase. For the occupancy argument, exact regularity is unnecessary: if \(\Delta(G)\le D\), then \(\sum_v\mathbb E|I\cap N(v)|\le D\mathbb E|I|\), which is the direction needed.

**What breaks between bipartite and triangle-free neighborhoods.** Alon’s theorem on locally colorable graphs gives \(\alpha(G)=\Omega(n\log d/[d\log(k+1)])\) when every neighborhood is \(k\)-colorable. Thus it covers the proposed bipartite-neighborhood target. To see the distinction in the conditioning argument, write \(Z\) for the number of independent sets of the available graph \(H\), \(m=|V(H)|\), and \(\mu\) for their mean size. For nonempty \(H\), entropy subadditivity gives
\[
\log Z\le \mu\log(em/\mu).
\]
Bipartiteness gives \(m\le 2\log_2 Z\), hence \(\mu=\Omega(\log Z)\). For \(K_{r-1}\)-free \(H\), the elementary Ramsey bound gives only that \(m\) is polynomial in \(\alpha(H)\le\log_2 Z\). Substitution gives \(\mu=\Omega_r(\log Z/\log(2+\log Z))\): splitting at \(Z=\sqrt D\) recovers the classical \(\log\log D\) loss.

There is a concrete obstruction here: **\(\mu=\Omega(\log Z)\) is false for triangle-free \(H\)**. There exist triangle-free graphs of maximum degree \(k\) with \(\alpha(H)=O(m\log k/k)\), whereas the independent-set counting bound of Davies, Jenssen, Perkins and Roberts gives \(\log Z=\Omega(m(\log k)^2/k)\). Thus \(\mu/\log Z=O(1/\log k)\) along such examples. Each can actually occur as a neighborhood in a \(K_4\)-free graph: add one universal vertex. This rules out the pointwise estimate, not an estimate averaged over the conditioning.

**A restriction on block overlays.** The Alon–Krivelevich–Sudakov sparse-neighborhood coloring theorem gives a useful test before optimizing the independence polynomial. For a \(k\)-regular block and \(D=Lk\), once every triangle lies in one block, each neighborhood spans at most \(L\binom{k}{2}\le D^2/(2L)\) edges. The theorem therefore gives \(\alpha(G)=\Omega(n\log L/D)\) for \(L\ge2\). If the post-deletion average degree is asymptotic to \(D\), a counterexample from regular blocks must consequently have **\(\log L=o(\log D)\)**. In particular, increasing the number of layers of a fixed regular block cannot suffice. A relevant construction to compare is Mattheus–Verstraëte’s lower bound for \(R(4,t)\), which uses random bipartitions on geometric blocks; its Ramsey conclusion alone does not control the required ratio \(\alpha(G)d/(n\log d)\).
