I don’t have a certified counterexample. One concrete finding is that the **displayed tail inequalities alone do not eliminate \(k=3\)**. There is also a classical vertex-cover bound that eliminates an entire branch of the \(t=2\) search. These are deductions from the stated conditions, not claims of a completed census.

**1. Deletion witnesses: Bollobás set pairs and Hajnal’s degree bound.** For each \(xy\in E(F)\), pair \(A_{xy}=\{x,y\}\) with its deletion witness \(B_{xy}\). Each pair is disjoint, and \(A_e\cap B_f\ne\varnothing\) for every \(e\ne f\). Bollobás’s set-pairs inequality therefore gives
\[
|E(F)|\le \binom{d+3}{2}\qquad(t=2).
\]
This is a useful independent check, but not strong enough for the proposed threshold.

Hajnal’s bound gives a sharper branch exclusion. Write \(\tau\) for minimum vertex-cover size. A witness plus one endpoint covers \(F\), so \(\tau(F)\le d+2\). If equality holds, deleting *any* edge reduces \(\tau\), since its witness already covers the remaining graph with \(d+1\) vertices. Thus \(F\) is \(\tau\)-critical. Hajnal’s degree bound for a \(\tau\)-critical graph without isolates gives
\[
d=\Delta(F)\le 2\tau(F)-|V(F)|+1=d+2-s,
\]
which is impossible for \(s\ge4\). **Only \(\tau(F)\le d+1\) needs searching in that box.**

For a mask-free certificate, put \(B=(N_F(x)\cup N_F(y))\setminus\{x,y\}\). The exact per-edge test is
\[
|B|+\tau\bigl(F-(B\cup\{x,y\})\bigr)\le d+1.
\]
Every vertex of \(B\) is forced, and a cover of the residual graph suffices; the witness can be padded to size \(d+1\). For a root edge \(ru\), the other \(d-1\) root neighbors are forced, so \(N_F(u)\cap V(J)\) must lie in a two-cover of \(J\). This gives a direct encoding check independent of row profiles. LRAT is an established way to certify each UNSAT shard; shard coverage still needs a separate argument.

**2. Helper reuse: count at the \(U\) endpoint.** Let \(L=\overline{F[N_F(r)]}\) be the row graph in which helpers must form a clique. For the proposed partition, the exact identity is
\[
\sum_{u\in U}\deg_L(u)-a(a-1)-af
=2\left(e(L[U])-\binom a2\right)
 +\sum_{v\in M}\bigl(|N_L(v)\cap U|-a\bigr).
\]
Under the stated repair conditions both terms are nonnegative. Reusing the same helper for different masked rows does **not** invalidate this debit: the incidences have different \(M\) endpoints. To reconcile it with the rest of the charge, let \(b_u=|N_F(u)\cap V(J)|\) and \(h_u=\deg_L(u)\). Then \(h_u-b_u=d-\deg_F(u)\), and direct edge counting gives
\[
2e(F)=d(d+1)+td+2e(J)-\sum_u(t-b_u)-\sum_u(h_u-b_u).
\]
These identities check the local accounting; they do not by themselves prove the claimed endpoint bound on \(c\).

**3. Path saturation and the tail.** Kászonyi and Tuza’s *Saturated graphs with minimal number of edges* (1986) is the classical path-saturation reference. For the tuple audit, putting \(q=m-k\) reduces the outsider inequality **exactly** to
\[
q(q+1-2t)\ge 2(c-1).
\]
For every \(t\ge7\), take \(k=3,\ d=t+3,\ m=2t+4\). A \(P_3\)-saturated graph is a matching with at most one isolate, so \(c=t+2\). Here \(q=2t+1\): the inequality reads \(4t+2\ge2t+2\), and \(d\) meets the stated non-endpoint cutoff at equality. Thus **another exclusion is needed for this family**; it is not a host or a counterexample.

The family has a particularly simple exact test: \(K_s\vee P_3=K_{s+3}-e\), a book of two cliques sharing \(K_{s+1}\). In the complement, freeness means every \((s+3)\)-set spans at least two edges. Saturation then means every edge of \(F\) belongs to such a set spanning **exactly two** edges. Those two edges may be adjacent or disjoint; checking both types avoids any clique or path enumeration for this tail.
