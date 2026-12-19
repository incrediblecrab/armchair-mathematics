REPORT:

**No counterexample exists in this family.** For any number of weighted five-cycle components with positive bag sizes, every \(K_s\vee P_k\)-saturated host in the conjecture’s range has **at least four more edges** than the conjectured value.

The component dynamic program tested all 9,316 unordered pairs of reflection-reduced components of order at most 10, for \(3\le k\le7\) and every admissible \(s\ge4\). Of 376,444 parameter cases, 166,543 were forbidden-subgraph-free and strictly cheaper than the conjectured value; **none was saturated**. Saturation itself is possible with more components: for \(\overline G=3C_5\), \(k=3\), the maximum center size was 4 before deletion and 5 after each of the 15 complement-edge deletions. Thus \(G\) is \(K_5\vee P_3\)-saturated, but has 90 edges versus the conjectured 65.

**Certificate for arbitrary bag sizes and component counts.** Write \(C_i\) for complement component \(i\), \(\alpha_i=\alpha(C_i)\), \(A=\sum_i\alpha_i\), and \(d=A-s\). Number the bags cyclically with bag 0 the clique. Insert a host edge \(xy\) between bags 2 and 3 of \(C_i\). A newly created copy must use \(xy\), and every edge of \(K_s\vee P_k\) belongs to a \(K_{s+2}\) in that graph. Thus \(x,y\) need \(s\) common host neighbors forming a clique. Inside \(C_i\), their only common host neighbors are in bag 0, which contributes at most one. Consequently
\[
s\le A-\alpha_i+1,\qquad \alpha_i\le d+1.
\]
This already rules out saturation with just one component.

For \(r\ge2\) components, fix a maximum independent set \(I_i\) in each \(C_i\) and put \(t_i=|C_i|-\alpha_i\). One vertex per bag induces a \(C_5\). At most two of those five vertices lie in \(I_i\), so \(t_i\ge3\); of the five nonedges on those vertices, at least four have an endpoint outside \(I_i\). Hence
\[
|E(C_i)|\le \binom{t_i}{2}+t_i\alpha_i-4
          \le \binom{t_i}{2}+t_i(d+1)-4.
\]
Putting \(m=n-s=\sum_i t_i+d\) and expanding gives
\[
\binom m2-m-|E(\overline G)|
\ge \sum_{i<j}t_it_j-2\sum_i t_i+4r+\binom d2-d
\ge 9\binom r2-2r-1\ge4.
\]
The middle bound holds because increasing any \(t_i\) by one increases the expression by \(\sum_{j\ne i}t_j-2>0\), and \(\binom d2-d\ge-1\).

By the paper’s Theorem 2.1, \(\operatorname{sat}(m,P_k)\le m\) for \(m\ge a_k\). The host’s excess over the conjectured value is therefore \(\binom m2-|E(\overline G)|-\operatorname{sat}(m,P_k)\ge4\). This rules out the weighted-five-cycle hypothesis, not counterexamples in other graph families.
