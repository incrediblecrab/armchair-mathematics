REPORT:
No counterexample exists in the proposed family. Let \(t=\max(a,b)\). For \(t=1\) the graph is an even cycle and \(R=\mathrm{rad}=kp\). For every \(t\ge2\),
\[
R-\mathrm{rad}\ \ge\ k(5t/8-1)\ \ge\ k/4>0.
\]

The exact search tested all 14,391 labeled parameter tuples with \(4\le p\le16\), at \(k\in\{2,3,8,73,10^9+7\}\), checking every center residue. For an explicit proper overlap, take \((p,a,b,s,k)=(5,2,2,1,2)\). The resulting 20-vertex graph has 8 edges of degree product 6 and 20 of product 9, so \(R=(20+4\sqrt6)/3\). Breadth-first distances give eccentricities \((8,8,8,8,8)\) by residue, hence \(\mathrm{rad}=8\).

**Certificate for all parameters.** From the definition, \(n-2R=\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2\). For endpoint degrees \(x\le y\), the summand is at most \(y/(16x^2)\), since \(4\sqrt{xy}\le y+4x\). Every degree is at most \(2t\). A length-\(c\) clique contains at most \(c^2\) edges, each with \(x\ge c\), so it contributes at most \(t/8\). There are two cliques per period; double-counting shared edges only increases this bound. Any uncovered rim edge with unequal degrees must leave a clique endpoint outward, so there are at most four per period. Each costs at most \(t/32\), since \(x\ge2\). Thus \((n-2R)/(2k)\le3t/8\), giving \(R\ge k(p-3t/8)\).

Shortcutting every copy of a length-\(t\) interval by its endpoint edge leaves a cycle of length \(2h\), where \(h=k(p-t+1)\). From any retained vertex, only its antipode is at cycle distance \(h\). Each omitted vertex sees both ends of a shortcut edge, at least one of which is within \(h-1\). Hence \(\mathrm{rad}\le h\), giving the stated gap. Periodic overlap is therefore ruled out as a counterexample mechanism in this family; the unrestricted conjecture is not decided.
