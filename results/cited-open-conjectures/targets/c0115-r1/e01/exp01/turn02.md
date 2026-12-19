REPORT:

**The rank-and-kernel conjecture is false.** The binary codes \(H_2^{3,4,0}\) and \(H_2^{2,1,2,2}\) both have length \(65{,}536=2^{16}\) and \((\operatorname{rank},\operatorname{ker})=(51,8)\), but they are inequivalent: puncturing to a kernel block gives rank **11** for the first code and **14** for the second.

| Code | Rank contributions by support size \(0,1,2,3\) | Rank | Exact kernel size | Rank on a kernel block |
|---|---:|---:|---:|---:|
| \(H_2^{3,4,0}\) | \(3+18+26+4\) | 51 | 256 | 11 |
| \(H_2^{2,1,2,2}\) | \(4+21+22+4\) | 51 | 256 | 14 |

**Rank certificate.** To rebuild the codes, take \((s,q)=(3,(1,1,2,2,2,2))\) or \((4,(1,2,4,4,8,8))\). For each message \((u,v)\) and column parameter \(a\), form
\[
W=u+\sum_{i=1}^6 q_i a_i v_i \pmod{2^s},
\qquad 0\le u<2^s,\quad 0\le a_i,v_i<2^s/q_i.
\]
Use the Gray coordinates \(W_{s-1}+\sum_{j<s-1}h_jW_j\) from (3). These span the same columns as the individual digits \(W_j\). I took finite differences in \(a\) at zero and performed exact binary elimination over all \(131{,}072\) messages. For digit \(j\), a difference of multi-order \(b\) vanishes if \(\sum_i q_i b_i>2^j\): it is the coefficient of \(z^{2^j}\) in \((1+z)^u\prod_i((1+z)^{q_iv_i}-1)^{b_i}\) over \(\mathbb F_2\). Thus the cutoff omits no rank. Grouping by \(\{i:b_i>0\}\) gave the table; all larger supports contributed zero. Elimination also retained 51 independent **original Gray coordinates** in each case.

**Kernel certificate.** Projection onto those coordinates is injective on the entire span. Each projected code \(C\) had \(131{,}072\) distinct words. Since \(0\in C\), every stabilizing translation lies in \(C\). In each case, \(130{,}816\) candidates were rejected by a witness \(c\in C\) with \(x+c\notin C\); each of the remaining 256 passed against **every** \(c\in C\). Hence both kernel dimensions are exactly 8.

**Inequivalence certificate.** I retained the coordinates with every \(a_i\) even and \(h\) of even parity—the zero kernel block of Proposition 5.1. Exact elimination on its 512 coordinates gave the ranks 11 and 14 above. Within each code all kernel blocks give permutation-equivalent puncturings (Proposition 5.3), and an equivalence must carry a block to a block with the same punctured rank (Lemmas 4.3–4.4). The mismatch therefore rules out equivalence, including translations. The two codes have different \(s\), so this pair refutes the joint-invariant conjecture, not the fixed-\(s\) rank conjecture.
