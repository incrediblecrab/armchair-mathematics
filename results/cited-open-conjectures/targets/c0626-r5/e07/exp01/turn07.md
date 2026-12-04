REPORT:

The homogeneous-packet hypothesis is **false** in rank-five tier \((9,8)\): a six-fiber placement can avoid both 8- and 40-packet zero-sums with all three lights present. **It does not refute the paper’s conjecture.** Every compatible packet survivor has a 320-term zero-sum once a packet may use two different labels.

The exhaustive search kept lights on the same labeled heavy lift and allowed repeated residues. Counts are for marked-template representatives, before and after the six-fiber test:

| Lost packet | Surviving light pairs | Surviving triples | Six-fiber-compatible triples |
|---|---:|---:|---:|
| Heavy | 4 | 0 | 0 |
| Medium | 4 | 2 | 1 |
| Light | 2 | 2 | 1 |

The no-loss case dominates the heavy-loss case and has no survivors. All four surviving triples belonged to dependency template `044556677`. Write \(u=e_4+e_5\) and order the heavy labels as
\[
H=(0,e_1,e_2,e_3,e_4,e_5,u-e_1,u-e_2,u-e_3).
\]
In each surviving row the light residues were \((u,u,h)\), with medium label \(h=0\) or \(h=u-e_1\). In the light-loss row, \(h\) was the capacity-two light. The six-fiber test found **12** liftable parity kernels for \(h=0\) and **none** for \(h=u-e_1\).

**Explicit placement.** In \(C_{64}^5\), take \(H\) followed by \((u,u+8v,8v)\), where \(v=e_1-e_2\), with multiplicities \((38,63,63,63,63,63,63,63,63,31,31,31)\). Its length is 635, and \((x_1+x_2,x_3+x_4,x_5)\) gives six two-label fibers. Modulo 8, its homogeneous packets aggregate to seven copies of each label in \(H\) and six of \(u\). In any packet zero-sum, the counts on \(e_i,u-e_i\) must match for \(i\le3\), since each count is at most seven. The last two coordinates then force the length to equal \(z-b\pmod{16}\), where \(z,b\) count the packets at \(0,u\). But \(-6\le z-b\le7\), excluding both 8 and 40.

**Why every compatible lift still succeeds.** The exact 39-packet sumset of that aggregate box misses just \(-u=(0,0,0,7,7)\). After reserving the homogeneous packets, the medium and its congruent light each have at least six terms left. Four terms from each form one more packet whose sum divided by eight lies in \(\{0,4\}^5\), never \(u\). Thus 39 reserved packets complete it to a 320-term zero-sum.

For the displayed lift, an explicit 320-term selection in the stated label order is \((36,0,24,0,56,56,32,56,0,24,24,12)\). Its integer coordinate sum is \((256,-320,0,192,192)\), zero modulo 64.
