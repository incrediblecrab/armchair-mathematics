REPORT:

**The scale-16 hypothesis is false. The conjecture survives this test:** every rank-five \((10,7)\) placement in the twelve-type search has a reserved 64-sum or a direct 320-sum using homogeneous packets of **eight**, even though packets of sixteen do not always suffice.

**Explicit counterexample to the packet hypothesis.** In \(C_{64}^5\), let \(e_1,\ldots,e_5\) be the standard basis, \(u=e_4+e_5\), and \(v=e_1-e_2\). Use these labels and multiplicities in order:
\[
\begin{aligned}
G&=(0,e_1,e_2,e_3,e_4,e_5,u-e_1,u-e_2,u-e_3,u,8v,u+8v),\\
m&=(38,47,63,63,63,63,63,63,63,47,31,31).
\end{aligned}
\]
The length is 635, the heavy labels contain an affine basis, and \((x_1+x_2,x_3+x_4,x_5)\) gives six two-label fibers.

At scale 16 the exact indexed packet counts are **\(N_4=N_{20}=0\)**. To check both zeros, merge the light packets into their congruent labels \(0,u\) modulo 4. Each then has capacity three. In a zero-sum, the counts match within each pair \((e_i,u-e_i)\) for \(i=1,2,3\), and within \((e_4,e_5)\): they agree modulo 4 and are individually at most three. Let \(s\) be the sum of the four matched counts, and \(z,b\) the counts on \(0,u\). Then \(s+b\equiv0\pmod4\), so the packet length satisfies
\[
L=2s+b+z\equiv z-b\pmod8.
\]
Since \(-3\le z-b\le3\), neither 4 nor 20 is possible.

At scale eight, the same placement has \((N_8,N_{40})=(1,2{,}685{,}661{,}465{,}039)\). An explicit original-term 320-sum uses counts \((0,32,32,32,32,32,32,32,32,40,0,24)\); its integer sum is \((192,-192,0,192,192)\).

**Exhaustive survivor counts.** The scale-16 screen used one representative per marked heavy parity template: 12 unmarked orbits gave 119 templates after marking the three medium labels. Light lifts were tested jointly on the same heavy assignment, allowing repetition.

| Scale-16 avoidance test | Surviving heavy lifts | Surviving assignments |
|---|---:|---:|
| Heavy labels alone | 95,984 | 95,984 |
| One light | 47,843 | 1,030,501 |
| Both lights, unordered | 4,144 | 8,111,450 |
| Both lights, pairable within quotient fibers modulo 4 | 1,143 | 891,351 |
| Both lights, six distinct quotient parities | 379 | 63,051 |

The scale-eight screen started from **all 4,144** joint-surviving heavy lifts, without imposing either fiber filter. Only two normalized heavy lifts remained. Each admitted six ordered light pairs modulo 4; **none** extended to an avoiding pair modulo 8. This held in all 26 capacity boxes: two with no packet lost, six with a medium loss, fourteen with a high loss, and four with a light loss. These exhaust the possibilities because the multiplicity ceilings total 644, and the nine-term deficit from 644 to 635 can cost at most one eight-packet.

Thus the auxiliary hypothesis fails at scale 16, but no placement in this tier is a counterexample to the conjecture. The general statement remains unresolved.
