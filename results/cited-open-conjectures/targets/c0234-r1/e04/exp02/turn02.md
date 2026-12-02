REPORT:

**\(g(D(16,9))=20\).** The endpoint-incompatibility hypothesis is false: 2,945 of the \(8^6=262{,}144\) normalized interiors admit nonzero endpoints with \(z=xy\), giving 2,985 normalized first halves. Every one closed under direct replay of equation (1).

**Explicit certificate.** In \(\mathbb F_9=\mathbb F_3[\omega]/(\omega^2+1)\), take
\[
h=(1,1,1,1,1,1,1,1,\omega,\omega)
\]
and use the 20 increments \((h,-h)\), without reversing the second half. Here \((x,y,z)=(1,\omega,\omega)\), and the midpoint calculation gives \(a-d=2t^{10}=(\prod_i h_i)t^{10}\).

To reconstruct the circuit, start at the zero edge. Add each increment to the moving vertex’s color, moving left first and alternating thereafter. Hold the opposite vertex fixed and solve (1) for the moving coordinates in order \(i=2,\ldots,16\), setting \(l_1=l_2\) immediately after computing \(l_2\) on each left move. The final edge was the zero edge; the 20 cyclic vertices were distinct, and all \(20\cdot15=300\) adjacency residuals were zero. This attains the paper’s lower bound \(g_{16}=20\).

| Linear rank | Inconsistent interiors | Consistent, 0 endpoint pairs | 1 pair | 2 pairs | 6 pairs |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 | 1 |
| 2 | 3,783 | 48 | 69 | 35 | 0 |
| 3 | 227,390 | 27,978 | 2,840 | 0 | 0 |

The nonlinear constraint ruled out 28,026 linearly consistent interiors, but not all of them. Thus \((16,9)\) is not a counterexample; this computation does not decide the general conjecture.
