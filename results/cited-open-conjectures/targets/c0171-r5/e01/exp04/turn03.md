REPORT: The triangular-ladder hypothesis is ruled out. **Every width vector in this family satisfies \(R\ge\mathrm{rad}\)**, so none gives a counterexample. This does not settle the conjecture for other graphs.

The exact search covered all 335,922 vectors of lengths \(1\) through \(7\) over \(\{0,1,2,3,8,64\}\). The seven all-zero vectors gave equality; every other gap was positive. The smallest positive gap was \(2\sqrt6/3-7/6\), attained at \(a=(1)\).

**Certificate for arbitrary widths.** Write \(G\) for the ladder and \(r=(k+L)/2\). Project each satellite in set \(i\) to \(v_i\), fixing the rim. This projection does not increase distances, so every vertex is at least \(r\) steps from the rim antipode of its image. Conversely, from any rim vertex, at least one of the consecutive vertices \(v_i,v_{i+1}\) is within \(r-1\) steps. Thus every satellite is within \(r\) steps of that rim vertex, and \(\mathrm{rad}(G)=r\).

Now replace the return path by two pendant paths of length two, one at \(v_0\) and one at \(v_k\), to obtain \(H\). The new leaves are exactly \(k+4\) steps apart: projection onto the retained path shows that satellites cannot shorten the \(k\) steps between \(v_0\) and \(v_k\). All retained degrees are unchanged. The two edges adjoining the core retain their weights, while \(L-2\) edges of weight \(1/2\) are replaced by two leaf edges of weight \(1/\sqrt2\). Hence \(R(H)-R(G)=\sqrt2-(L-2)/2\). Applying the paper’s Yang–Lu bound to \(H\) gives
\[
R(G)\ge \frac{k+4}{2}+\sqrt2-1-\left(\sqrt2-\frac{L-2}{2}\right)
=\frac{k+L}{2}=\mathrm{rad}(G).
\]
