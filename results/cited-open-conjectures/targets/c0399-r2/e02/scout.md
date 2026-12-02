**None of the three proposed tests can produce a counterexample.** Over the specified full belts, the generic red totals are respectively **30, 54, and 32**. In the third test the fixed vertex wins red exactly **4** times. These conclusions use pre-existing dilogarithm and periodicity results; they do not settle the conjecture for every periodic cluster algebra.

1. **The tensor products: use the functional dilogarithm identity rather than scan the fan.** Tomoki Nakanishi’s *Dilogarithm identities for conformal field theories and cluster algebras: simply laced case* applies to \(X_r\otimes A_{\ell-1}\), covering both proposed rectangles with \(\ell=6\). Take the ordinary positive \(T\)-system with initial values \(e^{s\lambda_i}\), and let \(Y\) be the ratio of the red neighbor product to the blue neighbor product. Then \(s^{-1}\log Y\) tends to the **signed tropical difference** \(\Gamma-\Delta\). Consequently the normalized Rogers dilogarithm \((6/\pi^2)L(Y/(1+Y))\) tends to 1 at each red mutation and 0 at each blue mutation. Genericity is exactly what excludes an intermediate limit. On one belt parity the functional identity gives \(h_Xr(\ell-1)\); equivalently, its full-time sum counts two parities, and the other parity can be filled by a time-shifted copy of the first. Thus **every** generic interval in the \(A_2\otimes A_5\) scan has total \(3\cdot10=30\), and the \(A_3\otimes A_5\) cover has total \(4\cdot15=60\).

2. **The \(A_5,D_4\) bigraph: dilogarithm constancy reduces the test to one exact labeling.** Galashin–Pylyavskyy’s periodicity theorem supplies the ordinary positive \(T\)-system period for this admissible ADE bigraph. Commutation can be checked as \(A_5M=MA_{D_4}\), where the blue incidence matrix \(M\) has rows \(e_d,e_c,e_a+e_b,e_c,e_d\).

   Here the Frenkel–Szenes dilogarithm constancy argument can be checked directly, without assuming a tensor-product identity. On periodic space-time write \(x=\log T\), extended by zero off its parity, and let \(S\) shift time by one. At mutation sites,
   \[
   a=\log Y=(\Gamma-\Delta)x,\qquad
   b=\log(1+Y)=(S+S^{-1}-\Delta)x.
   \]
   The two operators are symmetric and commute. Hence \(\sum(b\,da-a\,db)=0\), which is twice the differential of the Rogers dilogarithm sum. The sum is therefore constant on positive initial conditions. Taking the same tropical limit as above shows that **all generic labelings have the same red total**.

   To evaluate it, in the stated vertex order take
   \[
   v=(1,\sqrt3,2,\sqrt3,1,\sqrt6,\sqrt2,\sqrt2,\sqrt2).
   \]
   It satisfies \(\Gamma v=\sqrt3\,v\) and \(\Delta v=\sqrt2\,v\). Thus \(t_i(t)=v_i u_t\) reduces the exchange to \(u_{t+1}+u_{t-1}=\max(\sqrt3u_t,\sqrt2u_t)\). An exact repeating cycle, starting at \(t=0\), is
   \[
   (2+\sqrt3,\ 2+\sqrt3,\ 1+\sqrt3,\ 1,\ -1,\ -1-\sqrt2,\ -1-\sqrt2,\ -1,\ 1,\ 1+\sqrt3).
   \]
   There are no zeros, and red wins precisely when \(u_t>0\). Each parity has three positive entries per cycle, hence each vertex wins red six times in the prescribed twenty half-steps: **\(9\cdot6=54\)**.

3. **The diagonal fold: hypothesis 2 supplies a second unfolding.** Write the orbit labels on the rectangular cover as first row \(p_1,\ldots,p_5\), middle row \(q_1,q_2,z,q_2,q_1\), and last row the reverse of the first. Downstairs, split only the fixed vertex \(z\) into two vertices \(z_1,z_2\), each labeled \(z/2\). The new red components are the paths
   \[
   p_1-q_1-p_5,\qquad p_2-q_2-p_4,\qquad z_1-p_3-z_2.
   \]
   The blue components are the path \(p_1-\cdots-p_5\) and the star with center \(q_2\) and leaves \(q_1,z_1,z_2\). This is **exactly the second test graph with directions exchanged**. Each split vertex sees half the old comparison, and their neighbors see the sum of the two half-labels, so every strict sign is preserved throughout the belt. Exchanging the starting color merely reverses the full belt.

   If \(R\) is the folded red total and \(F\) its fixed-vertex contribution, the rectangular cover gives \(2R-F=60\). The second unfolding gives \(R+F=90-54=36\). Thus **\(R=32\) and \(F=4\)**, independently of how close the initial labeling is to the proposed wall.
