> Conjecture 1.6 in [3] asserts that the maximum is attained at \(i=d-1\) or \(i=d\).

1. “In (2), it suffices to take the maximum over distances \(i>d/2\).”
   \[
   c_2(\Gamma)^2=\max_{\lfloor d/2\rfloor+1\le i\le d}i^2\frac{1-u_1(\theta_1)}{1-u_i(\theta_1)}.\tag{2}
   \]

2. “All graphs in this paper are finite, simple, undirected, and connected. We assume that they have at least two vertices.”

3. “A graph \(\Gamma=(X,E)\) of diameter \(d\) is distance-regular if, whenever \(\partial(x,y)=i\), the numbers of neighbors of \(y\) at distances \(i-1\), \(i\), and \(i+1\) from \(x\) depend only on \(i\).”

4. “Let \(\Gamma\) be a finite connected distance-regular graph of diameter \(d\ge 1\) and valency \(k\). Write its distinct adjacency eigenvalues as \(k=\theta_0>\theta_1>\cdots>\theta_d\). Let \(A_i=v_i(A_1)\) be its distance-\(i\) matrix, let \(k_i=v_i(k)\), and put \(u_i(\theta_j)=v_i(\theta_j)/k_i\). The sequence \(u_0(\theta_j),u_1(\theta_j),\ldots,u_d(\theta_j)\) is called the cosine sequence for \(\theta_j\).” “In particular, \(u_0(\theta_j)=1\) and \(u_1(\theta_j)=\theta_j/k\).”

5. “For an injective map \(F\) from the vertex set of \(\Gamma\) to a Euclidean space, define
   \[
   \operatorname{dist}F=
   \left(\max_{x\ne y}\frac{\lVert F(x)-F(y)\rVert}{\partial(x,y)}\right)
   \left(\max_{x\ne y}\frac{\partial(x,y)}{\lVert F(x)-F(y)\rVert}\right),
   \]
   where \(\partial\) is the graph distance. The least Euclidean distortion \(c_2(\Gamma)\) is the infimum of \(\operatorname{dist}F\) over all such maps and all finite-dimensional Euclidean target spaces.”
