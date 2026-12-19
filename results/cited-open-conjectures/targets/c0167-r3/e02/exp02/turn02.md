```python
import sympy as S
import networkx as nx
from itertools import combinations
from math import isqrt

# y = lambda_2+1-k. For z=k+y>k the smaller Schur eigenvalue
# has the sign opposite to P(y). Use d=|a-b| and q=min(s,2*k-s).
k, y, q, d, e, t, h = S.symbols("k y q d e t h")
def P(y, q, d, e):
    return S.expand(y*((k+y)*(k+y-1+e)-q)-d*d)

print("Worst-case P at y=q/k, q=k*t:",
      S.factor(P(t,k*t,k*t,0)))
v = 1-1/k
print("s=k, d<=k-2: gain over the q=d=k-1 cap:",
      S.factor(P(v,k,k-2,0)-P(v,k-1,k-1,0)))

# Dense s=k+h: subtract upper bounds for the degree-difference
# losses on clique edges and on auxiliary edges, respectively.
G = h/k - h*(k-h)/(4*k**3) - (h+1)**2/(4*k**2)
print("Dense envelope G'' and G'(k):",
      S.factor(S.diff(G,h,2)), S.factor(S.diff(G,h).subs(h,k)))
print("Dense G(1)-1/(k+2):", S.factor(G.subs(h,1)-1/(k+2)))

# Sparse s<k: r=sqrt(s/k). After subtracting the auxiliary-edge
# loss, divide by s*(k-s) before subtracting the clique-edge loss.
r = S.symbols("r", positive=True)
print("Sparse remaining allowance per s*(k-s):",
      S.factor((1-r*r-(1-r)**2)/(k**2*r*r*(1-r*r))))
print("Bridge polynomial after y=1-v:",
      S.factor(P(1-t,k,k,1)))

# Near the private corner: j=p+b, h=|p-b|. Solve the spectral
# equation through its constant term without floating point.
w, j, A, B = S.symbols("w j A B")
expansion = S.expand(P(1-A*w+B*w*w,k-h,k-j,e).subs(k,1/w))
A0 = S.solve(expansion.coeff(w,-1), A)[0]
B0 = S.solve(expansion.coeff(w,0).subs(A,A0), B)[0]
print("y=1-A/k+B/k^2+...: A =", A0, "; B =", B0)

# Independently settle the two small k excluded by the dense
# envelope. Use the actual graph, edge degrees and adjacency charpoly.
T = 1 << 80
counts = [0,0]
for K in (1,2):
    for a in range(K+1):
        for b in range(a+1):
            for edge in (0,1):
                g = nx.Graph()
                g.add_nodes_from(range(2*K+2))
                U,V = 2*K,2*K+1
                for off,first,last in ((0,U,V),(K,V,U)):
                    g.add_edges_from(combinations(range(off,off+K),2))
                    g.add_edges_from((first,off+i) for i in range(a))
                    g.add_edges_from((last,off+i) for i in range(K-b,K))
                if edge:
                    g.add_edge(U,V)
                if not nx.is_connected(g):
                    continue
                lo = hi = 0
                for i,l in g.edges():
                    prod = g.degree(i)*g.degree(l)
                    z = isqrt(T*T//prod)
                    lo += z
                    hi += z + int(z*z*prod != T*T)
                poly = S.Matrix(nx.to_numpy_array(g,dtype=int)).charpoly().as_poly()
                def above(x):
                    assert poly.eval(x) != 0
                    return sum(mult*f.count_roots(x,S.oo)
                               for f,mult in poly.sqf_list()[1])
                cutoff = S.Rational(1,K+2)
                if (a,b,edge)==(K,0,1):
                    assert above(S.Rational(lo,T)-1) <= 1
                    assert above(S.Rational(hi,T)-1-cutoff) >= 2
                    counts[0] += 1
                else:
                    assert above(S.Rational(lo,T)-1-cutoff) <= 1
                    counts[1] += 1
print("k=1,2: bridges strictly below cutoff, nonbridges strictly above:", counts)
```
