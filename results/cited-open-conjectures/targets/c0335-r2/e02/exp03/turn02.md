```python
import sympy as S
import networkx as nx

t, q, u, v = S.symbols("t q u v")
n = 11*q - 2                         # q = 2**(t+1)
cores = {"T": [0,1,2,1,0,5,5,0], "C": [0,0,0,1,1,2,2,3]}

def moments(parents):
    G = nx.Graph((p, i) for i, p in enumerate(parents, 1))
    r = [sum(nx.single_source_shortest_path_length(G, i).values()) for i in range(9)]
    hosts = [i for i in range(9) for _ in range(3-G.degree(i))]
    h = [r[i]+7 for i in hosts]
    # Row sum S_v = q*(11*t+8+Y_v)+3. For core v, Y_v=r[v].
    # At graft depth a on host i, Y_v=r[i]+7+11*a+2**(1-a).
    # B1,B2 sum 2**a times (11*a+2**(1-a)) and its square.
    B1 = 11*((t-1)*q+2) + 2*(t+1)
    B2 = 121*((t*t-2*t+3)*q-6) + 22*t*(t+1) + 8*(1-1/q)
    A1 = sum(r) + (q-1)*sum(h) + 11*B1
    A2 = sum(x*x for x in r) + (q-1)*sum(x*x for x in h) + 2*sum(h)*B1 + 11*B2
    M = S.expand((q*(11*t+8)+3)*n + q*A1)   # 1' D 1
    V = S.expand(n*A2 - A1**2)                # n*sum(Y^2)-(sum Y)^2
    for height in range(4):
        g = G.copy()
        for i in hosts:
            layer = [len(g)]
            g.add_edge(i, layer[0])
            for _ in range(height):
                nxt = []
                for p in layer:
                    for _ in range(2):
                        child = len(g)
                        g.add_edge(p, child)
                        nxt.append(child)
                layer = nxt
        z = [sum(d.values()) for _, d in nx.all_pairs_shortest_path_length(g)]
        Q = 2**(height+1)
        at = {t:height, q:Q}
        assert sum(z) == M.subs(at)
        assert len(z)*sum(x*x for x in z)-sum(z)**2 == Q**2*V.subs(at)
    return M,V

(MT,VT),(MC,VC) = [moments(p) for p in cores.values()]
print("difference of ordered distance sums:", S.factor(MT-MC))
# Lower(1,T)>Upper(1,C) iff 4*M_C>V_C.
P = S.Poly(S.expand(q*(4*MC-VC)), q)
print("q*(4*M_C - V_C) by descending powers of q:", P.all_coeffs())
print("M_C:", S.collect(MC,q))
for name, M, V in [("T",MT,VT),("C",MC,VC)]:
    # Exponentially smaller terms are polynomials in t times negative powers of q.
    print(name, "mean leading expression:", S.expand(M).coeff(q,2)/121,
          "limiting row-mean variance:", S.expand(V).coeff(q,2)/11**4)
for sub in [{q:2**31+v, t:30+u}, {q:2**31*(1+u)+v, t:30+u}]:
    p = S.Poly(P.as_expr().subs(sub), u,v)
    bad = [term for term in p.terms() if term[1] < 0]
    print("shift", sub, "negative coefficients:", bad, "constant:", p.coeff_monomial(1))
    if not bad:
        break
```
