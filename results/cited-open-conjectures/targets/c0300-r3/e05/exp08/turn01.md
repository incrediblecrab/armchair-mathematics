```python
from fractions import Fraction as Q
from math import lcm
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

G = nx.Graph()
for i in range(8):
    G.add_edges_from([(i, (i+1)%8), (i, 8+i), (8+i, 8+(i+2)%8)])

def test(name, x, y):
    H = G.copy()
    H.remove_nodes_from([x, y])
    V = sorted(H)
    k = len(V)
    L = sorted(set(G[x]) - {y})
    R0 = sorted(set(G[y]) - {x})
    masks = [0]
    for j, v in enumerate(V):
        forbidden = sum(1 << V.index(b) for b in H[v])
        masks += [a | (1 << j) for a in masks if not a & forbidden]
    B = np.array([[(a >> j) & 1 for j in range(k)] for a in masks], dtype=int)
    def trace(a, pair):
        return sum(((a >> V.index(v)) & 1) << j for j, v in enumerate(pair))
    for R in [R0, R0[::-1]]:
        pool = [[[] for t in range(4)] for s in range(4)]
        for i, a in enumerate(masks):
            left, right = trace(a,L), trace(a,R)
            for s in range(4):
                if not s & left:
                    pool[s][right].append(i)

        def oracle(w, m, exact=False):
            if exact:
                score = [sum(w[j] for j in range(k) if a >> j & 1) for a in masks]
            else:
                score = np.einsum('ij,j->i', B, w)
            arg = [[max(cell, key=score.__getitem__) for cell in row] for row in pool]
            F = [[score[i] for i in row] for row in arg]
            closed = []
            for start in range(4):
                d = {start: (0, ())}
                for _ in range(m):
                    d = {t: max((v + F[s][t], path + (arg[s][t],))
                                for s, (v, path) in d.items()) for t in range(4)}
                closed.append(d[start])
            val, word = max(closed)
            return val, tuple(B[list(word)].sum(axis=0).tolist()), F, tuple(masks[i] for i in word)

        for m in (3,5,7):
            ring = nx.Graph()
            for h in range(m):
                ring.add_edges_from(((h,a),(h,b)) for a,b in H.edges)
                ring.add_edges_from(((h,a),((h+1)%m,b)) for a,b in zip(R,L))
            assert len(ring) == 14*m and all(d == 3 for _,d in ring.degree())
            assert not any(nx.triangles(ring).values())
            if not nx.check_planarity(ring)[0]:
                print(name, "L,R", L,R, "m",m,"nonplanar", flush=True)
                continue

            rows = [tuple(m*int(i == j) for j in range(k)) for i in range(k)]
            for step in range(1000):
                A = np.array(rows)
                sol = linprog([0]*k+[1], A_ub=np.c_[A,-np.ones(len(A))],
                              b_ub=np.zeros(len(A)), A_eq=[[1]*k+[0]], b_eq=[1],
                              method="highs-ds")
                assert sol.success, sol.message
                val, row, _, _ = oracle(sol.x[:k], m)
                if val <= sol.fun + 1e-8:
                    break
                assert row not in rows
                rows.append(row)
            else:
                raise RuntimeError("cut limit")

            q = [Q(float(v)).limit_denominator(10**7) for v in sol.x[:k]]
            den = lcm(*(v.denominator for v in q))
            w = [int(v*den) for v in q]
            assert min(w) >= 0 and sum(w) > 0
            aw, _, F, _ = oracle(w, m, exact=True)
            z = Q(aw, sum(w))
            dual = -sol.ineqlin.marginals
            ids = np.flatnonzero(dual > 1e-9)
            counts = [[rows[i][j] for i in ids] for j in range(k)]

            def valid(p):
                return (all(a >= 0 for a in p) and sum(p) == 1 and
                        all(sum(a*c for a,c in zip(p,r)) >= z for r in counts))

            probs = [Q(float(dual[i])).limit_denominator(10**7) for i in ids]
            if not valid(probs):
                tight = [r for r in counts if abs(np.dot(r,dual[ids])-float(z)) < 1e-8]
                C = sp.Matrix([[1]*len(ids)] + tight)
                b = sp.Matrix([1] + [sp.Rational(z.numerator,z.denominator)]*len(tight))
                p, params = C.gauss_jordan_solve(b)
                probs = [Q(a) for a in p.subs(dict.fromkeys(params,0))]
            assert valid(probs), (name,R,m,z)
            alpha = oracle([1]*k,m,exact=True)[0]
            print(name,"L,R",L,R,"m",m,"planar; alpha",alpha,
                  "opt",z,"coverage",z/m,"chi_f",m/z,
                  "dual support",len(ids),"w",w,"F",F,flush=True)

for spec in [('spoke',0,8), ('outer',0,1), ('inner',8,10)]:
    test(*spec)
```
