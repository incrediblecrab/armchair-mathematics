```python
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import pickle
import sympy as sp

cache = Path("/tmp/g34-brackets-a0_em7bf")
q = sp.Symbol("q")

def axpy(dst, src, scalar):
    if scalar:
        for i, v in src.items():
            w = dst.get(i, 0) + scalar*v
            if w:
                dst[i] = w
            else:
                dst.pop(i, None)

def solver(rows, rank):
    piv, plan = {}, []
    for label, src in sorted(rows.items(), key=lambda kv: (len(kv[1]), kv[0])):
        a = {i:F(x) for i,(x,y) in src.items() if x}
        steps = []
        while a:
            j = min(a)
            v = a.pop(j)
            if j not in piv:
                piv[j] = {i:w/v for i,w in a.items()}
                plan.append((src,j,v,steps))
                break
            steps.append((j,v))
            axpy(a,piv[j],-v)
        if len(piv) == rank:
            break
    assert len(piv) == rank
    descending = sorted(piv, reverse=True)

    # Solve A u = -C w on the selected rows, with specified free coordinates.
    def solve(w, free):
        rhs = {}
        for src,j,v,steps in plan:
            s = -sum(y*w[i] for i,(x,y) in src.items() if y and i in w)
            s -= sum(f*rhs[k] for k,f in steps if k in rhs)
            if s:
                rhs[j] = s/v
        u = dict(free)
        for j in descending:
            s = rhs.get(j,0) - sum(v*u[i] for i,v in piv[j].items() if i in u)
            if s:
                u[j] = s
        return u
    return set(piv), solve

def check(rows, u, w):
    # Check Au+Cw=0 in every original equation after clearing denominators.
    d = lcm(*(v.denominator for vector in (u,w) for v in vector.values()))
    a = {i:int(d*v) for i,v in u.items()}
    b = {i:int(d*v) for i,v in w.items()}
    for label,src in rows.items():
        s = sum(x*a.get(i,0)+y*b.get(i,0) for i,(x,y) in src.items())
        if s:
            raise ArithmeticError(("nonzero residual",label,s,d))

def polynomial_lift(rows, solve, free_col, rank):
    chain = [solve({}, {free_col:F(1)})]
    check(rows,chain[0],{})
    basis = {}
    for t in range(1,rank+2):
        v = solve(chain[-1], {})
        check(rows,v,chain[-1])
        chain.append(v)
        a, rel = dict(v), {t:F(1)}
        while a:
            j = min(a)
            s = a[j]
            if j not in basis:
                basis[j] = ({i:x/s for i,x in a.items()},
                            {i:x/s for i,x in rel.items()})
                break
            vec, coeff = basis[j]
            axpy(a,vec,-s)
            axpy(rel,coeff,-s)
        if a:
            continue

        # sum_j rel[j] h_j = 0, with rel[t]=1. Reverse the relation
        # to clear the denominator of the formal series sum h_j q^j.
        p = [rel.get(t-i,0) for i in range(t)]
        assert p[0] == 1
        g = []
        for s in range(t):
            u = {}
            for i in range(s+1):
                axpy(u,chain[s-i],p[i])
            check(rows,u,g[-1] if g else {})
            g.append(u)
        check(rows,{},g[-1])
        support = set().union(*(set(u) for u in g))
        return g, sp.factor(sum(v*q**i for i,v in enumerate(p))), len(support)
    raise AssertionError("no Krylov dependence within the pivot dimension")

for B,R in ((3,164),(4,344),(5,616)):
    with (cache/f"B{B}.pkl").open("rb") as fp:
        cols,rows = pickle.load(fp)
    if R == len(cols):
        print("B",B,"full classical column rank already certifies formal nullity 0",flush=True)
        continue
    piv,solve = solver(rows,R)
    free = sorted(set(range(len(cols)))-piv)
    print("B",B,"free column indices (zero-based)",free,flush=True)
    for f in free:
        g,p,supp = polynomial_lift(rows,solve,f,R)
        assert all(g[0].get(i,0) == int(i==f) for i in free)
        print(" free",f,"label",cols[f],"degree",max(i for i,u in enumerate(g) if u),
              "supported columns",supp,"free-coordinate polynomial",p,
              "all coefficient residuals zero",flush=True)
    print("B",B,"certified rank over Q(q)",R,"nullity",len(free),flush=True)
```
