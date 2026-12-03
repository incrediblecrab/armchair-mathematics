```python
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, perm
import sympy as sp

q = sp.Symbol("q")
pairs = list(combinations(range(4), 2))

def matrix(B):
    cols, rows = [], {}
    for b0 in range(B + 1):
        for b1 in range(B - b0 + 1):
            for b2 in range(B - b0 - b1 + 1):
                b = (b0, b1, b2, B - b0 - b1 - b2)
                c = tuple(r + 3*v for r,v in zip((0,1,1,2),b))
                for i,j in pairs:
                    for k,l in pairs:
                        if i > k or j > l:
                            continue
                        x = tuple(c[h] - (i,j,k,l).count(h) for h in range(4))
                        if min(x) < 0:
                            continue
                        col = len(cols)
                        cols.append((b,(i,j),(k,l)))
                        terms = defaultdict(int)
                        for a,d,s in ((i,j,1),(j,i,-1)):
                            for f,g,v in ((k,l,1),(l,k,-1)):
                                y = tuple((a,f).count(h) for h in range(4))
                                z = tuple((d,g).count(h) for h in range(4))
                                terms[y,z] += s*v
                        for (y,z),sgn in terms.items():
                            if not sgn:
                                continue
                            for h in range(4):
                                for order in range(3,c[h]+1,3):
                                    for ey,ez in product(range(y[h]+1),range(z[h]+1)):
                                        ex = order - ey - ez
                                        if not 0 <= ex <= x[h]:
                                            continue
                                        e = (ex,ey,ez)
                                        out = tuple(u[:h]+(u[h]-v,)+u[h+1:]
                                                    for u,v in zip((x,y,z),e))
                                        row = rows.setdefault((e,)+out,{})
                                        a0,a1 = row.get(col,(0,0))
                                        # Divided powers in x only, in both bases.
                                        w = sgn*perm(y[h],ey)*perm(z[h],ez)
                                        row[col] = (a0+w,a1+w*(c[h]-order))
    rows = {k:{i:v for i,v in row.items() if v != (0,0)}
            for k,row in rows.items()}
    return cols, {k:row for k,row in rows.items() if row}

def axpy(dst, src, scalar):
    if scalar:
        for i,v in src.items():
            w = dst.get(i,0) + scalar*v
            if w:
                dst[i] = w
            else:
                dst.pop(i,None)

def solver(rows, R):
    piv, plan = {}, []
    for label,src in sorted(rows.items(),key=lambda kv:(len(kv[1]),kv[0])):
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
        if len(piv) == R:
            break
    assert len(piv) == R
    desc = sorted(piv,reverse=True)

    def solve(w, free):
        rhs = {}
        for src,j,v,steps in plan:
            s = -sum(y*w[i] for i,(x,y) in src.items() if y and i in w)
            s -= sum(f*rhs[k] for k,f in steps if k in rhs)
            if s:
                rhs[j] = s/v
        u = dict(free)
        for j in desc:
            s = rhs.get(j,0) - sum(v*u[i] for i,v in piv[j].items() if i in u)
            if s:
                u[j] = s
        return u
    return set(piv), solve

def check(rows, u, w):
    den = lcm(*(v.denominator for vec in (u,w) for v in vec.values()))
    a = {i:int(den*v) for i,v in u.items()}
    b = {i:int(den*v) for i,v in w.items()}
    for label,src in rows.items():
        s = sum(x*a.get(i,0)+y*b.get(i,0) for i,(x,y) in src.items())
        if s:
            raise ArithmeticError(("nonzero coefficient of pencil times lift",label,s,den))

def lift(rows, solve, free_col, rank):
    chain = [solve({}, {free_col:F(1)})]
    check(rows,chain[0],{})
    basis = {}
    for t in range(1,rank+2):
        v = solve(chain[-1],{})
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
            vec,coeff = basis[j]
            axpy(a,vec,-s)
            axpy(rel,coeff,-s)
        if a:
            continue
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
        return g, sp.factor(sum(v*q**i for i,v in enumerate(p)))
    raise AssertionError("no dependence in the pivot space")

for B,R in ((3,164),(4,344),(5,616)):
    cols,rows = matrix(B)
    piv,solve = solver(rows,R)
    free = sorted(set(range(len(cols)))-piv)
    print("B",B,"rows",len(rows),"columns",len(cols),"independent classical pivots",R,
          "free columns",free,flush=True)
    for f in free:
        g,p = lift(rows,solve,f,R)
        assert all(g[0].get(i,0)==int(i==f) for i in free)
        support = set().union(*(set(u) for u in g))
        print("  free",f,"label",cols[f],"lift degree",max(i for i,u in enumerate(g) if u),
              "support size",len(support),"free-coordinate polynomial",p,
              "all residuals zero",flush=True)
    print("CERTIFIED B",B,"rank over Q(q)",R,"formal nullity",len(free),flush=True)
```
