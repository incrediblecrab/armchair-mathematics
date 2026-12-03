```python
from itertools import combinations
from math import comb, prod
from fractions import Fraction
from sympy import Poly, symbols

T = symbols("t")

def cells(p):
    return {(i, i+h) for i, a in enumerate(p, 1) for h in range(a)}

def interval(lam, mu):
    s, r = len(lam), len(mu)
    lo = mu + (0,)*(s-r)
    ideals, lengths = [], []
    for h in range(r, s+1):
        for parts in combinations(range(lam[0], 0, -1), h):
            p = parts + (0,)*(s-h)
            if all(a <= b <= c for a,b,c in zip(lo,p,lam)):
                ideals.append(p)
                lengths.append(h)
    index = {p:i for i,p in enumerate(ideals)}
    edges = {}
    for j,p in enumerate(ideals):
        for i,b in enumerate(p):
            if b > lo[i]:
                q = p[:i]+(b-1,)+p[i+1:]
                if q in index:
                    edges.setdefault((i,b), []).append((index[q],j))
    # Row-major cell order: between comparable ideals there is exactly
    # one way to add their difference in this order.
    batches = [edges[c] for c in sorted(edges)]
    def zeta(v):
        w = v.copy()
        for batch in batches:
            for i,j in batch:
                w[j] += w[i]
        return w
    v = [0]*len(ideals)
    v[index[lo]] = 1
    return v, index[lam], lengths, zeta

def det(M):
    M = [row[:] for row in M]
    sign, prev = 1, 1
    for i in range(len(M)-1):
        j = next((h for h in range(i,len(M)) if M[h][i]), None)
        if j is None:
            return 0
        if j != i:
            M[i],M[j] = M[j],M[i]
            sign = -sign
        pivot = M[i][i]
        for j in range(i+1,len(M)):
            x = M[j][i]
            for h in range(i+1,len(M)):
                M[j][h] = (M[j][h]*pivot-x*M[i][h])//prev
        prev = pivot
    return sign*M[-1][-1]

def paths(lam, mu, t, diag):
    r = len(mu)
    starts = [(a,i) for i,a in enumerate(mu,1)]
    starts += [(1,i+v) for i,v in enumerate(diag,r+1)]
    M = []
    for x,y in starts:
        row = []
        for j,c in enumerate(lam,1):
            dx,dy = c-x,t+j-1-y
            row.append(comb(dx+dy,dx) if min(dx,dy)>=0 else 0)
        M.append(row)
    return det(M)

def endpoint_audit(lam, mu, v, lengths, zeta):
    r,s = len(mu),len(lam)
    bylen = {h:[i for i,b in enumerate(lengths) if b==h] for h in range(r,s+1)}
    states = {():v}
    tests = 0
    sample = None
    for t in (2,3,4):
        nxt = {}
        for hist,vec in states.items():
            w = zeta(vec)
            for h in range(hist[-1] if hist else r,s+1):
                history = hist+(h,)
                diag = tuple(sum(a<i for a in history) for i in range(r+1,s+1))
                n = sum(w[j] for j in bylen[h])
                p = paths(lam,mu,t,diag)
                assert p == n, (lam,mu,t,diag,p,n)
                tests += 1
                if t==4 and diag==tuple(4*j//(s-r) for j in range(s-r)):
                    sample = (diag,n)
                if t<4:
                    vec2 = [0]*len(v)
                    for j in bylen[h]:
                        vec2[j] = w[j]
                    nxt[history] = vec2
        states = nxt
    return tests,sample

for m in (6,7):
    N = 2*m
    A = tuple(range(N,0,-2))
    def comp(p):
        return tuple(j for j in range(N,0,-1) if j not in p)
    offsets = [i+j-2 for i in range(1,m+2) for j in range(1,m+1)]
    den = prod(a+1 for a in offsets)
    P = Poly(1,T)
    for a in offsets:
        P *= Poly(T+a,T)
    target = Fraction(1,m*comb(N,m))
    for n,nu in enumerate(((),(1,),(2,))):
        if n:
            P = P-P.shift(-1)
        slope = Fraction(int(P.nth(1)),den)
        assert P.nth(0)==0 and slope==target
        pos = sum(1 for h in range(1,P.degree()+1) if P.nth(h)>0)
        reflected = {(N+1-j,N+1-i) for i,j in cells(A)-cells(nu)}
        assert reflected == cells(comp(nu))-cells(comp(A))
        for orient,lam,mu in (("original",A,nu),("reflected",comp(nu),comp(A))):
            v,top,lengths,zeta = interval(lam,mu)
            w = v
            values = []
            d = sum(lam)-sum(mu)
            for t in range(d+1):
                values.append(w[top])
                assert den*w[top]==P.eval(t), (m,n,orient,t)
                if t<d:
                    w = zeta(w)
            audits,sample = endpoint_audit(lam,mu,v,lengths,zeta)
            print("m,deleted,orientation:",m,n,orient,
                  "| ideals:",len(v),"| F(2),F(3):",values[2:4],
                  "| slope:",slope,"| positive degrees:",(pos,d),
                  "| diagonal determinants matched:",audits,
                  "| t=4 sample:",sample,flush=True)
```
