```python
from math import comb, prod, ceil, floor
from fractions import Fraction as Q
from functools import cache
import numpy as np
from scipy.optimize import linprog
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def gamma(n,k,s):
    def rk(a,b):
        return min(k,min(a,k-1)+b)
    H = {}
    for a in range(s+1):
        for b in range(n-s+1):
            u = rk(a,b)
            if (a and rk(a-1,b)<u) or (b and rk(a,b-1)<u):
                continue
            c = a+b-u
            p = [0]*c+[(-1)**c]
            for (i,j),(v,f) in H.items():
                if i<=a and j<=b:
                    d = c-v
                    w = (-1)**(d+1)*C(a,i)*C(b,j)
                    for z,h in enumerate(f):
                        for e in range(d+1):
                            p[z+e] += w*h
            if c:
                assert p.pop()==0 and p==p[::-1]
            H[a,b] = c,p
    p = H[s,n-s][1][:]
    d = len(p)-1
    g = []
    for i in range(d//2+1):
        g.append(p[i])
        for j in range(d-2*i+1):
            p[i+j] -= g[-1]*C(d-2*i,j)
    assert not any(p) and g[0]==C(n-1,k)-C(s,k)
    return g

# A constant-composition code chooses e points out of m in each part.
# Pairwise distance is half the Hamming distance. Complementing a part
# preserves it, even if a different part is left uncomplemented.
def canonical(parts):
    return tuple(sorted((m,min(e,m-e)) for m,e in parts if 0<e<m))

@cache
def upper(P,D):
    V = prod(C(m,e) for m,e in P)
    if D==1:
        return V
    if sum(e for m,e in P)<D:
        return 1
    ans = V
    avg = sum(Q(e*(m-e),m) for m,e in P)
    if avg<D:
        ans = min(ans,floor(D/(D-avg)))
    for i,(m,e) in enumerate(P):
        for present in (0,1):
            rest = P[:i]+P[i+1:]+((m-1,e-present),)
            u = upper(canonical(rest),D)
            ans = min(ans,m*u//(e if present else m-e))
    # Integer Plotkin bound: count differing coordinates over all pairs.
    while 1<ans<=500:
        dif = 0
        for m,e in P:
            f,h = divmod(ans*e,m)
            dif += (m-h)*f*(ans-f)+h*(f+1)*(ans-f-1)
        if dif>=D*ans*(ans-1):
            break
        ans -= 1
    return ans

@cache
def lower(P,D):
    V = prod(C(m,e) for m,e in P)
    if D==1:
        return V
    if sum(e for m,e in P)<D:
        return 1
    ball = [1]+[0]*(D-1)
    for m,e in P:
        ball = [sum(ball[j-i]*C(e,i)*C(m-e,i) for i in range(j+1))
                for j in range(D)]
    v = (V+sum(ball)-1)//sum(ball)
    if D==2:
        # A residue class of the sum of within-part element labels.
        m = max(m for m,e in P)
        v = max(v,(V+m-1)//m)
    return v

def shrink(parts,counts,D):
    if any(e>m for m,e in zip(parts,counts)):
        return 0
    return lower(canonical(zip(parts,counts)),D)

def setup(n,k,L):
    O = n-L
    types = [(t,i) for t in range(k,min(L,n+k-2-L)+1)
             for i in range(max(0,t-O),min(t,k-2)+1)]
    rows = {}
    def row(col,cap):
        col = tuple(col)
        if not any(col):
            return
        assert min(col)>=0 and max(col)<=cap
        rows[col] = min(rows.get(col,cap),cap)
    # Shrink every block to a code of prescribed smaller subsets.
    # Codes from distinct blocks remain at distance >= D because their
    # intersection is at most k-2. Charge the fixed L-block as well.
    for s in range(k-1,L+1):
        D = s-k+2
        row([shrink((t,),(s,),D) for t,i in types],
            upper(canonical(((n,s),)),D)-shrink((L,),(s,),D))
        for p in range(max(0,s-O),min(s,L)+1):
            q = s-p
            row([shrink((i,t-i),(p,q),D) for t,i in types],
                upper(canonical(((L,p),(O,q))),D)-shrink((L,0),(p,q),D))
    # Any template of size k-1+2j can meet at most one block
    # in >= k-1+j points. Separate templates by intersection with L.
    for j in range((n-k+1)//2+1):
        b,h = k-1+2*j,k-1+j
        for u in range(max(0,b-O),min(b,L,h-1)+1):
            v = b-u
            col = []
            for t,i in types:
                a = [C(i,f)*C(L-i,u-f) for f in range(u+1)]
                o = [C(t-i,f)*C(O-t+i,v-f) for f in range(v+1)]
                col.append(sum(z*sum(o[max(0,h-f):]) for f,z in enumerate(a)))
            row(col,C(L,u)*C(O,v))
    A = np.array([[z/c for z in col] for col,c in rows.items()])
    return types,rows,A

def ev(g,j,t):
    a,b = t
    m = len(g)-1
    return sum((-1)**(i+j)*v*a**i*b**(m-i) for i,v in enumerate(g))

def bound(g,ds,group,j,t):
    F = ev(g,j,t)
    if F<=0:
        return None,0
    types,rows,A = group
    cost = [-ev(ds[s],j,t) for s,i in types]
    ix = [i for i,c in enumerate(cost) if c>0]
    if not ix:
        return Q(F),0
    obj = np.array([cost[i]/F for i in ix])
    res = linprog(-obj,A_ub=A[:,ix],b_ub=np.ones(len(rows)),
                  bounds=(0,None),method="highs")
    assert res.success,res.message
    if -res.fun>=1+1e-8:
        return None,-res.fun
    # Turn proposed dual multipliers into a rational feasible cover.
    W = [ceil(max(0.,-x)*10**10)+1 for x in res.ineqlin.marginals]
    price = [Q(w,c) for w,c in zip(W,rows.values())]
    paid = [sum(p*col[i] for p,col in zip(price,rows)) for i in ix]
    scale = max(Q(cost[i])/v for i,v in zip(ix,paid))
    assert all(v*scale>=cost[i] for i,v in zip(ix,paid))
    ans = F-sum(W)*scale
    return (ans if ans>0 else None),-res.fun

z = sp.symbols("z")
for r,k in ((7,8),(9,7),(9,8),(11,8)):
    n = r+k
    base = gamma(n,k,0)
    one = {s:gamma(n,k,s) for s in range(k,n-1)}
    ds = {s:[v-u for v,u in zip(g,base)] for s,g in one.items()}
    groups = {s:setup(n,k,s) for s in one}
    boxes = []
    for g in [base,*one.values()]:
        p = sp.Poly.from_list([(-1)**i*v for i,v in reversed(list(enumerate(g)))],z)
        boxes.append(p.intervals(eps=sp.Rational(1,10**8)))
        assert len(boxes[-1])==len(g)-1 and all(a>0 and mult==1 for (a,b),mult in boxes[-1])
    print("r,k",r,k,flush=True)
    for j in range(len(base)):
        if j==0 or j==len(base)-1:
            pts = [(0,1)] if j==0 else [(1,0)]
        else:
            lo = max(Q(str(B[j-1][0][1])) for B in boxes)
            hi = min(Q(str(B[j][0][0])) for B in boxes)
            if lo>=hi:
                print("j",j,"no shared interval among single blocks",flush=True)
                continue
            qs = []
            for b in range(1,201):
                aa,bb = floor(b*lo)+1,ceil(b*hi)-1
                if aa<=bb:
                    qs.append(Q((aa+bb)//2,b))
                if len(set(qs))>=6:
                    break
            qs += [((lo*i+hi*(20-i))/20).limit_denominator(100000) for i in range(1,20)]
            pts = [(q.numerator,q.denominator) for q in dict.fromkeys(qs) if lo<q<hi]
        best = None
        for t in pts:
            vals = []
            for L,g in one.items():
                b,ratio = bound(g,ds,groups[L],j,t)
                vals.append((L,b,ratio))
            if all(b is not None for L,b,v in vals):
                b,L = min([(Q(ev(base,j,t)),0)]+[(b,L) for L,b,v in vals])
                assert b>0
                print("j",j,"t",t,"exact lower bound floored",floor(b),"tightest L",L,flush=True)
                break
            bad = [(round(v,5),L) for L,b,v in vals if b is None]
            key = (len(bad),max(bad)[0])
            if best is None or key<best[0]:
                best = (key,t,bad)
        else:
            print("j",j,"unresolved: (score, t, [(LP loss ratio,L)])",best,flush=True)
```
