```python
from pathlib import Path
from tempfile import mkstemp
import os

fd, module = mkstemp(prefix="lr_chambers_", suffix=".py", dir=".")
os.close(fd)
source = r'''
from fractions import Fraction as Q
from functools import reduce, lru_cache
from itertools import combinations
from math import gcd
from collections import Counter
import sympy as sp

def primitive(v):
    g = reduce(gcd, v)
    return tuple(x//g for x in v)

# A vertex is (denominator, denominator * row multiplicities).
# Its mask records exactly the inherited inequalities tight there.
def cut(P, vals, bit=0, equality=False):
    pos = [i for i,s in enumerate(vals) if s > 0]
    neg = [i for i,s in enumerate(vals) if s < 0]
    out = [(v,a|bit) for (v,a),s in zip(P,vals) if s == 0]
    if not equality:
        out.extend(P[i] for i in pos)
    if not pos or not neg:
        return out
    facets = {}
    for i,(_,a) in enumerate(P):
        while a:
            f = a & -a
            facets[f] = facets.get(f,0) | (1 << i)
            a ^= f
    allv = (1 << len(P))-1
    for i in pos:
        u,ai = P[i]
        for j in neg:
            v,aj = P[j]
            common = ai & aj
            # The minimal common face is an edge iff its only vertices are i,j.
            incident, left = allv, common
            while left and incident.bit_count() > 2:
                f = left & -left
                incident &= facets[f]
                left ^= f
            if incident.bit_count() == 2:
                x,y = -vals[j],vals[i]
                out.append((primitive(tuple(x*a+y*b for a,b in zip(u,v))), common|bit))
    return out

def shape(rows, overlaps):
    lam = [0]*len(rows)
    for i in reversed(range(len(rows)-1)):
        assert 0 <= overlaps[i] <= min(rows[i:i+2])
        lam[i] = lam[i+1]+rows[i+1]-overlaps[i]
    return tuple(lam),tuple(a+b for a,b in zip(lam,rows))

def all_content_poly(rows, overlaps, k=3):
    lam,nu = shape(rows,overlaps)
    P = [((1,),0)]
    nf = 0
    for r,R in enumerate(rows):
        m = min(k,r+1)
        prod = []
        for v,a in P:
            for j in range(m):
                tail = tuple(R*v[0] if z==j else 0 for z in range(k))
                active = (((1<<m)-1) ^ (1<<j)) << nf
                prod.append((v+tail,a|active))
        P = prod
        nf += m
        if r:
            for j in range(k):
                def slack(v):
                    up = 1+(r-1)*k
                    dn = up+k
                    return ((lam[r-1]-lam[r])*v[0]+sum(v[up:up+j])
                            -sum(v[dn:dn+j+1]))
                P = cut(P,[slack(v) for v,_ in P],1<<nf)
                nf += 1
            for j in range(k-1):
                def slack(v):
                    return sum(v[1+j:1+r*k:k])-sum(v[2+j::k])
                P = cut(P,[slack(v) for v,_ in P],1<<nf)
                nf += 1
        if len(P)>2200:
            raise OverflowError(("vertex budget",r+1,len(P)))
    return P

def weight(v,k,j):
    return sum(v[1+j::k])

def section(P,k,j,a):
    a=Q(a)
    return cut(P,[weight(v,k,j)*a.denominator-a.numerator*v[0] for v,_ in P],
               equality=True)

def hilbert(lo,hi):
    # The normalized scale p is integral in our saturated boundary plane;
    # q is an actual content part, not an integral-lift coordinate.
    assert lo <= hi
    if lo==hi:
        return [(lo.denominator,lo.numerator)]
    points=set()
    basis=[]
    for p in range(1,lo.denominator+hi.denominator+1):
        for q in range(-((-p*lo.numerator)//lo.denominator),
                       (p*hi.numerator)//hi.denominator+1):
            if not any((p-a,q-b) in points for a,b in basis if a<p):
                basis.append((p,q))
            points.add((p,q))
    return basis

def tableaux(rows,overlaps,mu,p=1,cap=None):
    k=len(mu)
    lam,nu=shape(rows,overlaps)
    n=len(rows)
    @lru_cache(None)
    def visit(r,prev,rem):
        if r==n:
            return [()] if not any(rem) else []
        R=p*rows[r]
        used=tuple(a-b for a,b in zip(mu,rem))
        bounds=[min(R,rem[j],used[j-1]-used[j] if j else R)
                if j<=r else 0 for j in range(k)]
        out=[]
        def fill(j,need,cur):
            if j==k:
                if need:
                    return
                if r and any(p*(lam[r-1]-lam[r])+sum(prev[:a]) < sum(cur[:a+1])
                             for a in range(k)):
                    return
                nxt=tuple(x-y for x,y in zip(rem,cur))
                for tail in visit(r+1,cur,nxt):
                    out.append(cur+tail)
                    if cap and len(out)>=cap:
                        break
                return
            for z in range(max(0,need-sum(bounds[j+1:])),min(need,bounds[j])+1):
                fill(j+1,need-z,cur+(z,))
                if cap and len(out)>=cap:
                    return
        fill(0,R,())
        return out
    return visit(0,(0,)*k,tuple(mu))

def classify(P,p,tabs):
    assert P
    v0=P[0][0]
    D=sp.Matrix([[v0[0]*b-v[0]*a for a,b in zip(v0[1:],v[1:])] for v,_ in P])
    piv=D.rref()[1]
    d=len(piv)
    fractional=any(p%v[0] for v,_ in P)
    if d!=2:
        return d,None,bool(fractional)
    i,j=(a+1 for a in piv)
    xy=sorted(set((Q(p*v[i],v[0]),Q(p*v[j],v[0])) for v,_ in P))
    def cross(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def chain(pts):
        st=[]
        for z in pts:
            while len(st)>=2 and cross(st[-2],st[-1],z)<=0:
                st.pop()
            st.append(z)
        return st[:-1]
    hull=chain(xy)+chain(reversed(xy))
    I=sum(all(cross(a,b,(t[i-1],t[j-1]))>0 for a,b in zip(hull,hull[1:]+hull[:1]))
          for t in tabs)
    return d,I,bool(fractional)

def run(rows,overlaps):
    k=3
    lam,nu=shape(rows,overlaps)
    assert reduce(gcd,lam+nu)==1
    P=all_content_poly(rows,overlaps)
    print("shape",lam,nu,"total-poly vertices",len(P),flush=True)
    stats=Counter()
    hits={}
    gens=set()
    for fixed in range(3):
        var=(fixed+1)%3
        last=3-fixed-var
        lim=max((Q(weight(v,k,fixed),v[0]) for v,_ in P),default=0)
        for h in range(int(lim)+1):
            S=section(P,k,fixed,h)
            if not S:
                continue
            # A change in the feasible vertex bases requires a vertex of S:
            # between successive projected vertices, each fiber vertex travels
            # on a fixed edge. Its endpoint limits certify Minkowski additivity.
            walls=sorted(set(Q(weight(v,k,var),v[0]) for v,_ in S))
            for l,u in (list(zip(walls,walls[1:])) or [(walls[0],walls[0])]):
                stats["closed slice cones"]+=1
                H=hilbert(l,u)
                stats["nonunimodular cones"]+=int(len(H)>2)
                for p,q in H:
                    mu=[0]*3
                    mu[fixed],mu[var]=p*h,q
                    mu[last]=p*sum(rows)-sum(mu)
                    key=p,tuple(mu)
                    if key in gens:
                        continue
                    gens.add(key)
                    tabs=tableaux(rows,overlaps,mu,p,4)
                    if len(tabs)!=3:
                        continue
                    T=section(S,k,var,Q(q,p))
                    d,I,frac=classify(T,p,tabs)
                    hits[key]=(d,I,frac)
                    stats["base-three",d,I,frac]+=1
                    if d not in (1,2) or (d==2 and I):
                        for M in range(2,2*max(d,2)+2):
                            F=len(tableaux(rows,overlaps,tuple(M*x for x in mu),p*M))
                            if F not in (2*M+1,(M+1)*(M+2)//2):
                                print("FAILURE",tuple(p*a for a in lam),tuple(mu),
                                      tuple(p*a for a in nu),"unit tableaux",tabs,
                                      "dimension",d,"interior",I,"M,F",M,F,flush=True)
                                return
    print("distinct generators",len(gens),"statistics",dict(stats),
          "sample",list(hits.items())[:5],flush=True)
'''
Path(module).write_text(source)
print("module",module,flush=True)
exec(compile(source,module,"exec"))
for rows,overlaps in [
    ((2,2,3,2,2,1),(1,1,2,1,1)),
    ((4,3,4,3,3,2,2),(2,1,2,2,1,2)),
]:
    try:
        run(rows,overlaps)
    except OverflowError as e:
        print(e,flush=True)
```
