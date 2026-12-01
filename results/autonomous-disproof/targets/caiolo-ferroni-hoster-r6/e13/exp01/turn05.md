```python
from functools import cache
from math import comb
from collections import Counter
import sympy as sp

x = sp.Symbol("x")

@cache
def separators(r):
    n,d = r-2,(r-1)//2
    A,f = [1],[1]+[0]*n
    for j in range(1,n+1):
        A = [((k+1)*A[k] if k<len(A) else 0)
             + ((j-k)*A[k-1] if k else 0) for k in range(j)]
        for k,v in enumerate(A):
            f[k+1] += comb(n,j)*v
    g = []
    for k in range(n//2+1):
        g.append(f[k]-sum(v*comb(n-2*i,k-i) for i,v in enumerate(g)))
    P = sp.Poly.from_list([(-1)**k*g[k] for k in reversed(range(len(g)))],x)
    Q = 1<<180
    roots = P.intervals(eps=sp.Rational(1,4*Q))
    assert len(roots)==P.degree() and all(m==1 and a>0 for (a,b),m in roots)
    W = []
    for j,((a,b),_) in enumerate(roots[:d-1],1):
        l,u = int(sp.floor(a*Q)),int(sp.ceiling(b*Q))
        W.append(tuple(((-1)**(j+k)*(l if (j+k)%2==0 else u)**k*Q**(d-k),
                        (-1)**(j+k)*(u if (j+k)%2==0 else l)**k*Q**(d-k))
                       for k in range(d+1)))
    return W

def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,w in enumerate(b):
                v[i+j]+=c*w
    return tuple(v)

def family(r,ds,h):
    # Minimal feasible jump positions are precisely h.  Q is a direct sum
    # of U_{d_i,n_i}, plus L loops; all blocks are rationally realizable.
    ns = tuple(pos-prev+d for prev,pos,d in zip((0,)+h,h,ds))
    cs = tuple(n-d for n,d in zip(ns,ds))
    L = r-1-h[-1]
    assert sum(ns)+L==r+2 and all(n>d for n,d in zip(ns,ds))
    allmask=(1<<len(ns))-1
    R=[sum(c for i,c in enumerate(cs) if mask>>i&1) for mask in range(allmask+1)]
    @cache
    def bounds(mask,b):
        out=[]
        sub=mask
        while True:
            mult=tuple(comb(b,k) for k in range(b+1))
            for i,(n,c) in enumerate(zip(ns,cs)):
                if (mask^sub)>>i&1:
                    mult=conv(mult,tuple(comb(n,k) for k in range(c)))
            out.extend((sub,i,v) for i,v in enumerate(mult) if v)
            if not sub:
                return out
            sub=(sub-1)&mask

    # Direct Theorem 4.9 flag sum. Each omitted rank in D contributes -1;
    # each rank in S contributes t; consecutive S-ranks are forbidden.
    # A selected rank breaks the string of omitted ranks.
    W=[(1,)]
    for g in range(1,r):
        W.append(tuple((-1)**(g-i)*comb(g+1-i,i) for i in range((g+1)//2+1)))
    last=[(1,)]+[tuple(-v for v in W[g-1]) for g in range(1,r)]

    @cache
    def data(mask,b):
        k=R[mask]+b
        if not k:
            return (1,), (1,)
        F,G=[0]*(k+1),[0]*(k//2+1)
        for sub,i,mult in bounds(mask,b):
            gap=k-R[sub]-i
            if gap==0:
                continue
            U,V=data(sub,i)
            sign=1 if gap%2 else -1
            for j,v in enumerate(U):
                w=sign*mult*v
                for l in range(j,j+gap+1):
                    F[l]+=w
            for l,w in enumerate(conv(V,W[gap-1])):
                G[l]+=mult*w
        return tuple(F),tuple(G)

    d=(r-1)//2
    cols=[]
    for j in range(r):
        H,G=[0]*r,[0]*(d+1)
        for mask,b,mult in bounds(allmask,L):
            gap=r-R[mask]-b-j
            if gap<=0:
                continue
            U,V=data(mask,b+j)
            for i,v in enumerate(U):
                w=(1 if gap%2 else -1)*mult*v
                for l in range(i,i+gap):
                    H[l]+=w
            for l,w in enumerate(conv(V,last[gap-1])):
                G[l]+=mult*w
        assert H==[sum(G[i]*comb(r-1-2*i,l-i) for i in range(d+1)
                       if i<=l<=r-1-i) for l in range(r)]
        cols.append(tuple(G))
    return ns,L,cols

def shifted(cols,m,j):
    return tuple(sum(comb(m,k-j)*cols[k][i] for k in range(j,len(cols)))
                 for i in range(len(cols[0])))

def sturm(c):
    P=sp.Poly.from_list(c[::-1],x).sqf_part()
    return int(P.count_roots(-sp.oo,0)),P.degree()

p=sp.Poly(192-5349*x+17343*x**2-2877*x**3,x,domain=sp.QQ)
print("rank-7 wrong-sign tail reduced at separator:",
      p.rem(sp.Poly(43*x*x-26*x+1,x,domain=sp.QQ)).as_expr(), flush=True)

triples=[(4,5,6),(5,6,7),(5,6,7),(6,7,9),(7,8,9),(9,10,11),(10,11,12),
         (9,10,12),(11,12,13),(13,14,15),(14,15,16),(15,16,17),(16,17,18),
         (17,18,19),(18,19,20),(19,20,21),(20,21,22),(21,22,23),(22,23,24),
         (23,24,25),(24,25,26),(25,26,27),(26,27,28),(27,28,29),(28,29,30),(29,30,31)]
pairs=[(10,11),(11,12),(11,13),(12,14),(13,15),(13,16),(14,17),(15,17),(16,17),
       (19,20),(20,22),(21,23),(22,23),(23,24),(23,26),(24,27),(25,27)]
cases=[(r,(1,1,1),h) for r,h in enumerate(triples,7)]
cases += [(r,(2,1),h) for r,h in enumerate(pairs,16)]
counts=Counter()
for r,ds,h in sorted(cases):
    ns,L,cols=family(r,ds,h)
    S=separators(r)
    def certified(c,strict):
        if min(c[0],c[-1])<(1 if strict else 0):
            return False
        return all(sum(v*(lo if v>=0 else hi) for v,(lo,hi) in zip(c,row))
                   >=(1 if strict else 0) for row in S)
    for a in range(1,33):
        if all(certified(shifted(cols,a,j),j==0) for j in range(r)):
            counts[ds,a]+=1
            break
        c=shifted(cols,a,0)
        if not certified(c,True):
            print("finite m",r,ds,h,a,sturm(c),flush=True)
    else:
        print("unresolved infinite family",r,ds,ns,L,flush=True)
    if r==16 and ds==(2,1):
        for m in (1,2,16):
            c=shifted(cols,m,0)
            print("rank 16 Q blocks",list(zip(ds,ns)),"loops",L,"m",m,
                  "Gamma",c,"Sturm/sqf",sturm(c),flush=True)
    if r%4==0:
        print("through case",r,ds,"all-m certificates",sum(counts.values()),flush=True)
print("first successful Newton shifts by pattern",dict(counts))
```
