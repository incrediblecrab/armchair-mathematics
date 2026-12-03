```python
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd
from time import monotonic

W=160
Z=1<<W
clock=monotonic()
def guard():
    if monotonic()-clock>265: raise TimeoutError

@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))
def mul(f,g):
    if len(f)>len(g): f,g=g,f
    out={}
    for k,v in f.items():
        for l,w in g.items():
            t=k+l
            out[t]=out.get(t,0)+v*w
    return out
@lru_cache(8192)
def digs(p):
    a=[]
    while p:
        a.append(p&(Z-1))
        p>>=W
    return tuple(a)
@cache
def geom(n):
    rows=[]
    for T in triang(0,n-1):
        steps={e:1<<(8*t) for t,e in enumerate(T)}
        def p(a,b): return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1): return {0:Z}
            if b==a+1: return {0:1}
            if (a,b) in steps: return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f=mul(p(a,c),p(b,d))
            for k,v in mul(p(a,d),p(b,c)).items(): f[k]=f.get(k,0)+v
            return {k-steps[c,d]:v for k,v in f.items()}
        A=tuple(p(0,i) for i in range(1,n-1))
        B=tuple(p(i,n-1) for i in range(1,n-1))
        rows.append((T,A,B))
        arc.cache_clear()
    return rows

@lru_cache(16384)
def norm(row):
    shift=min(((p&-p).bit_length()-1)//W for p in row if p)
    g=gcd(*(gcd(*digs(v)) for v in row))
    return tuple((p>>(W*shift))//g for p in row)

def rows(n,r,s,H):
    lo,hi=max(0,H-s),min(r,H)
    uniq=set()
    for T,A,B in geom(n):
        for i,j in combinations(range(n-2),2):
            guard()
            def product(fs):
                out={0:1}
                for f in sorted(fs,key=len): out=mul(out,f)
                return out
            base=product([B[i]]*(r-hi)+[B[j]]*(s-H+lo))
            polys=[mul(base,product([A[i]]*h+[A[j]]*(H-h)+[B[i]]*(hi-h)+[B[j]]*(h-lo)))
                   for h in range(lo,hi+1)]
            for k in set().union(*polys):
                uniq.add(norm(tuple(f.get(k,0) for f in polys)))
    return uniq

# Compute a half-only certificate for D(q): split Cauchy--Binet terms
# at equal intermediate indices, borrowing half the gap-one minors on
# either side. Gaps >=2 are left untouched. Detect interval support
# independently via state-support signatures, not via determinants.
def features(rows):
    boxes=set()
    supports=set()
    negwide=0
    for row in rows:
        guard()
        a=list(map(digs,row))
        m=len(row)
        b=max(map(len,a))
        tab={t:tuple(x[t] if t<len(x) else 0 for x in a) for t in range(b)}
        zero=(0,)*m
        get=lambda t:tab.get(t,zero)
        def M(t,k):
            U,V,Y,X=get(t),get(t-1),get(t+k-1),get(t+k)
            return tuple(u*y-v*x for u,v in zip(U,V) for x,y in zip(X,Y))
        supports.add(tuple(sum(1<<j for j,y in enumerate(x) if y) for x in a))
        # For k>=2 the minor only needs k=2 plus interval-supported
        # individual LC rows, but check all k explicitly here.
        for k in range(2,b+1):
            for t in range(0,b+1-k):
                negwide+=min(M(t,k))<0
        for t in range(0,b+1):
            x=M(t,0)+M(t-1,1)+M(t,1)
            g=gcd(*x)
            if g: boxes.add(tuple(i//g for i in x))
    return boxes,supports,negwide

def gaps(L,R):
    def suppconv(x,y):
        s=0
        while x:
            bit=x&-x
            s|=y<<(bit.bit_length()-1)
            x-=bit
        return s
    def interval(x):
        return not x or not ((x+(x&-x))&x)
    bad=0
    for l in L:
        for r in R:
            s=0
            for x,y in zip(l,reversed(r)): s|=suppconv(x,y)
            bad+=not interval(s)
    return bad

def study(n,r,s,H):
    A=rows(6,r,s,H)
    B=A if (n==6 and r==s) else rows(n,s,r,H)
    X,ls,lw=features(A)
    Y,rs,rw=features(B) if B is not A else (X,ls,lw)
    w=tuple(comb(r,h)*comb(s,H-h) for h in range(max(0,H-s),min(r,H)+1))
    m=len(w)
    d=m*m
    def dual(y):
        return tuple(w[h]*w[g]*y[b*d+(m-1-g)*m+(m-1-h)]
                     for b in (0,2,1) for h in range(m) for g in range(m))
    def signs(v):
        return (sum(1<<i for i,x in enumerate(v) if x<0),
                sum(1<<i for i,x in enumerate(v) if x>0))
    def grouped(data):
        out={}
        for v in data: out.setdefault(signs(v),[]).append(v)
        return out
    G=grouped(X)
    K=grouped(map(dual,Y))
    print("A,H,r,s",n+1,H,r,s,"rows",len(A),len(B),"wide negative",lw,rw,
          "gapful support-pairs",gaps(ls,rs),"grouped local features",len(X),len(Y),
          "elapsed",round(monotonic()-clock,1),flush=True)
    tested=bad=0
    first=None
    for (xn,xp),xs in G.items():
        for (yn,yp),ys in K.items():
            if not ((xn&yp) or (yn&xp)): continue
            for x in xs:
                guard()
                for y in ys:
                    dot=sum(a*b for a,b in zip(x,y))
                    tested+=1
                    if dot<0:
                        bad+=1
                        if first is None: first=(x,y,dot)
                if bad>1000: break
            if bad>1000: break
        if bad>1000: break
    print(" tested potentially conflicting local pairs",tested,"negative grouped minors",bad,
          "first",first,"elapsed",round(monotonic()-clock,1),flush=True)

try:
    for r,s,H,n in ((2,3,1,6),(3,2,1,8),(3,2,2,8),(1,8,1,6),(4,4,1,8),(8,8,1,6),(4,4,2,8)):
        study(n,r,s,H)
except TimeoutError:
    print("Time budget reached.",flush=True)
```
