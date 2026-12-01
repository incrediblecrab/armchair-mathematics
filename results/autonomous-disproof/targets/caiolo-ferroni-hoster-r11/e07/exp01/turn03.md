```python
from itertools import permutations
from operator import itemgetter
from functools import lru_cache
from math import comb
from time import monotonic

# Try to certify the same elongations without requiring multiplicities
# within any region to be equal. An artificial "all-old" calculation
# has only univariate corrections, one for each inactive base flat.
A,B,C,D = 3,12,48,192
CH = {A|B,A|C,A|D,B|C,B|D}
seps = {7:[(1,7),(1,1)], 9:[(1,32),(1,4),(1,1)],
        11:[(1,64),(1,10),(1,2),(1,1)],
        13:[(1,256),(1,32),(1,6),(1,2),(1,1)]}
X = 1 << 256

def rk(n,S):
    j = S.bit_count()
    if n==8:
        return 3 if S in CH else min(4,j)
    if j!=3:
        return min(3,j)
    v=0
    for i in range(7):
        if S>>i&1:
            v ^= i+1
    return 2 if v==0 else 3

def gamma(H,r):
    p=[]
    for j in range(r):
        t=(H+X//2)%X-X//2
        p.append(t)
        H=(H-t)//X
    assert H==0 and p==p[::-1]
    g=[]
    for j in range((r+1)//2):
        g.append(p[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

def canonizer(n):
    if n==8:
        def canon(m):
            p=[tuple(sorted(m[i:i+2])) for i in (0,2,4,6)]
            a,b=sorted(p[:2])
            c,d=sorted(p[2:])
            return a+b+c+d
        return canon
    transforms=[]
    for i,j,h in permutations(range(1,8),3):
        if h!=i^j:
            transforms.append(itemgetter(*(s-1 for s in (i,j,i^j,h,h^i,h^j,h^i^j))))
    assert len(transforms)==168
    return lambda m:min(t(m) for t in transforms)

def setup(n,r):
    E=(1<<n)-1
    F=sorted((f for f in range(E+1) if all(
        rk(n,f|1<<i)>rk(n,f) for i in range(n) if not f>>i&1
    )),key=lambda f:(rk(n,f),f))
    s=rk(n,E)
    k=r-s
    d=(r-1)//2
    P=r-1
    q=[rk(n,f) for f in F]
    lev=[k+t for t in q]
    I=range(len(F))
    lo=[[j for j in I if F[j]&f==F[j]] for f in F]
    up=[[j for j in I if F[j]&f==f] for f in F]
    members=[tuple(i for i in range(n) if f>>i&1) for f in F]
    mu=[]
    for f in I:
        row={f:1}
        for g in lo[f][:-1]:
            for t,v in mu[g].items():
                row[t]=row.get(t,0)-v
        mu.append(row)
    K=[(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(r+1)]
    Z=[(-X)**i for i in range(r+1)]
    vb=[1]
    for j in range(1,r):
        vb.append(-sum(comb(j,i)*vb[i]*K[j-i] for i in range(j)))
    h=[0]*len(F)
    for f in reversed(I):
        h[f]=Z[s-q[f]]-sum(K[q[g]-q[f]]*h[g] for g in up[f][1:])
    W=[[0]*r for f in F]
    for f in I:
        for j in range(lev[f]):
            w=vb[j]*(Z[r-j]-sum(K[lev[g]-j]*h[g] for g in up[f]))
            for t,v in mu[f].items():
                W[t][j]+=v*w
    R=[]
    for f in I:
        R.append([h[f]*sum(comb(N,j)*vb[j]*K[lev[f]-j] for j in range(N+1))
                  for N in range(lev[f])] if F[f]!=E else [])
    if n==7 and r==7:
        m=(2,2,2,1,1,1,1)
        Ns=[sum(m[i] for i in inds) for inds in members]
        H=sum(w*comb(N,j) for row,N in zip(W,Ns) for j,w in enumerate(row))
        H+=sum(row[N] for row,N in zip(R,Ns) if N<len(row))
        assert gamma(H,r)==(84,7223,37050,11804)

    # Q = sigma * denominator^d * Gamma(-z) is to be positive.
    # Q(m) = sum_F [sum_j w_Fj binom(N_F,j) + R_F(N_F)].
    # In a translated orthant, polynomial Newton coefficients depend
    # only on support S and total difference order j.
    tests=[]
    zero=tuple(f.bit_count() for f in F)
    contain={S:tuple(f for f in I if F[f]&S==S) for S in range(E+1)}
    for index,(a,b) in enumerate(seps[r],1):
        eq=[(-1)**index*(-a)**j*b**(d-j) for j in range(d+1)]
        def Q(v):
            return sum(c*w for c,w in zip(gamma(v,r),eq))
        w=tuple(tuple(Q(v) for v in row) for row in W)
        corr=tuple(tuple(Q(v) for v in row) for row in R)
        def make_D(w):
            @lru_cache(None)
            def value(f,N,j):
                return sum(w[f][l]*comb(N,l-j) for l in range(j,r))
            return value
        diff=make_D(w)
        negative=[]
        for S in range(1,E+1):
            for j in range(S.bit_count(),r):
                if sum(diff(f,zero[f],j) for f in contain[S])<0:
                    negative.append((S,j))
        # Nonnegative anchor derivatives and all their higher mixed
        # derivatives stay nonnegative on integer translates.
        uncertain=[(contain[S],j) for S in range(1,E+1)
                   for j in range(S.bit_count(),r)
                   if any(S&T==S and l>=j+(T^S).bit_count() for T,l in negative)]
        bounds=[]
        for f,row in enumerate(corr):
            tab=[]
            for N,v in enumerate(row):
                later=row[N:]+(0,)
                lb=min(later) if F[f] else v
                slope=min([0]+[(u-v)//t for t,u in enumerate(later[1:],1)])
                tab.append((v,lb,slope))
            bounds.append(tab)
        tests.append((diff,uncertain,bounds))
    def check(m):
        Ns=[sum(m[i] for i in inds) for inds in members]
        if Ns[-1]<r:
            return False,None
        for test,(diff,uncertain,bounds) in enumerate(tests):
            val=sum(diff(f,N,0) for f,N in enumerate(Ns))
            cst=lb=val
            slopes=[0]*n
            for f,N in enumerate(Ns):
                if N<len(bounds[f]):
                    v,L,t=bounds[f][N]
                    cst+=v
                    lb+=L
                    for i in members[f]:
                        slopes[i]+=t
            if cst<=0:
                return False,("separator",seps[r][test],cst)
            if any(sum(diff(f,Ns[f],j) for f in group)<0 for group,j in uncertain):
                return False,None
            if lb<=0 and any(slopes[i]+sum(diff(f,Ns[f],1) for f in contain[1<<i])<0
                             for i in range(n)):
                return False,None
        return True,None
    return check,[len(u) for _,u,_ in tests]

start=monotonic()
for r in (7,9,11,13):
    for n in (7,8):
        clock=monotonic()
        canon=lru_cache(120000)(canonizer(n))
        check,tests=setup(n,r)
        layer={(1,)*n}
        sizes=[]
        for extra in range(31):
            bad=set()
            event=None
            for m in layer:
                ok,event=check(m)
                if event:
                    print("exact separator fails",n,r,m,event,flush=True)
                    break
                if not ok:
                    bad.add(m)
            sizes.append((len(layer),len(bad)))
            if event or not bad:
                break
            if monotonic()-clock>24 or len(bad)>3500:
                break
            nxt=set()
            for m in bad:
                for i in range(n):
                    t=canon(m[:i]+(m[i]+1,)+m[i+1:])
                    if t not in nxt and all(canon(t[:j]+(v-1,)+t[j+1:]) in bad
                                             for j,v in enumerate(t) if v>1):
                        nxt.add(t)
            layer=nxt
        print("base",n,"rank",r,"uncertain derivative counts",tests,
              "frontier (tested,uncertified) by extras",sizes,
              "seconds",round(monotonic()-clock,2),flush=True)
        canon.cache_clear()
print("elapsed",round(monotonic()-start,1))
```
