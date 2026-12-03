```python
from itertools import combinations as C, combinations_with_replacement as CR
from functools import lru_cache
from collections import Counter
from math import gcd
from random import Random

def parts(n,k,lo=1):
    if not k:
        if not n: yield ()
    else:
        for i in range(lo,n//k+1):
            for p in parts(n-i,k-1,i): yield (i,)+p

def roots(e):
    for c,o in [(0,1)]+[(c,o) for o in range(3,e+1) for c in range(1,e//o+1)]:
        for p in parts(9-c*o,9-e):
            if c and max(p)>o: continue
            L=(o,)*c+p
            X=[]
            for j,l in enumerate(L):
                for i in range(l):
                    v=[0]*(len(L)-1+int(not c))
                    if not c: v[0]=i
                    if j: v[j-1+int(not c)]=1
                    X.append(tuple(v)+(i%o,))
            yield o,tuple(X)

def det(A):
    if not A: return 1
    if len(A)==1: return A[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,x in enumerate(A[0]) if x)

@lru_cache(maxsize=8192)
def wedges(V):
    d=len(V[0])
    W={I:det([V[i] for i in I]) for I in C(range(9),d)}
    g=gcd(*W.values())
    if next(x for x in W.values() if x)<0: g=-g
    W={I:v//g for I,v in W.items()}
    J=[[(i,(-1)**k*W[T[:k]+T[k+1:]]) for k,i in enumerate(T)]
       for T in C(range(9),d+1)]
    return tuple(W.values()),J

def key(m,X):
    if len(X[0])==1: return (m,X)
    W,J=wedges(tuple(r[:-1] for r in X))
    T=tuple(sum(a*X[i][-1] for i,a in row)%m for row in J)
    g=gcd(m,*T)
    return W,m//g,tuple(t//g for t in T)

def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    g,x,y=eg(b,a%b)
    return g,y,x-a//b*y

def cut(m,X,h):
    v=h[:-1]; d=len(v)
    U=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    a=v[0]
    if a<0: a=-a; U[0]=tuple(-x for x in U[0])
    for j in range(1,d):
        b=v[j]
        if b:
            g,s,t=eg(a,b); u,w=U[0],U[j]
            U[0]=tuple(s*x+t*y for x,y in zip(u,w))
            U[j]=tuple((-b//g)*x+(a//g)*y for x,y in zip(u,w)); a=g
    M=m*a
    R=[tuple(sum(x*y for x,y in zip(col,r)) for col in U) for r in X]
    for j in range(a):
        T=tuple((q[0]*(j*m-h[-1])+r[-1]*a)%M for q,r in zip(R,X))
        g=gcd(M,*T)
        yield M//g,tuple(q[1:]+(t//g,) for q,t in zip(R,T))

def diff(m,a,b):
    return tuple(x-y for x,y in zip(a[:-1],b[:-1]))+((a[-1]-b[-1])%m,)

def walls(m,X,k):
    S=set()
    for I in CR(range(9),k):
        a=tuple(map(sum,zip(*(X[i] for i in I))))
        S.add(a[:-1]+(a[-1]%m,))
    return {diff(m,b,a) for a,b in C(sorted(S),2) if a[:-1]!=b[:-1]}

def subbits(a):
    s=a; v=1
    while s:
        v|=1<<s; s=(s-1)&a
    return v

SB=tuple(map(subbits,range(512)))
SM=1+sum(1<<(1<<i) for i in range(9))
BIG=SB[-1]^SM

@lru_cache(maxsize=16384)
def levels(M):
    E=[SB[-1]]+[0]*9
    for v in M:
        b=SB[v]&BIG; j=1
        while b:
            prev=E[j]; E[j]|=b; b&=prev; j+=1
    return tuple(v|SM for v in E)

def passes(m,X):
    ds=[[diff(m,a,b) for b in X] for a in X]
    R={}
    for i,row in enumerate(ds):
        for j,h in enumerate(row):
            if i!=j: R[h]=R.get(h,0)|(1<<i)
    E=levels(tuple(sorted(v for v in R.values() if v.bit_count()>=2)))
    for k in range(2,10):
        count=E[k-1].bit_count()
        if k*count-4*(k-1)<513: continue
        exact=E[k-1]&BIG&~(E[k] if k<9 else 0)
        tried=set()
        while exact:
            u=exact&-exact; exact-=u; a=u.bit_length()-1
            if k*count-(k-1)*(1<<a.bit_count())<513: continue
            i=(a&-a).bit_length()-1
            J=tuple(j for j in range(9) if i==j or R[ds[i][j]]&a==a)
            assert len(J)==k
            if J in tried: continue
            tried.add(J); z=0
            for l,j in enumerate(J):
                fresh=E[k-1]
                for b in J[:l]: fresh &= ~SB[R[ds[j][b]]]
                z+=fresh.bit_count()
            if z>=513: return True
    return False

def models_on_line(m,X):
    Q=walls(m,X,3); K=1+max(a for a,b in Q)
    fractions={(1,m*K)}
    for a,b in Q:
        for j in range(a):
            N=m*a; z=(j*m-b)%N; g=gcd(N,z)
            fractions.add((z//g,N//g))
    for z,q in fractions:
        N=m*q//gcd(m,q)
        Y=tuple(sorted((a*z*(N//q)+b*(N//m))%N for a,b in X))
        if len(set(Y))==9:
            g=gcd(N,*Y)
            yield N//g,tuple(y//g for y in Y)

raw=set()
tot=Counter()
for root in roots(7):
    seen=set()
    def walk(m,X):
        if len(set(X))!=9: return
        obj=key(m,X)
        if obj in seen: return
        seen.add(obj)
        d=len(X[0])-1
        tot[d,"all"]+=1
        if passes(m,X):
            tot[d,"passed"]+=1
            if d==0: raw.add((m,tuple(sorted(v[0] for v in X))))
            elif d==1: raw.update(models_on_line(m,X))
            else: raise AssertionError(("unexpected passing higher flat",m,X))
        if d:
            for h in walls(m,X,2):
                for child in cut(m,X,h): walk(*child)
    walk(*root)
print("Seven-edge two-sum strata:",sorted(tot.items()),"raw models:",len(raw),flush=True)

# Cache affine images only at the tested moduli; normalize translations at a point.
orbits={}
models=[]
for n,D in sorted(raw):
    memo=orbits.setdefault(n,set())
    if D in memo: continue
    orbit={tuple(sorted(a*(x-t)%n for x in D))
           for a in range(1,n) if gcd(n,a)==1 for t in D}
    memo.update(orbit)
    models.append((n,min(orbit)))

def pools(n,D):
    blocks=[tuple((x-b)%n for x in D) for b in D]
    sites=sorted(set().union(*blocks))
    ps={x:sum(1<<((x-b)%n) for b in D) for x in sites}
    holes={}
    for block in blocks:
        table=[(0,(1<<n)-1)]
        for x in block:
            table += [(h|(1<<x),q&ps[x]) for h,q in table]
        holes.update(table)
    w=Counter(holes.values())
    anchors={p for h,p in holes.items() if h&1 and h.bit_count()>=2 and p.bit_count()>=2}
    items=[]; by={}; start=0
    for p,v in w.items():
        b=((1<<v)-1)<<start; start+=v
        items.append((p,b))
        s=p
        while s:
            j=s&-s; s-=j; by[j]=by.get(j,0)|b
    def neighbors(p):
        s=p; v=0
        while s:
            j=s&-s; s-=j; v|=by[j]
        return v
    elig={k:sum(b for p,b in items if p.bit_count()>=k)
          for k in {a.bit_count() for a in anchors}}
    P={elig[a.bit_count()]&neighbors(a) for a in anchors}
    P={pool for pool in P if pool.bit_count()>=513}
    if not P: return 0,[]
    graph=[(b,neighbors(p)) for p,b in items if p.bit_count()>=2]
    hard=[]
    for pool in P:
        while pool.bit_count()>=513:
            new=sum(b for b,adj in graph if b&pool and (pool&adj).bit_count()>=513)
            if new==pool:
                hard.append(new.bit_count()); break
            pool=new
    return len(P),hard

# For a stubborn finite representative try a rank-nine coloring. With one
# column missing, a rank-eight span is a hyperplane, giving one parity
# equation for the replacement. Use exact integer ranks throughout.
rng=Random(5137)
def certificate(n,D):
    blocks=[tuple((x+t)%n for x in D) for t in range(n)]
    if n>65: return None
    free=sorted(set(range(n))-set(D))
    affected={x:[tuple(y for y in b if y!=x) for b in blocks if x in b] for x in free}
    def basis(values):
        piv=[0]*9
        for v in values:
            while v:
                i=v.bit_length()-1
                if piv[i]: v^=piv[i]
                else: piv[i]=v; break
        return piv
    def verify(cols):
        return all(all(basis(cols[y] for y in b)) for b in blocks)
    for restart in range(12):
        cols=[rng.randrange(1,512) for _ in range(n)]
        for j,x in enumerate(D): cols[x]=1<<j
        for sweep in range(18):
            rng.shuffle(free)
            for x in free:
                masks=[]
                for b in affected[x]:
                    v=basis(cols[y] for y in b)
                    if v.count(0)!=1: continue
                    a=1<<v.index(0)
                    for i,p in enumerate(v):
                        if p and (p&a).bit_count()%2: a|=1<<i
                    assert all((p&a).bit_count()%2==0 for p in v)
                    masks.append(a)
                if masks:
                    cheap=[]; best=-1
                    for y in range(1,512):
                        s=sum((a&y).bit_count()%2 for a in masks)
                        if s>best: cheap=[y]; best=s
                        elif s==best: cheap.append(y)
                    cols[x]=rng.choice(cheap)
            if verify(cols): return tuple(cols)
    return None

stats=Counter(); hard=[]
print("Affine representatives to test:",len(models),flush=True)
for n,D in models:
    c,h=pools(n,D)
    stats["models"]+=1; stats["anchor pools"]+=c
    stats["cores"]+=len(h)
    if h:
        cert=certificate(n,D)
        if cert: stats["XOR models"]+=1
        else: hard.append((n,D,len(h),max(h)))
        print("core model (n,D,pool count,max core,XOR):",n,D,len(h),max(h),cert,flush=True)
print("Seven-edge results:",dict(stats),"unresolved, not witnesses:",hard)
```
