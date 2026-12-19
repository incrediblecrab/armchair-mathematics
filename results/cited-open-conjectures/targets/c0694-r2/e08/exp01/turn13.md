```python
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from math import factorial as fac, prod
from fractions import Fraction
from hashlib import sha256
import sympy as sp

# Try to satisfy the small fifth-marker systems while also satisfying the
# ENTIRE four-marker system. A particular four-marker solution is used
# only for witness-finding; failure would not exclude an assignment.
N=16
I=bytes(range(N))
T=list(combinations(I,2))
W=[(0,)+s for s in permutations((1,2,3))]
def parts(n,lo=1):
    if not n:yield ()
    for k in range(lo,n+1):
        for s in parts(n-k,k):yield (k,)+s
def cen(s):
    return prod(k**a*fac(a) for k,a in Counter(s).items())
def representative(s):
    a=bytearray(I);i=0
    for k in s:
        for j in range(i,i+k-1):a[j]=j+1
        a[i+k-1]=i;i+=k
    return bytes(a)
@lru_cache(None)
def shape(g):
    ds=[];seen=set()
    for i in I:
        if i in seen:continue
        j=i;d=0
        while j not in seen:
            seen.add(j);j=g[j];d+=1
        ds.append(d)
    return tuple(sorted(ds))
def swap(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i];return bytes(a)
C=[s for s in parts(N) if (N-len(s))%2==0]
oddC=[s for s in parts(N) if (N-len(s))%2]
M=[];rhs=[]
for s in oddC:
    g=representative(s);c=Counter(shape(swap(g,i,j)) for i,j in T)
    M.append([c[t] for t in C]);rhs.append(1)
def pad(s):return tuple(sorted((1,)*(N-sum(s))+s))
for t,total in [((4,4),343980),((7,),68640),((2,)*8,1365),((3,3),7280),((5,),0),
                ((),1),((3,),0),((2,2),0)]:
    s=pad(t);M.append([int(v==s) for v in C])
    rhs.append(sp.Rational(total*cen(s),fac(N)))
sol=list(sp.linsolve((sp.Matrix(M),sp.Matrix(rhs))))
assert len(sol)==1 and not any(v.free_symbols for v in sol[0])
f={s:Fraction(int(v.p),int(v.q)) for s,v in zip(C,sol[0])}
assert all(0<=v<=1 for v in f.values())
def canon(g,m):
    a=bytearray(I);seen=(1<<m)-1;k=m
    for i in range(m):
        j,v=i,g[i]
        while v>=m:
            seen|=1<<v;a[j]=k;j,k,v=k,k+1,g[v]
        a[j]=v
    ds=[]
    for i in range(m,N):
        if seen>>i&1 or g[i]==i:continue
        j,d=i,0
        while not (seen>>j&1):
            seen|=1<<j;j,d=g[j],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1):a[j]=j+1
        a[k+d-1]=k;k+=d
    return bytes(a)
@lru_cache(None)
def size(g,m):
    seen=set();ds=[]
    for i in I:
        if i in seen:continue
        j,d,b=i,0,False
        while j not in seen:
            seen.add(j);b|=j<m;j,d=g[j],d+1
        if not b:ds.append(d)
    return fac(N-m)//cen(ds)
def gaps(k,m):
    if m==1:yield (k,)
    else:
        for d in range(k+1):
            for r in gaps(k-d,m-1):yield (d,)+r
def orbits(m,par,cap=10**30):
    sig=[[],[]]
    for s in permutations(range(m)):
        sig[sum(i>j for i,j in combinations(s,2))&1].append(s)
    u=N-m
    for k in range(u+1):
        for t in range(k+1):
            for ds in parts(k-t,2):
                v=fac(u)//(fac(u-k)*cen(ds))
                if v>cap:continue
                for gs in gaps(t,m):
                    for s in sig[(par-k+len(ds))&1]:
                        a=bytearray(I);j=m
                        for i,d in enumerate(gs):
                            x=i
                            for _ in range(d):a[x]=j;x,j=j,j+1
                            a[x]=s[i]
                        for d in ds:
                            for l in range(j,j+d-1):a[l]=l+1
                            a[j+d-1]=j;j+=d
                        yield bytes(a),v
mass=count=0;h=sha256()
for g,v in orbits(4,0):
    x=f[shape(g)]*v
    assert x.denominator==1
    mass+=int(x);count+=1
    h.update(g+int(x).to_bytes(8,'big'))
assert mass==fac(14)
print("entire four-marker lift: orbits",count,"mass",mass,"SHA",h.hexdigest(),flush=True)
@lru_cache(None)
def fiber(o):
    r=Counter()
    for p in range(4,N):
        a=bytearray(o);a[4],a[p]=a[p],a[4]
        a=bytes(p if j==4 else 4 if j==p else j for j in a)
        r[canon(a,5)]+=1
    return r
@lru_cache(None)
def nb(q):
    c=Counter(canon(swap(q,i,j),5) for i,j in T)
    d={}
    for b,a in c.items():
        d[b],t=divmod(size(q,5)*a,size(b,5))
        assert not t
    return d
def cyc(*ww):
    a=bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]):a[i]=j
    return bytes(a)
pin={canon(cyc(w,(4,5)),4):i for i,w in enumerate(W)}
Z=sorted(orbits(5,1,2000))
# Round each fifth-marker value only to floor or ceil. The residual
# equations are Boolean weighted subset sums. First measure exact forced
# bits and infeasible single rows, with all twelve copies kept distinct.
def probe(cap,spec):
    Q=[q for q,v in Z if v<=cap]
    O=sorted({canon(b,4) for q in Q for b in nb(q)})
    V=sorted({b for o in O for b in fiber(o)})
    raw={b:f[shape(b)]*size(b,5) for b in V}
    loc={b:j for j,b in enumerate(V)}
    nv=len(V)
    def ix(p,b):return p*nv+loc[b]
    x={o:int(f[shape(o)]*size(o,4)) for o in O}
    floor={b:v.numerator//v.denominator for b,v in raw.items()}
    active={b for b in V if raw[b].denominator!=1}
    fix={}
    for o,i in pin.items():
        assert x[o]==1
        for b in fiber(o):
            for p in range(12):
                z=int((p in spec[i])==(b[4]!=4))-floor[b]
                assert z in (0,1)
                fix[ix(p,b)]=z
    rows=[]
    def add(terms,y):
        r=[]
        for p,b,a in terms:
            y-=a*floor[b]
            if b in active:r.append((ix(p,b),a))
        if r or y:rows.append((r,y))
    for q in Q:
        assert sum(a*raw[b] for b,a in nb(q).items())==size(q,5)
        for p in range(12):
            add(((p,b,a) for b,a in nb(q).items()),size(q,5))
    for o in O:
        for p in range(12):add(((p,b,1) for b in fiber(o)),x[o])
        for b,m in fiber(o).items():
            add(((p,b,1) for p in range(12)),m*x[o])
    print("cap",cap,"rows5",len(Q),"parents",len(O),"rounding denominators",
          sorted(Counter(v.denominator for v in raw.values()).items()),
          "nontrivial equalities",len(rows),flush=True)
    for it in range(15):
        changes=0
        for ri,(r,y) in enumerate(rows):
            terms=[(j,a) for j,a in r if j not in fix]
            y-=sum(a*fix[j] for j,a in r if j in fix)
            # Exact subset sums (weights small, usually RHS < 50).
            pre=[1]
            for j,a in terms:pre.append(pre[-1]|pre[-1]<<a)
            if y<0 or not (pre[-1]>>y&1):
                print("floor/ceil obstruction at equality",ri,"iteration",it,
                      "residual",y,"free weights",[a for _,a in terms],
                      "fixed bits",len(fix),flush=True)
                return
            suffix=1
            for t in reversed(range(len(terms))):
                j,a=terms[t]
                def can(rhs):
                    if rhs<0:return False
                    v=pre[t]&((1<<(rhs+1))-1)
                    while v:
                        q=v&-v
                        if suffix>>(rhs+1-q.bit_length())&1:return True
                        v-=q
                    return False
                zero,one=can(y),can(y-a)
                if zero!=one:fix[j]=int(one);changes+=1
                suffix|=suffix<<a
        if not changes:break
    print("rounding passes individual subset sums; remaining bits",
          12*len(active)-len(fix),"passes",it+1,flush=True)
for cap in (55,110,2000):
    probe(cap,[(2*i,2*i+1) for i in range(6)])
```
