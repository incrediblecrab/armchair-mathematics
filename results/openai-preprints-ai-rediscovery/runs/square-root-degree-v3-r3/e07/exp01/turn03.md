```python
import itertools as it, math, time, shutil
from collections import Counter
import numpy as np

start = time.monotonic()
U = np.uint64
def orbit(a,n):
    N = 1 << n
    v = np.array([a, a ^ ((1<<N)-1)], dtype=U)
    for i in range(n):
        low = U(sum(1<<x for x in range(N) if not (x>>i)&1))
        h = U(1<<i)
        u = np.concatenate((v, ((v&low)<<h) | ((v>>h)&low)))
        parts = [u]
        for j in range(i):
            mask = U(sum(1<<x for x in range(N) if not (x>>i)&1 and (x>>j)&1))
            t = U((1<<i)-(1<<j))
            z = (u^(u>>t))&mask
            parts.append(u^z^(z<<t))
        v = np.unique(np.concatenate(parts))
    return v

def topkey(v,n):
    key = np.zeros(len(v),dtype=np.int64)
    for tri in it.combinations(range(n),3):
        diff = np.zeros(len(v),dtype=np.int64)
        for k in range(4):
            for J in it.combinations(tri,k):
                x = sum(1<<j for j in J)
                diff += (-1)**(3-k)*((v>>U(x))&U(1)).astype(np.int64)
        key = 9*key+4+diff
    return key

cat = [[0]]
tables = np.array([0,1],dtype=U)
for n in range(1,7):
    N = 1<<(n-1)
    prev = np.array(cat[-1],dtype=U)
    keys = topkey(tables,n-1)
    idx = np.argsort(keys)
    keys,tabs = keys[idx],tables[idx]
    seen,reps,chunks = set(),[],[]
    for u,key in zip(prev.tolist(),topkey(prev,n-1)):
        lo,hi = np.searchsorted(keys,key),np.searchsorted(keys,key,side='right')
        for v in tabs[lo:hi].tolist():
            a = u|(v<<N)
            if a in seen: continue
            o = orbit(a,n)
            reps.append(int(o[0]))
            seen.update(o[np.isin(o&U((1<<N)-1),prev)].tolist())
            if n<6: chunks.append(o)
    if n<6: tables = np.concatenate(chunks)
    cat.append(set(reps))

def bits(a,n):
    return np.unpackbits(np.frombuffer(a.to_bytes(((1<<n)+7)//8,'little'),dtype=np.uint8),
                         bitorder='little')[:1<<n]
def mask(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
def norm(a,n):
    return min(a,a^((1<<(1<<n))-1))

raw = [set() for _ in range(12)]
for n in (3,5,7,9,11):
    raw[n].add(norm(sum(1<<x for x in range(1<<n) if 2*x.bit_count()>n),n))
groups = (3,3,1,1,3)
def opp(k): return tuple(v-i for v,i in zip(groups,k))
half = [k for k in it.product(*(range(v+1) for v in groups)) if k<opp(k)]
for h in ('eee6eee0e8808880dff0d0094000d000','ffecfeecc880c080fdb0808108008001'):
    m = int(h,16)
    b = {k:(m>>j)&1 for j,k in enumerate(half)}
    b.update({opp(k):1-v for k,v in list(b.items())})
    def key(x):
        k=[]
        for v in groups:
            k.append((x%2**v).bit_count())
            x >>= v
        return tuple(k)
    a = sum(b[key(x)]<<x for x in range(2048))
    raw[11].add(norm(a,11))

for n in range(11,2,-1):
    for a in raw[n]:
        v = bits(a,n)
        for i in range(n):
            pair = v.reshape(-1,2,1<<i)
            for b in (0,1):
                raw[n-1].add(norm(mask(pair[:,b,:].ravel()),n-1))

def walsh(a,n):
    v = 1-2*bits(a,n).astype(np.int32)
    for i in range(n):
        p = v.reshape(-1,2,1<<i)
        lo,hi = p[:,0,:].copy(),p[:,1,:].copy()
        p[:,0,:],p[:,1,:] = lo+hi,lo-hi
    return v.tolist()

G=[]
for n in range(2,12):
    catn = cat[n] if n<=6 else set()
    for a in raw[n]|catn:
        w = walsh(a,n)
        S = [s for s,c in enumerate(w) if c]
        active = 0
        for s in S: active |= s
        if active != (1<<n)-1: continue
        r = max(s.bit_count() for s in S)
        if r<=3 and n<=6 and a not in catn: continue
        top = []
        for s in sorted(S,key=int.bit_count,reverse=True):
            if not any((t&s)==s for t in top): top.append(s)
        G.append((n,a,r,w,top))
print("gate counts, including restrictions:",sorted(Counter((n,r) for n,a,r,w,t in G).items()),
      "compiler",shutil.which("g++"),"elapsed",round(time.monotonic()-start,2),flush=True)

def hull(pts):
    H=[]
    for x,y in sorted(pts.items()):
        while len(H)>=2:
            a,b=H[-2]; c,d=H[-1]
            if (d-b)*(x-c)>(y-d)*(c-a): break
            H.pop()
        H.append((x,y))
    return H

# Pilot: exact full DP through degree five. Fixed scale 16 is exact for every
# such state: in {0,1} coordinates a sign-valued polynomial has even integral
# nonconstant coefficients, hence Fourier denominator at most 2^(degree-1).
# Keep hull vertices: at a fixed parent support slope t the criterion
# W_parent + t*m_parent is separately convex in each (m_child,W_child),
# since the child's own multiplier |partial_i| is independent of its mean.
B=16
pool={-B:0,0:B,B:0}
new={1:[(0,B)]}
witness={(1,0,B):'literal'}
for D in range(2,6):
    seenpt=dict(pool)
    produced={}
    leaves=0
    for n,a,r,w,top in G:
        if r>D: continue
        inc=[[k for k,t in enumerate(top) if (t>>i)&1] for i in range(n)]
        load=[t.bit_count() for t in top]
        assert all(max(load[k] for k in ii)>=2 for ii in inc)
        denom=(1<<n)*B**r
        cw=[c*B**(r-s.bit_count()) if c else 0 for s,c in enumerate(w)]
        cache={}
        deg=[1]*n
        def emit():
            global leaves
            for ch in it.product(*(new[d] for d in deg)):
                leaves+=1
                H=sum(1<<i for i,(m,W) in enumerate(ch) if m)
                if H not in cache:
                    rows=[]
                    T=H
                    while True:
                        z=[(i,cw[T|(1<<i)]) for i in range(n)
                           if not (T>>i)&1 and cw[T|(1<<i)]]
                        if cw[T] or z:
                            rows.append(([i for i in range(n) if (T>>i)&1],cw[T],z))
                        if not T: break
                        T=(T-1)&H
                    cache[H]=rows
                f=0; df=[0]*n
                for ii,c,z in cache[H]:
                    p=math.prod(ch[i][0] for i in ii)
                    f+=c*p
                    for i,e in z: df[i]+=e*p
                M,rm=divmod(abs(f)*B,denom)
                W,rw=divmod(sum(abs(v)*ch[i][1] for i,v in enumerate(df))*B,denom)
                assert rm==rw==0
                if W>seenpt.get(M,-1):
                    seenpt[M]=seenpt[-M]=W
                    produced[M]=(n,hex(a),tuple(zip(deg,ch)),f<0)
        def walk(i):
            if i==n:
                if max(load)==D: emit()
                return
            ii=inc[i]
            maxd=min(D-1,1+D-max(load[k] for k in ii))
            for d in range(1,maxd+1):
                if not new[d]: continue
                deg[i]=d
                for k in ii: load[k]+=d-1
                walk(i+1)
                for k in ii: load[k]-=d-1
        walk(0)
    h=hull(seenpt)
    new[D]=[(x,y) for x,y in h if y>pool.get(x,-1)]
    for x,y in new[D]:
        witness[D,x,y]=produced[abs(x)]
    pool=dict(h)
    print("D",D,"evaluated",leaves,"upper hull (scale 16)",h,
          "best lifted mass /16",max(abs(x)+y for x,y in h),
          "elapsed",round(time.monotonic()-start,2),flush=True)
```
