```python
from pathlib import Path

core = r'''
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from math import factorial as fac, prod

N = 16
I = bytes(range(N))
T = tuple(combinations(range(N),2))
W = [(0,)+s for s in permutations((1,2,3))]
def cyc(*words):
    a = bytearray(I)
    for w in words:
        for i,j in zip(w,w[1:]+w[:1]):
            a[i] = j
    return bytes(a)

def canon(g,m):
    h = bytearray(I)
    seen = (1<<m)-1
    k = m
    for i in range(m):
        j,v = i,g[i]
        while v>=m:
            seen |= 1<<v
            h[j] = k
            j,k,v = k,k+1,g[v]
        h[j] = v
    ds = []
    for i in range(m,N):
        if seen>>i&1 or g[i]==i: continue
        v,d = i,0
        while not (seen>>v&1):
            seen |= 1<<v
            v,d = g[v],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1): h[j]=j+1
        h[k+d-1]=k
        k+=d
    return bytes(h)

@lru_cache(None)
def size(g,m):
    seen = 0
    ds = Counter()
    for i in range(N):
        if seen>>i&1: continue
        v,d,mark = i,0,False
        while not (seen>>v&1):
            seen |= 1<<v
            mark |= v<m
            v,d = g[v],d+1
        if not mark: ds[d]+=1
    return fac(N-m)//prod(d**a*fac(a) for d,a in ds.items())

def parts(k,lo=2):
    if k==0: yield ()
    for i in range(lo,k+1):
        for t in parts(k-i,i): yield (i,)+t

def gaps(k,m):
    if m==1: yield (k,)
    else:
        for i in range(k+1):
            for t in gaps(k-i,m-1): yield (i,)+t

def small_odd(m,cap):
    sig = [[],[]]
    for s in permutations(range(m)):
        sig[sum(s[i]>s[j] for i,j in combinations(range(m),2))%2].append(s)
    u = N-m
    for k in range(u+1):
        for r in range(k+1):
            for ls in parts(k-r):
                z = fac(u-k)*prod(d**a*fac(a) for d,a in Counter(ls).items())
                if fac(u)//z>cap: continue
                for ds in gaps(r,m):
                    for s in sig[(1-k+len(ls))%2]:
                        h = bytearray(I)
                        v = m
                        for i,d in enumerate(ds):
                            j = i
                            for _ in range(d):
                                h[j]=v
                                j,v=v,v+1
                            h[j]=s[i]
                        for d in ls:
                            for j in range(v,v+d-1): h[j]=j+1
                            h[v+d-1]=v
                            v+=d
                        yield bytes(h)

@lru_cache(None)
def fiber(o):
    f = Counter()
    for p in range(4,N):
        h = bytearray(o)
        h[4],h[p]=h[p],h[4]
        h=bytes(p if v==4 else 4 if v==p else v for v in h)
        f[canon(h,5)]+=1
    bs = sorted(f,key=lambda b:(b[4]!=4,b))
    assert bs[0][4]==4
    for b in bs:
        assert canon(b,4)==o and 12*size(b,5)==f[b]*size(o,4)
    return tuple((b,f[b]) for b in bs)

pin = {}
for i,w in enumerate(W):
    for k in range(5):
        h = cyc(w,(4,5)) if k==4 else cyc(w[:k+1]+(4,)+w[k+1:])
        pin[canon(h,4)] = 5*i+k
assert len(pin)==30

def tag(o):
    if o==I: return -3
    if sum(i!=v for i,v in enumerate(o)) in (3,4): return -2
    return pin.get(o,-1)

def neighbors(g,m):
    h = bytearray(g)
    d = Counter()
    for i,j in T:
        h[i],h[j]=h[j],h[i]
        d[canon(h,m)]+=1
        h[i],h[j]=h[j],h[i]
    out={}
    for b,n in d.items():
        a,t=divmod(n*size(g,m),size(b,m))
        assert not t
        out[b]=a
    return out

def build(cap):
    Q5 = list(small_odd(5,cap))
    parent = {q:canon(q,4) for q in Q5}
    Q = sorted(set(small_odd(4,cap)) | set(parent.values()))
    R = {q:neighbors(q,4) for q in Q}
    O = sorted({o for r in R.values() for o in r})
    owner = {b:(o,j,h) for o in O for j,(b,h) in enumerate(fiber(o))}
    HD = {}
    for q in Q5:
        h,d = {},Counter()
        for b,a in neighbors(q,5).items():
            o,j,_ = owner[b]
            if j: d[b]+=a
            else:
                h[o]=a
                for c,mult in fiber(o)[1:]: d[c]-=a
        d={b:a for b,a in d.items() if a}
        # Twelve marker equations summed after imposing the double counts
        # must give precisely the parent row times the odd marker multiplicity.
        check = Counter({o:12*a for o,a in h.items()})
        for b,a in d.items():
            o,j,mult=owner[b]
            check[o]+=a*mult
        m_q = dict(fiber(parent[q]))[q]
        assert {o:v for o,v in check.items() if v} == {
            o:m_q*v for o,v in R[parent[q]].items()}
        HD[q]=(h,d)
    return Q5,parent,R,O,owner,HD

def insert(x,piv,offset):
    while x.bit_length()>offset:
        k=x.bit_length()-1
        if k not in piv:
            piv[k]=x
            return None
        x ^= piv[k]
    return x

def mod2(data,cap):
    Q5,parent,R,O,owner,HD=data
    use5=[q for q in Q5 if size(q,5)<=cap]
    use4={q for q in R if size(q,4)<=cap} | {parent[q] for q in use5}
    ix={o:61+i for i,o in enumerate(o for o in O if tag(o)==-1)}
    off=61+len(ix)
    iz={b:off+i for i,b in enumerate(sorted({
        b for q in use5 for b in HD[q][1] if tag(owner[b][0])==-1}))}
    px,pz,absolute,contrast={},{},{},{}
    def common(h,rhs):
        x=(rhs&1)<<60
        for o,a in h.items():
            if not (a&1): continue
            t=tag(o)
            if t==-3: x ^= 1<<60
            if t==-1: x ^= 1<<ix[o]
            if t>=0: x ^= 1<<t
        return x
    def add_common(x):
        v=insert(x,px,61)
        if v is not None: insert(v,absolute,0)
    for q in sorted(use4):
        add_common(common(R[q],size(q,4)))
    for q in use5:
        h,d=HD[q]
        x=common(h,size(q,5))
        for b,a in d.items():
            if not (a&1): continue
            o,j,m=owner[b]
            t=tag(o)
            if t==-1: x ^= 1<<iz[b]
            if t>=0:
                assert len(fiber(o))==2 and j==1
                x ^= 1<<(30+t)
        v=insert(x,pz,off)
        if v is None: continue
        # The same common totals occur in every projection. Subtracting
        # two markers cancels those totals but not the marker bits.
        insert((v>>30)&((1<<30)-1),contrast,0)
        add_common(v)
    return (len(use4),len(use5),len(px),len(pz),
            sorted(absolute.values()),sorted(contrast.values()))

def accepts2(s,ms,A,C):
    return (all(not (a & (s | ms[0]<<30 | 1<<60)).bit_count()%2 for a in A)
            and all(not (c & (m^ms[0])).bit_count()%2 for m in ms for c in C))
'''
Path("m16six_v3.py").write_text(core)
exec(compile(core,"m16six_v3.py","exec"))
data=build(2000)
Q5,parent,R,O,owner,HD=data
assert sum(size(q,4)<=2000 for q in R)==504 and len(Q5)==3900
print("checked integer double-count row identities:",len(HD),
      "four odd parents:",len(R),"four even orbits:",len(O),
      "five even suborbits:",len(owner),flush=True)
for cap in (1,11,55,110,330,990,2000):
    n4,n5,rx,rz,A,C=mod2(data,cap)
    print("GF2 cap/rows4/rows5/rankCommon/rankMarker:",cap,n4,n5,rx,rz,
          "absolute:",list(map(hex,A)),"contrast:",list(map(hex,C)),flush=True)
    for typ in ("disjoint edges","distinct singletons"):
        k=4 if typ=="disjoint edges" else 0
        s=sum(1<<(5*i+k) for i in range(6))
        ms=[0]*12
        for i in range(6):
            for p in ((2*i,2*i+1) if k==4 else (i,)):
                ms[p]|=1<<(5*i+k)
        print(typ,accepts2(s,ms,A,C),flush=True)
```
