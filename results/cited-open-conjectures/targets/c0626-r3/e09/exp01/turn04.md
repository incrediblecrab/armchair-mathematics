```python
from itertools import combinations, permutations, product
from functools import lru_cache, reduce
from collections import Counter
from operator import xor
from math import prod
import numpy as np
import struct, base64, zlib, time

start=time.monotonic()
I=tuple(range(8))
def elim(xs):
    d={}
    for x in xs:
        while x:
            k=x.bit_length()-1
            if k not in d:
                d[k]=x; break
            x^=d[k]
    return d
def null(d,n):
    def extend(x):
        for j,r in sorted(d.items()):
            if (r&x).bit_count()&1: x|=1<<j
        return x
    return [extend(1<<j) for j in range(n) if j not in d]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def lin(x,B):
    return reduce(xor,(B[i] for i in bits(x)),0)
W=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def wt(x): return W[x&255]+W[(x>>8)&255]+W[(x>>16)&255]
def anf(y,n):
    a=y.copy()
    for j in range(n):
        v=a.reshape(-1,2,1<<j); v[:,1,:]^=v[:,0,:]
    return a
def section(cols):
    piv={}; B=[]; ix=[]
    for i,c in enumerate(cols):
        b=1<<i
        while c:
            j=c.bit_length()-1
            if j not in piv:
                piv[j]=c,b; break
            r,s=piv[j]; c^=r; b^=s
        if not c: B.append(b); ix.append(i)
    assert ix[-1]==23
    x=np.zeros(1<<(len(B)-1),dtype=np.uint32)
    for j,b in enumerate(B[:-1]):
        k=1<<j; x[k:2*k]=x[:k]^b
    return B[:-1],ix,x
def coords(labels,x):
    F=(wt(x)&7)==4
    C=[(wt(x&sum(1<<i for i,a in enumerate(labels) if a>>j&1))&2)==0 for j in range(3)]
    return F,C
def rows(A):
    return (int.from_bytes(r.tobytes(),"little") for r in np.packbits(A,axis=1,bitorder="little"))
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def missing66():
    p=(1,1,1,1,5,5,5,5)
    labels=[i for i in I for _ in range(p[i])]
    free,inds,x=section([8|i for i in labels])
    F,C=coords(labels,x)
    omega=anf(F&C[0]&C[1]&C[2],19)
    R=np.flatnonzero(wt(np.arange(1<<19,dtype=np.uint32))==14)
    pairs=list(combinations(range(19),2))
    A=np.empty((len(R),171),dtype=np.uint8)
    for k,(i,j) in enumerate(pairs):
        b=(1<<i)|(1<<j); A[:,k]=((R&b)==b)&omega[R^b]
    Ms=[]
    for r in elim(rows(A)).values():
        M=[0]*19
        for k in bits(r):
            i,j=pairs[k]; M[i]|=1<<j; M[j]|=1<<i
        Ms.append(M)
    assert len(Ms)==115
    def lift(v): return sum(1<<inds[k] for k in bits(v))|((v.bit_count()&1)<<23)
    stab=[f for a,b,c in permutations(range(1,8),3) if a^b!=c for t in I
          for f in [tuple(t^(a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0) for x in I)]
          if tuple(p[i] for i in f)==p]
    aff=[tuple(((s&i).bit_count()^(s>>3))&1 for i in I) for s in range(16)]
    shift=[[sum(1<<(16*a+b) for a,b in product(range(16),repeat=2) if aff[a][i]+2*aff[b][i]==j)
            for j in range(4)] for i in I]
    def recolor(x,f): return sum(((x>>(4*f[i]))&15)<<(4*i) for i in range(4))
    @lru_cache(None)
    def opts(i,x):
        d={}
        for s in range(4):
            y=recolor(x,[j^s for j in range(4)]); d[y]=d.get(y,0)|shift[i][s]
        return sorted(d.items())
    @lru_cache(None)
    def norm(t):
        m=(1<<256)-1; out=[]
        for i,x in enumerate(t):
            for y,s in opts(i,x):
                if m&s: m&=s; out.append(y); break
        return tuple(out)
    G={I}; gs=[]
    for f in stab:
        if f in G: continue
        gs.append(f); todo=list(G)
        while todo:
            u=todo.pop()
            for g in gs:
                y=tuple(u[i] for i in g)
                if y not in G: G.add(y); todo.append(y)
    offs=[sum(p[:i]) for i in I]
    whole=[((1<<n)-1)<<b for n,b in zip(p,offs)]
    seen=set(); partial=set()
    for w in product(*(range(n+1) for n in p)):
        if sum(w)%2 or w in seen: continue
        for f in stab:
            q=tuple(w[i] for i in f)
            seen.update(tuple(n-k if t else k for n,k,t in zip(p,q,s)) for s in aff)
        um=sum(((1<<n)-1)<<b for n,b in zip(w,offs))
        U=sum(((um&b).bit_count()%2)<<j for j,b in enumerate(free))
        if not U: continue
        B=[lift(v) for v in null(elim(lin(U,M) for M in Ms),19)]
        cells=[(m&~um,m&um,(n-k)+16*k) for m,n,k in zip(whole,p,w)]
        joint=set(); v=0; u0=lift(U)
        for g in range(1,1<<len(B)):
            v^=B[(g&-g).bit_length()-1]
            if v!=u0: joint.add(tuple(c+255*(v&a).bit_count()+4080*(v&b).bit_count() for a,b,c in cells))
        partial.update(norm(t) for t in joint)
    classes=[]
    while partial:
        t=partial.pop(); todo=[t]; orb={t}
        while todo:
            t=todo.pop()
            im=[tuple(t[i] for i in f) for f in gs]
            im += [tuple(recolor(x,f) for x in t) for f in [(0,2,1,3),(0,1,3,2)]]
            for z in im:
                y=norm(z)
                if y not in orb: orb.add(y); todo.append(y)
        partial-=orb; classes.append(min(orb))
    assert len(classes)==66
    return sorted(classes)

big=missing66()
blob=base64.b85encode(zlib.compress(b''.join(struct.pack("<8H",*t) for t in big),9)).decode()
print("66 histograms <8H zlib b85:",blob,flush=True)
cases=[("11115555",h) for h in big]+[
 ("03343443",(0,3,3,4,3,64,1024,3)),
 ("11133555",(1,1,1,33,3,5,1280,1280)),
 ("11133555",(1,1,1,33,258,5,5,1280)),
 ("11133555",(1,1,1,33,258,1280,1280,1280)),
 ("11133555",(1,1,1,4368,3,80,1280,20480)),
 ("11153355",(1,1,1,5,18,528,80,80)),
 ("22333344",(2,2,3,3,3,3,64,1024)),
 ("33333333",(3,3,3,3,3,48,768,12288)),
 ("11151555",(1,1,1,5,1,5,5,545)),
 ("11151555",(1,1,1,5,1,80,1280,20480)),
 ("11151555",(1,1,1,80,1,80,1280,1280))]
n=17; mask=(1<<n)-1
deg=wt(np.arange(1<<n,dtype=np.uint32))
R=np.flatnonzero(deg==11)
def piece(h,i): return (h>>(n*i))&mask
def combo(h,s): return reduce(xor,(piece(h,i) for i in bits(s)),0)

def relax(h,B,S,C,seed):
    # A true identity must vanish on this sample. Nuisance columns span
    # every quadratic/cubic term in the undetermined high-digit parameters.
    y=np.random.default_rng(seed).choice(S,size=min(len(S),2304),replace=False)
    allbits=(1<<len(y))-1
    Y=[pack((y>>k)&1) for k in range(n)]
    @lru_cache(None)
    def val(b): return lin(b,Y)
    info=[]
    for s in range(1,8):
        dirs=[combo(b,s) for b in B]; span=list(elim(dirs).values())
        info.append((len(span),s,dirs,span))
    chosen=[]; used={0}
    for _,s,dirs,span in sorted(info):
        if s in used: continue
        chosen.append((s,dirs,span)); used|={z^s for z in used}
    assert len(chosen)==3
    c=[]; dirs=[]; spans=[]
    for s,bs,sp in chosen:
        const=allbits^val(combo(h,s))
        for j in bits(s): const^=pack(~C[j][y])
        c.append(const); dirs.append(list(map(val,bs))); spans.append(list(map(val,sp)))
    mon2=Y+[Y[i]&Y[j] for i,j in combinations(range(n),2)]
    def nuisance():
        for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
            if len(spans[i])*len(spans[j])>len(mon2):
                yield from (v&c[k] for v in mon2)
            else:
                yield from (u&v&c[k] for u in spans[i] for v in spans[j])
        if prod(map(len,spans))>833:
            yield from mon2
            yield from (Y[i]&Y[j]&Y[k] for i,j,k in combinations(range(n),3))
        else:
            yield from (u&v&w for u in spans[0] for v in spans[1] for w in spans[2])
    d=elim(nuisance()); tags={}; new=[]
    def rem(x,t):
        while x:
            k=x.bit_length()-1
            if k not in d: break
            x^=d[k]; t^=tags.get(k,0)
        return x,t
    for j in range(len(B)):
        x=(dirs[0][j]&c[1]&c[2])^(c[0]&dirs[1][j]&c[2])^(c[0]&c[1]&dirs[2][j])
        x,t=rem(x,1<<j)
        if x:
            k=x.bit_length()-1; d[k]=x; tags[k]=t
        else: new.append(lin(t,B))
    x,t=rem(c[0]&c[1]&c[2],0)
    if x: return None
    return h^lin(t,B),new

def certify(labels,ix,h):
    H=[0]*24
    for j in range(3):
        for k,i in enumerate(ix[:-1]): H[i]|=((h>>(n*j+k))&1)<<j
        a=sum((a>>j)&1 for a,t in labels)
        assert not a%2
        H[23]|=(((a//2)^sum((b>>j)&1 for b in H[:23]))&1)<<j
    S=[tuple(((a>>j)&1)+2*((b>>j)&1) for j in range(3))+(t&1,t>>1) for (a,t),b in zip(labels,H)]
    assert all(sum(g[j] for g in S)%m==0 for j,m in enumerate((4,4,4,2,2)))
    F=np.zeros((13,4,4,4,2,2),dtype=np.int64); F[(0,)*6]=1
    for i,g in enumerate(S[:-1]):
        for k in range(min(i+1,12),0,-1): F[k]+=np.roll(F[k-1],g,axis=(0,1,2,3,4))
    f=int(F[12,0,0,0,0,0]); assert f==0
    print("CANDIDATE",S[:-1],"appended",S[-1],"F(12,0)",f,flush=True)
def test(idx,ps,hist):
    labels=[(a,t) for a,b in enumerate(hist) for t in range(4) for _ in range((b>>(4*t))&15)]
    assert [sum(a==i for a,t in labels) for i in I]==list(map(int,ps))
    _,ix,x=section([8|a|(t<<4) for a,t in labels])
    F,C=coords([a for a,t in labels],x); S=np.flatnonzero(F).astype(np.uint32)
    base=anf(F&C[0]&C[1]&C[2],n)
    assert not base[deg>=12].any()
    A=np.empty((len(R),52),dtype=np.uint8); A[:,0]=base[R]
    for j in range(3):
        f=anf(F&C[(j+1)%3]&C[(j+2)%3],n)
        for k in range(n): A[:,1+n*j+k]=((R&(1<<k))!=0)&f[R^(1<<k)]
    d=elim(rows(A)); rank=len(d)-(0 in d)
    if 0 in d: return ("degree11",rank)
    ker=null(d,52)
    assert ker[0]&1 and not any(y&1 for y in ker[1:])
    h=ker[0]>>1; B=[v>>1 for v in ker[1:]]
    def hits(h,y):
        for j in range(3):
            y=y[C[j][y]^((wt(y&piece(h,j))&1)!=0)]
        return y
    dims=[len(B)]
    while True:
        t=hits(h,S)
        if not len(t):
            certify(labels,ix,h); return ("MISS",rank)
        forced=t
        for b in elim(piece(v,j) for v in B for j in range(3)).values():
            forced=forced[(wt(forced&b)&1)==0]
        if len(forced): return ("forced",rank,tuple(dims))
        if len(B)<=17:
            active=np.arange(1<<len(B),dtype=np.uint32); steps=0
            while len(active):
                g=int(active[0]); hh=h^lin(g,B); hit=hits(hh,S)
                if not len(hit):
                    certify(labels,ix,hh); return ("MISS",rank)
                y=int(hit[0]); keep=np.zeros(len(active),dtype=bool)
                for j in range(3):
                    r=sum(((piece(b,j)&y).bit_count()%2)<<k for k,b in enumerate(B))
                    keep|=(wt((active^g)&r)&1)!=0
                active=active[keep]; steps+=1
            return ("enumerated",rank,tuple(dims))
        result=relax(h,B,S,C,1009+idx+79*len(dims))
        if result is None: return ("inconsistent relaxation",rank,tuple(dims))
        hh,BB=result
        if len(BB)==len(B):
            dd=sorted((len(elim(combo(b,s) for b in B)),s) for s in range(1,8))
            print("OPEN",idx,ps,"hist",hist,"dims",dims,"high projections",dd,flush=True)
            return ("open",rank,tuple(dims),tuple(x for x,s in dd))
        h,B=hh,BB; dims.append(len(B))
summary=Counter()
for i,(ps,t) in enumerate(cases):
    summary[ps,test(i,ps,t)]+=1
print("outcomes / number of tag classes:")
for k,v in sorted(summary.items()): print(k,v)
print("elapsed",round(time.monotonic()-start,1))
```
