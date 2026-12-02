```python
import itertools as I
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
def edge(x,y): return (x,y) if x<y else (y,x)
def canon(w):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in w)
def norm(w,e,n):
    ds=[v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    b=min(map(canon,ds))
    best=None
    for v in ds:
        if canon(v)!=b: continue
        seen=list(dict.fromkeys(v))
        rest=sorted(set(range(n))-set(seen))
        for tail in I.permutations(rest):
            p={x:i for i,x in enumerate(seen+list(tail))}
            rec=tuple(sorted(edge(p[x],p[y]) for x,y in e))
            if best is None or rec<best: best=rec
    return b,best
def adj(e):
    a=[0]*8
    for x,y in e:
        a[x]|=1<<y; a[y]|=1<<x
    return tuple(a)
def coregen():
    layer={((0,1),((0,1),))}
    for n in range(2,8):
        layer={norm(w[:i]+(x,n)+w[i:],e+((x,n),),n+1)
               for w,e in layer for i,x in enumerate(w)}
    cores=set(layer)
    while layer:
        nxt=set()
        for w,e in layer:
            a=adj(e)
            D=sum(max(0,3-s.bit_count()) for s in a)
            for i in range(len(w)):
                v=w[i:]+w[:i]
                x,y,z=v[:3]
                if x!=z and not (a[x]>>z&1) and D-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    nxt.add(norm((x,)+v[2:],e+(edge(x,z),),8))
        layer=nxt-cores
        cores.update(layer)
    return sorted(cores)

def words(k,n):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(n,h+2)):
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)
def mask(xs):
    a=0
    for x in xs: a|=1<<x
    return a
@lru_cache(1024)
def patches(w,k):
    out=set()
    for i in range(len(w)):
        b=w[i:]+w[:i]+(w[i],)
        masks={}
        for x in range(len(b)):
            s=0
            for y in range(x,len(b)):
                if s>>b[y]&1: break
                s|=1<<b[y]; masks[x,y]=s
        for m in range(1,len(b)):
            if (m,len(b)-1) not in masks: continue
            def walk(x,prev):
                if len(prev)==k-1:
                    if (x,m) in masks: out.add(prev+(masks[x,m],))
                    return
                for y in range(x,m+1):
                    if (x,y) not in masks: break
                    walk(y,prev+(masks[x,y],))
            walk(0,())
    return sorted(out)

# First try a short sample only for positive witnesses. Every failed
# short test is retried using all 65,536 maps, in exactly the same order.
ids=np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits=[(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
pop=np.array([i.bit_count() for i in range(16)],np.uint8)
@lru_cache(None)
def internal(s):
    if not s: return np.zeros(65536,np.uint8)
    bit=s&-s
    return internal(s-bit)|bits[bit.bit_length()-1]
@lru_cache(None)
def test(s,ext,h):
    a=np.packbits(pop[internal(s)|ext]>=h,bitorder="little").tobytes()
    return int.from_bytes(a[:16],"little"),int.from_bytes(a,"little")
@lru_cache(None)
def tables(k):
    W=tuple(words(k,4)); idx={w:i for i,w in enumerate(W)}
    E=tuple(tuple(mask(c for j,c in enumerate(w) if y>>j&1) for y in range(1<<k)) for w in W)
    parts=[p for p in words(k,k) if not any(p[a]==p[c] and p[b]==p[d] and p[a]!=p[b]
                                  for a,b,c,d in I.combinations(range(k),4))]
    K=[]
    for w in W:
        splits=[]
        for delta in (1,2,3):
            typ=[min(c,c^delta) for c in w]
            opts=set()
            for p in parts:
                n=max(p)+1
                if len(set(zip(typ,p)))!=n: continue
                opts.add(mask(idx[canon(tuple(c^(delta if z>>b&1 else 0) for c,b in zip(w,p)))]
                              for z in range(1<<n)))
            small=[]
            for o in sorted(opts,key=int.bit_count):
                if not any(s&o==s for s in small): small.append(o)
            splits.append(small)
        K.append(splits)
    cyc=mask(i for i,w in enumerate(W) if k==1 or all(w[j-1]!=w[j] for j in range(k)))
    return W,E,K,cyc
@lru_cache(None)
def peel(k,S):
    K=tables(k)[2]; rounds=0
    while True:
        t=S
        for j,splits in enumerate(K):
            if S>>j&1 and any(not any(o&S==o for o in opts) for opts in splits):
                t^=1<<j
        if t==S: return S,rounds
        S=t; rounds+=1
def bad(a,t,k):
    E=tables(k)[1]
    tests=sorted(zip(a,t),key=lambda q:(q[0].bit_count()+q[1].bit_count(),q[0].bit_count()))
    S=0
    for j,row in enumerate(E):
        pairs=[]; small=-1
        for s,y in tests:
            ex=row[y]; h=min(3,s.bit_count()+y.bit_count())
            if s.bit_count()+ex.bit_count()<h:
                S|=1<<j
                break
            v=test(s,ex,h); pairs.append(v); small&=v[0]
        else:
            if not small:
                big=-1
                for u,v in pairs:
                    big&=v
                    if not big: break
                if not big: S|=1<<j
    return S
cores=coregen()
print("core records",len(cores),flush=True)
for k in (1,2,3,4):
    W,E,K,cyc=tables(k)
    total=Counter(); hist=Counter(); examples={}; represented=set()
    for ci,(w,e) in enumerate(cores):
        a=adj(e)
        for p in patches(w,k):
            t=tuple(sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8))
            if any(s.bit_count()+y.bit_count()<3 for s,y in zip(a,t)): continue
            represented.add(ci)
            b=bad(a,t,k); h,n=peel(k,b); g,m=peel(k,b&cyc)
            total["records"]+=1
            total["bad"]+=bool(b)
            total["raw fixed"]+=bool(h)
            total["cyclic bad"]+=bool(b&cyc)
            total["cyclic fixed"]+=bool(g)
            total["raw shrank"]+=b!=h
            total["cyclic shrank"]+=(b&cyc)!=g
            hist[g]+=1
            if g: examples.setdefault(g,(ci,w,e,p))
        if time.monotonic()-start>255:
            print("TIME CAP k, last completed core, partial counts",k,ci,total,hist,examples,flush=True)
            raise SystemExit
    print("k",k,"cores",len(represented),"counts",dict(total),"time",round(time.monotonic()-start,1),flush=True)
    for g,N in sorted(hist.items()):
        print("  cyclic fixed",["".join(map(str,w)) for i,w in enumerate(W) if g>>i&1],
              N,examples.get(g,""),flush=True)
    patches.cache_clear()
```
