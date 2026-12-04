```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import time, numpy as np

@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if i==0 else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for L in disks(j+1,h):
                l=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in L)
                for R in disks(b-j,i-h):
                    r=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in R)
                    out.append(((0,j,b-1),)+l+r)
    if i:
        out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1)
                   if not any(0 in f and b-1 in f for f in D))
    return tuple(out)

def norm(s):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in s)

def traces(k):
    T=[(0,)]
    for _ in range(k-1):
        T=[t+(c,) for t in T for c in range(min(3,max(t)+1)+1) if c!=t[-1]]
    return T

@lru_cache(None)
def parts(g):
    runs=[]
    for j,c in enumerate(g):
        if not j or c!=g[j-1]: runs.append([])
        runs[-1].append(j)
    m=len(runs); Q=list(combinations(range(m),4))
    def nc(p): return not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in Q)
    pp=[()]
    for j in range(m):
        pp=[p+(z,) for p in pp for z in range(max(p,default=-1)+2)
            if z not in p or g[runs[p.index(z)][0]]==g[runs[j][0]]]
    out=[]
    for p in pp:
        if not nc(p): continue
        r=range(max(p)+1)
        if any(g[runs[p.index(a)][0]]==g[runs[p.index(b)][0]]
               and nc(tuple(a if z==b else z for z in p)) for a,b in combinations(r,2)): continue
        out.append([tuple(v for j,R in enumerate(runs) if p[j]==z for v in R) for z in r])
    return out

class Kempe:
    def __init__(self,k):
        self.T=T=traces(k); idx={t:j for j,t in enumerate(T)}
        self.full=(1<<len(T))-1
        self.rules=[]
        for t in T:
            row=[]
            for d in (1,2,3):
                opts=set()
                for B in parts(tuple(int(c not in (0,d)) for c in t)):
                    ss=[t]
                    for U in B:
                        ss += [tuple(c^d if j in U else c for j,c in enumerate(s)) for s in ss]
                    opts.add(sum(1<<j for j in {idx[norm(s)] for s in ss}))
                row.append(tuple(opts))
            self.rules.append(row)
        self.memo={0:0}
    def prune(self,r):
        hist=[]
        while r not in self.memo:
            hist.append(r); h=0; bits=r
            while bits:
                x=bits&-bits; bits-=x
                if all(any(s&r==s for s in opt) for opt in self.rules[x.bit_length()-1]): h|=x
            if h==r: break
            r=h
        h=self.memo.get(r,r)
        for q in hist: self.memo[q]=h
        return h

def pack(v): return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

class U:
    def __init__(self,K,k,e):
        self.K=K; self.k=k; self.e=e
        t=np.array(K.T); h=self.h=4**e; n=len(t)*h
        self.one=(1<<n)-1; self.nb=(n+7)//8
        self.C=[]
        for v in range(k+e):
            x=np.repeat(t[:,v],h) if v<k else np.tile(np.arange(h)//4**(v-k)%4,len(t))
            self.C.append(tuple(pack(x==j) for j in range(4)))
        self.tri=lru_cache(None)(self.tri); self.good=lru_cache(None)(self.good)
        self.eq=lru_cache(None)(self.eq)
    def eq(self,u,v):
        return sum(x&y for x,y in zip(self.C[u],self.C[v]))
    def tri(self,f):
        a,b,c=f
        return self.one^(self.eq(a,b)|self.eq(a,c)|self.eq(b,c))
    def good(self,vs):
        if len(vs)<=1: return self.one
        if len(vs)==2: return self.one^self.eq(*vs)
        g=0
        for f in combinations(vs,3): g|=self.tri(f)
        return g
    def proj(self,w):
        if not w or self.h==1: return w
        a=np.frombuffer(w.to_bytes(self.nb,"little"),dtype=np.uint8)
        if self.h==4:
            z=np.empty(len(a)*2,dtype=np.uint8); z[::2]=a&15; z[1::2]=a>>4
            return pack(z[:len(self.K.T)]!=0)
        return pack(a.reshape(-1,self.h//8).any(axis=1))

def analyze(k,E):
    start=time.monotonic(); K=Kempe(k); catalog={}; raw=Counter(); samples={}
    cores=Counter(); total=0; closed=0; nonempty=0; Hhist=Counter()
    for e in range(E+1):
        u=U(K,k,e)
        for i in range(e+1):
            b=k+e-i
            for D in disks(b,i):
                cores[b,i]+=1
                ff=[tuple(sorted(f)) for f in D]; W=[u.tri(f) for f in ff]
                w=u.one
                for a in W: w&=a
                C=u.proj(w)
                assert C
                chord=sum(1<<(a*k+b1) for a,b1 in {p for f in ff for p in combinations(f,2)
                                                    if p[1]<k and p[0]+1<p[1]})
                catalog.setdefault((C,chord),(b,i,D))
                fb=[sum(1<<(v-k) for v in f if v>=k) for f in ff]
                goods=[u.good(tuple(sorted({v for f in ff if z in f for v in f if v!=z})))
                       for z in range(k,k+e)]
                hist={0:1}
                for x in fb:
                    m=hist.copy()
                    for c,n in hist.items(): m[c|x]=m.get(c|x,0)+n
                    hist=m
                for c,n in hist.items():
                    # Hardest marking with this exact set of covered off-path vertices.
                    M=0; w=u.one
                    for j,x in enumerate(fb):
                        if x&~c==0: M|=1<<j; w&=W[j]
                    for j,g in enumerate(goods):
                        if not (c>>j&1): w&=g
                    r=K.full^u.proj(w); h=K.prune(r)
                    total+=n; closed+=1; nonempty+=bool(r); Hhist[bool(h)]+=1
                    raw[h,chord]+=n
                    if h: samples.setdefault((h,chord),(b,i,D,M))
    sig={c for c,d in catalog}
    assert all(K.prune(c)==c for c in sig)
    mins=[]
    for s in sorted(sig,key=int.bit_count):
        if not any(a&s==a for a in mins): mins.append(s)
    stats=Counter(); open_examples=[]; hit=None
    for (h,d),n in raw.items():
        if not h: key="empty"
        elif any(not s&h for s in mins): key="auxiliary cap excludes every B"
        else:
            wit=next(((c,t) for c,t in catalog if c&h==c and not t&d),None)
            if wit:
                key="hit"; hit=(samples[h,d],catalog[wit])
            else:
                key="not settled by auxiliary cap"
                if len(open_examples)<2: open_examples.append((h.bit_count(),samples[h,d]))
        stats[key]+=n
    print("k",k,"cores by (boundary,interior)",sorted(cores.items()),
          "cap sets / with chords / minimal",len(sig),len(catalog),len(mins),
          "closure markings / nonempty R / nonempty fixed",closed,nonempty,Hhist[True],
          "markings represented",total,"outcomes weighted by represented markings",dict(stats),
          "open samples",open_examples,"HIT",hit,"sec",round(time.monotonic()-start,2),flush=True)
    disks.cache_clear()
for k,e in [(4,3),(5,3),(6,3),(7,2),(8,2)]: analyze(k,e)
```
