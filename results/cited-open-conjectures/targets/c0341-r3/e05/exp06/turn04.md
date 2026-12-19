```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from operator import or_
import networkx as nx
import numpy as np

def canonface(f):
    i=f.index(min(f))
    return tuple(f[i:]+f[:i])

def faces(rot):
    seen=set(); F=[]
    for u in sorted(rot):
        for v in rot[u]:
            if (u,v) in seen: continue
            a,b=u,v; f=[]
            while (a,b) not in seen:
                seen.add((a,b)); f.append(a)
                ns=rot[b]
                a,b=b,ns[(ns.index(a)+1)%len(ns)]
            assert (a,b)==(u,v)
            F.append(canonface(f))
    return sorted(F)

def reference():
    G=nx.icosahedral_graph()
    E=sorted(tuple(sorted(e)) for e in G.edges())
    L=(2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
    inc={2,5,6,12,14,15,17,24,29}
    H={5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
    ok,em=nx.check_planarity(G); assert ok
    pos=set(range(12))-{0,3}
    rot={v:list(em.neighbors_cw_order(v)) for v in G}; nxt=12
    for i,(u,v) in enumerate(E):
        m=L[i]+2*(i in inc)-1
        ins=list(range(nxt,nxt+m)); nxt+=m
        if i in H: pos.update(ins)
        if not ins: continue
        p=[u]+ins+[v]
        rot[u][rot[u].index(v)]=p[1]
        rot[v][rot[v].index(u)]=p[-2]
        for j in range(1,len(p)-1): rot[p[j]]=[p[j-1],p[j+1]]
    assert len(pos)==30
    sub={v:[u for u in rot[v] if u in pos] for v in pos}
    return [('support',faces(sub),pos),('full',faces(rot),pos)]

def sharp():
    f=tuple(range(9)); F=[f,f[::-1]]
    ys=(0,2,4,6,10,17,24)
    for it,y in enumerate(ys):
        z=9+7*it; ins=tuple(range(z+1,z+7))
        assert sum(y in f for f in F)==2
        j=next(j for j,f in enumerate(F) if y in f)
        f=F[j]; i=f.index(y); u,v=f[i-1],f[(i+1)%len(f)]
        F[j]=f[:i]+(z,)+f[i+1:]
        F.extend([(u,y)+ins+(z,), (y,v,z)+ins[::-1]])
    return F

def edges(F):
    return {tuple(sorted((v,f[i-1]))) for f in F for i,v in enumerate(f)}

def open9(F,pos,positive_only=True):
    EE=edges(F)
    face={(v,f[(i+1)%len(f)]):(j,i) for j,f in enumerate(F) for i,v in enumerate(f)}
    vs=set.union(*(set(f) for f in F))
    for u,v in sorted(EE):
        j,i=face[u,v]; h,t=face[v,u]; f,g=F[j],F[h]
        if h==j or len(f)!=9 or len(g)!=9 or len(set(f)&set(g))!=2: continue
        a,b=f[i:]+f[:i],g[t:]+g[:t]
        rim=(v,)+a[2:]+(u,)+b[2:]
        assert len(rim)==len(set(rim))==16
        if positive_only and not set(rim)<=pos: continue
        lab=rim+tuple(sorted(vs-set(rim))); ix={x:i for i,x in enumerate(lab)}
        E=tuple(sorted(tuple(sorted((ix[x],ix[y]))) for x,y in EE-{(u,v)}))
        yield ((u,v),rim,E,tuple(int(x in pos) for x in lab))

# A trace is exact: forbid unselected seam vertices, even when they have weight zero.
masks=[s for s in range(65536) if not s&((s<<1)|(s>>15))]
assert len(masks)==2207
mi={s:i for i,s in enumerate(masks)}
tw=[tuple((h+e*i)%16 for i in range(16)) for e in (1,-1) for h in range(16)]
pm=np.array([[mi[sum(1<<p[j] for j in range(16) if s>>j&1)] for s in masks] for p in tw])

def trace(D):
    _,_,E,w=D; n=len(w); g=[0]*n
    for a,b in E: g[a]|=1<<b; g[b]|=1<<a
    @lru_cache(None)
    def alpha(p):
        if not p: return 0
        t=p; v=-1; md=-1
        while t:
            b=t&-t; t^=b; i=b.bit_length()-1
            q=p&g[i]; dg=q.bit_count()
            if dg<=1: return 1+alpha(p&~(b|q))
            if dg>md: md=dg; v=i
        b=1<<v
        return max(alpha(p^b),1+alpha(p&~(b|g[v])))
    P=sum(1<<v for v in range(n) if w[v]); interior=P&~65535
    blocked={0:0}; ans=[]
    for s in masks:
        if s:
            b=s&-s; blocked[s]=blocked[s^b]|g[b.bit_length()-1]
        x=blocked[s]
        ans.append(-1000 if s&x else (P&s).bit_count()+alpha(interior&~x))
    return np.array(ans,dtype=np.int16)

def reduce_sharp(D):
    _,_,E,w=D
    a={i:set() for i in range(len(w))}
    for v,u in E: a[v].add(u); a[u].add(v)
    def erase(v):
        for u in a.pop(v): a[u].remove(v)
    while True:
        v=next((v for v in a if v>=16 and
                (len(a[v])<=1 or any(v!=u and a[v]<=a[u] for u in a))),None)
        if v is not None: erase(v); continue
        path=None
        for v in a:
            if v>=16 and len(a[v])==2: continue
            for b in a[v]:
                q=[]; t,s=v,b
                while s>=16 and len(a[s])==2:
                    q.append(s); t,s=s,next(iter(a[s]-{t}))
                if len(q)>=5: path=q; break
            if path: break
        if not path: break
        for v in path: erase(v)
    return (len(a)-16,tuple(sorted((v,u) for v in a for u in a[v]
                                   if v<u<16 and (u-v) not in (1,15))))

def glue_adj(D,Q,t):
    _,_,E,w=D; _,_,F,z=Q
    inv=[tw[t].index(j) for j in range(16)]
    rel=inv+list(range(len(w),len(w)+len(z)-16))
    g=[set() for _ in range(len(w)+len(z)-16)]
    for a,b in E: g[a].add(b); g[b].add(a)
    for i,j in F:
        a,b=rel[i],rel[j]; g[a].add(b); g[b].add(a)
    return [tuple(x) for x in g]

def oddg(g):
    # Simultaneous all-start walk propagation. A diagonal hit at the first
    # odd length is a shortest odd cycle, not merely a bound on its length.
    I=[1<<i for i in range(len(g))]; z=I
    for step in range(1,10):
        z=[reduce(or_,(z[j] for j in ns),0) for ns in g]
        if step%2 and any(a&b for a,b in zip(z,I)): return step
    raise AssertionError("an untouched facial 9-cycle should survive")

S=list(open9(sharp(),set(range(58))))
T=np.array([trace(q) for q in S])
print("sharp depth 8, positive vertices 58, openings",len(S),"opened table maxima",Counter(map(int,T.max(axis=1))),flush=True)
print("sharp coloring reductions (interior vertex count, extra rim edges):",Counter(reduce_sharp(q) for q in S),flush=True)
for name,F,pos in reference():
    R=list(open9(F,pos))
    allR=list(open9(F,pos,False))
    print(name,"facial lengths",Counter(map(len,F)),"reference openings by seam positive count",
          Counter(sum(q[-1][:16]) for q in allR),"tested all-positive openings",[q[0] for q in R],flush=True)
    if not R: continue
    hist=Counter(); best=None; bestpair=None; profiles=Counter()
    for r in R:
        U=trace(r)
        vals=(U+T[:,pm]).max(axis=2)
        for j,s in enumerate(S):
            for t in range(32):
                A=int(vals[j,t]); og=oddg(glue_adj(r,s,t))
                hist[og,A]+=1
                if og>=9:
                    profiles[r[0]]+=1
                    if best is None or A<best:
                        best=A; bestpair=(r[0],r[1],s[0],s[1],t%16,1 if t<16 else -1)
    print(name,"(odd girth,A) histogram",sorted(hist.items()),"W=88, strict cutoff 37",
          "best eligible A",best,"best pair (deleted edge,rim on each side,h,e)",bestpair,flush=True)
```

