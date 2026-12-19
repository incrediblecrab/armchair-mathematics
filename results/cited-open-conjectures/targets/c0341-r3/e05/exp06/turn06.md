```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from fractions import Fraction
from operator import or_
import networkx as nx
import numpy as np

def rotation(F):
    return {(v,f[i-1]):f[(i+1)%len(f)] for f in F for i,v in enumerate(f)}

def mapkey(F):
    r=rotation(F); rev={(v,w):u for (v,u),w in r.items()}
    nb=defaultdict(list)
    for v,u in r: nb[v].append(u)
    sig={v:(len(ns),tuple(sorted(len(nb[u]) for u in ns))) for v,ns in nb.items()}
    groups=defaultdict(list)
    for v,u in r: groups[sig[v],sig[u]].append((v,u))
    best=None
    for v,u in groups[min(groups,key=lambda x:(len(groups[x]),x))]:
        for rot in (r,rev):
            ids={v:0}; order=[(v,u)]; code=bytearray()
            for a,start in order:
                b=start; code.append(len(nb[a]))
                while True:
                    if b not in ids:
                        ids[b]=len(ids); order.append((b,a))
                    code.append(ids[b]); b=rot[a,b]
                    if b==start: break
            c=bytes(code)
            if best is None or c<best: best=c
    return best

def children(F,M):
    deg=Counter(v for f in F for v in f); z=max(deg)+1
    ins=tuple(range(z+1,z+M))
    for j,f in enumerate(F):
        for i,y in enumerate(f):
            if deg[y]!=2: continue
            u,v=f[i-1],f[(i+1)%len(f)]
            yield y,F[:j]+(f[:i]+(z,)+f[i+1:],)+F[j+1:]+((u,y)+ins+(z,), (y,v,z)+ins[::-1])

def openings(F,L):
    loc={(v,f[(i+1)%len(f)]):(j,i) for j,f in enumerate(F) for i,v in enumerate(f)}
    for u,v in sorted(loc):
        if u>=v: continue
        j,i=loc[u,v]; h,t=loc[v,u]; f,g=F[j],F[h]
        if h==j or len(f)!=L or len(g)!=L or len(set(f)&set(g))!=2: continue
        a,b=f[i:]+f[:i],g[t:]+g[:t]
        rim=(v,)+a[2:]+(u,)+b[2:]
        D=tuple(ff for l,ff in enumerate(F) if l not in (j,h))+(rim,)
        lab=rim+tuple(sorted({x for x,y in loc}-set(rim))); ix={x:i for i,x in enumerate(lab)}
        E=tuple(sorted(tuple(sorted((ix[x],ix[y]))) for x,y in loc if x<y and (x,y)!=(u,v)))
        yield D,(u,v),lab,E

def core(E,N,k):
    n=4*k+4
    a={i:set() for i in range(N)}
    for i,j in E: a[i].add(j); a[j].add(i)
    def erase(v):
        for u in a.pop(v): a[u].remove(v)
    while True:
        v=next((v for v in a if v>=n and
                (len(a[v])<=1 or any(v!=u and a[v]<=a[u] for u in a))),None)
        if v is not None: erase(v); continue
        path=None
        for v in a:
            if v>=n and len(a[v])==2: continue
            for b in a[v]:
                q=[]; t,s=v,b
                while s>=n and len(a[s])==2:
                    q.append(s); t,s=s,next(iter(a[s]-{t}))
                if len(q)+1>=2*k: path=q; break
            if path: break
        if not path: break
        for v in path: erase(v)
    return a

def verify_sharp(disks,k):
    M=2*k+1; n=2*M+2
    Q=[sum(1<<((i+2*j)%M) for j in range(k)) for i in range(M)]
    words=[]
    for h in range(n):
        x=0; w=[]
        for i in range(n):
            w.append(Q[x]); x=(x+(-1 if i==h else 1))%M
        assert x==0
        words.append(w)
    stats=Counter()
    for _,_,lab,E in disks:
        a=core(E,len(lab),k)
        assert set(a)==set(range(n))
        chords=tuple(sorted((v,u) for v in a for u in a[v] if v<u and u-v not in (1,n-1)))
        stats[tuple(u-v for v,u in chords)]+=1
        for w in words:
            assert all(not w[v]&w[u] for v in a for u in a[v])
    print("k",k,"reduced disk chord lengths:",dict(stats),
          "verified one-defect positions per disk:",n,"position-0 rim masks:",words[0],flush=True)

f=tuple(range(7)); parents=[(f,f[::-1])]; c12=[]
for d in range(2,6):
    nxt={}
    for F in parents:
        for _,G in children(F,5): nxt.setdefault(mapkey(G),G)
    parents=list(nxt.values()); op={}
    for F in parents:
        for disk in openings(F,7): op.setdefault(mapkey(disk[0]),disk)
    c12.extend(op.values())
assert len(c12)==155
verify_sharp(c12,2)

f=tuple(range(9)); F=(f,f[::-1])
for y in (0,2,4,6,10,17,24):
    F=next(G for x,G in children(F,7) if x==y)
S=list(openings(F,9))
assert len(S)==28
verify_sharp(S,3)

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
        rot[u][rot[u].index(v)]=p[1]; rot[v][rot[v].index(u)]=p[-2]
        for j in range(1,len(p)-1): rot[p[j]]=[p[j-1],p[j+1]]
    seen=set(); FF=[]
    for u in sorted(rot):
        for v in rot[u]:
            if (u,v) in seen: continue
            a,b=u,v; f=[]
            while (a,b) not in seen:
                seen.add((a,b)); f.append(a); ns=rot[b]
                a,b=b,ns[(ns.index(a)+1)%len(ns)]
            assert (a,b)==(u,v)
            t=f.index(min(f)); FF.append(tuple(f[t:]+f[:t]))
    assert len(pos)==30
    return sorted(FF),pos

masks=[s for s in range(65536) if not s&((s<<1)|(s>>15))]
assert len(masks)==2207
mi={s:i for i,s in enumerate(masks)}
tw=[tuple((h+e*i)%16 for i in range(16)) for e in (1,-1) for h in range(16)]
pm=np.array([[mi[sum(1<<p[j] for j in range(16) if s>>j&1)] for s in masks] for p in tw])

def trace(E,N,P):
    g=[0]*N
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
    blocked={0:0}; ans=[]
    for s in masks:
        if s:
            b=s&-s; blocked[s]=blocked[s^b]|g[b.bit_length()-1]
        x=blocked[s]
        ans.append(-1000 if s&x else (P&s).bit_count()+alpha((P&~65535)&~x))
    return np.array(ans,dtype=np.int16)

def glued_oddg(R,B,t):
    _,_,lr,er=R; _,_,lb,eb=B
    nr,nb=len(lr),len(lb)
    ren=[tw[t].index(j) for j in range(16)]+list(range(nr,nr+nb-16))
    g=[set() for _ in range(nr+nb-16)]
    for a,b in er: g[a].add(b); g[b].add(a)
    for i,j in eb:
        a,b=ren[i],ren[j]; g[a].add(b); g[b].add(a)
    I=[1<<i for i in range(len(g))]; z=I
    for length in range(1,10):
        z=[reduce(or_,(z[j] for j in ns),0) for ns in g]
        if length%2 and any(a&b for a,b in zip(z,I)): return length
    raise AssertionError("surviving facial 9-cycle not found")

T=np.array([trace(E,len(lab),(1<<len(lab))-1) for _,_,lab,E in S])[:,pm]
FF,pos=reference()
hist=Counter(); origins=Counter(); best=[(Fraction(0),None),(Fraction(0),None)]
for R in openings(FF,9):
    _,e,lab,E=R; P=sum(1<<i for i,v in enumerate(lab) if v in pos)
    U=trace(E,len(lab),P); missing=65535&~P; q=16-missing.bit_count()
    extra=np.array([(s&missing).bit_count() for s in masks],dtype=np.int16)
    V=(T+U).max(axis=-1); V2=(T+U+extra).max(axis=-1)
    for j,B in enumerate(S):
        for t in range(32):
            og=glued_oddg(R,B,t)
            A,A2=int(V[j,t]),int(V2[j,t])
            origins[q,og]+=1
            if og<9: continue
            hist[0,88,A]+=1; hist[1,104-q,A2]+=1
            for z,(W,a) in enumerate(((88,A),(104-q,A2))):
                assert 3*W<=7*a
                if Fraction(W,a)>best[z][0]:
                    best[z]=(Fraction(W,a),(e,B[1],t%16,1 if t<16 else -1,og,W,a))
print("full reference, (positive seam vertices, odd girth):",sorted(origins.items()))
print("eligible full raw sum of weights, (W,A):",
      sorted(((W,A),v) for (z,W,A),v in hist.items() if z==0))
print("eligible full all seam weights exactly two, (W,A):",
      sorted(((W,A),v) for (z,W,A),v in hist.items() if z==1))
print("best full eligible W/A, raw and exactly-two conventions:",best)
```
