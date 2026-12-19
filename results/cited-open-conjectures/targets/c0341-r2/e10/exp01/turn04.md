```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache as memo
import numpy as np
from pysat.formula import WCNF, IDPool
from pysat.card import CardEnc
from pysat.examples.rc2 import RC2

perms=list(I.permutations(range(4)))
@memo(None)
def reorders(m):
    return [sum(1<<sum(((s>>v)&1)<<i for i,v in enumerate(p))
                for s in range(16) if m>>s&1) for p in perms]

def catalogue(k):
    q=2*k+1; L=q+2
    reps=defaultdict(dict)
    for t in range(1,5):
        n=q*(t+1)+2
        nb=[(1<<((v-1)%n))|(1<<((v+1)%n)) for v in range(n)]
        faces=[]
        for side in (0,1):
            chords=[]
            for i in range(1,t+1):
                a=side-i; b=a+q*i+1
                nb[a%n]|=1<<(b%n); nb[b%n]|=1<<(a%n)
                chords.append((a,b))
            a,b=chords[0]
            fs=[list(range(a,b+1))]
            for (a,b),(c,d) in zip(chords,chords[1:]):
                fs.append(list(range(c,a+1))+list(range(b,d+1)))
            a,b=chords[-1]
            fs.append(list(range(b,a+n+1)))
            faces += [tuple(v%n for v in f) for f in fs]
        assert all(len(f)==len(set(f))==L for f in faces)
        @memo(None)
        def alpha(s):
            if not s: return 0
            b=s&-s
            return max(alpha(s^b),1+alpha((s^b)&~nb[b.bit_length()-1]))
        full=(1<<n)-1; top=alpha(full)
        assert top==k*(t+1)+1
        four={}
        for f in faces:
            for pos in I.combinations(range(L),4):
                term=tuple(f[i] for i in pos)
                if term not in four:
                    free=full^sum(1<<v for v in term)
                    m=0
                    for s in range(16):
                        used=ban=0
                        for j,v in enumerate(term):
                            if s>>j&1: used|=1<<v; ban|=nb[v]
                        if not used&ban and s.bit_count()+alpha(free&~ban)==top: m|=1<<s
                    four[term]=m
                for p,h in zip(perms,reorders(four[term])):
                    edges=tuple(sorted((min(p.index(i),p.index((i+1)%4)),
                                        max(p.index(i),p.index((i+1)%4)),
                                        (pos[(i+1)%4]-pos[i])%L) for i in range(4)))
                    reps[h].setdefault(edges,(t,tuple(term[j] for j in p)))
        ct=24*len({tuple(sorted(v)) for v in four})
        expected={2:[2640,4680,6720,8760],3:[8736,14952,21168,27384]}
        assert ct==expected[k][t-1], (k,t,ct)
        alpha.cache_clear()
    return reps

traces=[(x+4*y,y+4*z,z+4*x) for x,y,z in I.product(range(4),repeat=3)]
globs=[[sum(1<<j for j,s in enumerate(traces) if s[i]==z) for z in range(16)] for i in range(3)]
@memo(None)
def lift(i,m):
    return sum(globs[i][z] for z in range(16) if m>>z&1)
def empty(P):
    sub=np.zeros(65536,dtype=np.int32); sub[P]=1
    for bit in range(16):
        z=sub.reshape(-1,2,1<<bit); z[:,1]+=z[:,0]
    for a in P:
        x=lift(0,a)
        for b in P:
            y=x&lift(1,b)
            f=sum(1<<s for s,g in enumerate(globs[2]) if y&g)
            if sub[65535^f]:
                yield from ((a,b,c) for c in P if not c&f)

def face_opt(k,blocks):
    L=2*k+3; ed=[]; unit=set()
    for i,edges in enumerate(blocks):
        v=(2*i,2*i+1,(2*i+2)%6,(2*i+3)%6)
        for a,b,d in edges:
            x,y=sorted((v[a],v[b]))
            if d==1:
                if (x,y) in unit: continue
                unit.add((x,y))
            ed.append((x,y,d))
    adj=[[] for _ in range(6)]
    for j,(u,v,d) in enumerate(ed):
        adj[u].append((v,d,1<<j)); adj[v].append((u,d,1<<j))
    dem={}
    for s in range(6):
        def walk(v,vis,mask,length):
            for u,d,e in adj[v]:
                l=length+d
                if mask&e or l>=L: continue
                if u==s:
                    if l%2: dem[mask|e]=(L-l)//2
                elif u>s and not (vis>>u&1): walk(u,vis|1<<u,mask|e,l)
        walk(s,1<<s,0,0)
    if not dem: return 0
    # Bundle all subdivisions along a private arc at unit cost. No demand
    # exceeds k, so one edge of the arc suffices even with the per-edge cap.
    ds=[(m,h) for m,h in dem.items() if not any(n!=m and n&m==n and v>=h for n,v in dem.items())]
    W=WCNF(); ids=IDPool()
    for j,(u,v,d) in enumerate(ed):
        for z in range(k):
            l=ids.id((j,z)); W.append([-l],weight=1+int(d==1))
            if z: W.append([-l,ids.id((j,z-1))])
    for m,h in ds:
        lits=[ids.id((j,z)) for j in range(len(ed)) if m>>j&1 for z in range(k)]
        for cl in CardEnc.atleast(lits,bound=h,vpool=ids).clauses: W.append(cl)
    with RC2(W) as opt:
        model=set(opt.compute()); cost=int(opt.cost)
    r=[sum(ids.id((j,z)) in model for z in range(k)) for j in range(len(ed))]
    assert sum(v*(1+int(d==1)) for v,(a,b,d) in zip(r,ed))==cost
    assert all(sum(v for j,v in enumerate(r) if m>>j&1)>=h for m,h in dem.items())
    return cost

for k in (2,3):
    reps=catalogue(k); triples=list(empty(sorted(reps)))
    assert len(triples)=={2:9344,3:25016}[k]
    shapes=sorted(set.union(*(set(reps[a]) for a,b,c in triples)))
    ids={s:i for i,s in enumerate(shapes)}
    geom={p:[ids[s] for s in reps[p]] for p in {a for a,b,c in triples}}
    T=set()
    for a,b,c in triples: T.update(I.product(geom[a],geom[b],geom[c]))
    def relabel(s,p):
        return tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),d) for a,b,d in s))
    act={(i,a,b,h):ids[relabel(s,((a,1^a,2+b,3^b) if h==0 else (2+a,3^a,b,1^b)))]
         for i,s in enumerate(shapes) for a,b,h in I.product(range(2),repeat=3)}
    def orbit(g):
        orb=set()
        for v in I.product(range(2),repeat=3):
            for h in range(2):
                r=tuple(act[g[i],v[i],v[(i+1)%3],h] for i in range(3))
                if h: r=r[::-1]
                for i in range(3): orb.add(r[i:]+r[:i])
        return orb
    unseen=T.copy(); hist=Counter(); orbhist=Counter(); lowest=999; representative=None
    print("k, distinct active face shapes, ordered face-shape triples:",k,len(shapes),len(T),flush=True)
    while unseen:
        x=min(unseen) if representative is None else unseen.pop()
        o=orbit(x); assert o<=T
        unseen.difference_update(o)
        cost=face_opt(k,[shapes[i] for i in x])
        hist[cost]+=len(o); orbhist[cost]+=1
        if cost<lowest:
            lowest=cost
            h=next(h for h in triples if all(x[i] in geom[h[i]] for i in range(3)))
            representative=(h,[reps[p][shapes[j]] for p,j in zip(h,x)],[shapes[j] for j in x])
    assert sum(hist.values())==len(T)
    print("exact optimal repair of the three facial cycles ONLY (rigorous lower bound on full repair);",
          "cost: ordered, orbits",[(c,hist[c],orbhist[c]) for c in sorted(hist)],flush=True)
    print("lowest, realizing face-only profile/terminals/shapes:",lowest,representative,flush=True)
```
