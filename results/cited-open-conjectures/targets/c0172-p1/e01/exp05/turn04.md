```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations
import numpy as np
from pysat.solvers import Solver

def edge(u,v): return (min(u,v),max(u,v))
def faces(F): return tuple(sorted(tuple(sorted(f)) for f in F))
def incidence(F):
    d=defaultdict(list)
    for a,b,c in F:
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            d[edge(u,v)].append(w)
    return d

F14=faces([(0,1,2),(0,1,7),(0,2,3),(1,2,8),(0,7,6),(0,6,5),(0,5,4),(0,4,3),
           (1,7,9),(1,9,8),(2,3,11),(2,11,10),(2,10,8),(4,3,11),(4,11,12),
           (4,12,5),(5,12,6),(6,12,10),(10,12,11),(6,7,13),(6,13,10),
           (7,9,13),(9,8,13),(8,10,13)])
E14=set(incidence(F14))
O=faces([(0,1,5),(0,5,6),(0,6,2),(2,6,4),(2,4,1),(1,4,5),(4,5,6),(1,2,3)])
def fan(b,center=False):
    cycle=[0,1,*range(3,b),2]
    if center: return faces((b,cycle[i-1],cycle[i]) for i in range(b))
    return faces((0,cycle[i],cycle[i+1]) for i in range(1,b-1))
def orbit(F,I):
    maps=[]
    for p in permutations(I):
        m=list(range(1+max(map(max,F))))
        for i,j in zip(I,p): m[i]=j
        maps.append(m)
    def canon(F):
        if len(maps)==1: return faces(F)
        return min(faces(tuple(m[v] for v in f) for f in F) for m in maps)
    base=canon(F); seen={base}; q=deque([base])
    while q:
        F=q.popleft()
        yield F
        D=incidence(F)
        for (u,v),opp in D.items():
            if len(opp)!=2: continue
            a,b=opp
            if edge(a,b) in D: continue
            G=canon((set(F)-set(faces(((a,u,v),(b,u,v)))))|{(a,b,u),(a,b,v)})
            if G not in seen: seen.add(G); q.append(G)

Q=(1,3,5,9,15)
HQ=tuple(m for m in range(16) if m.bit_count()<3)+(15,)
def top(m): return 15 if m.bit_count()>=3 else m
def weak(m,D): return [i for i,t in enumerate(D) if m&t==t]
@lru_cache(None)
def out(r,b,h):
    return sum(1<<((5*r+i)*len(HQ)+j) for i in weak(b,Q) for j in weak(h,HQ))
def matrix(records):
    rows=[0]*20
    for l,r,a,b,h in records:
        z=out(r,b,h)
        for i,q in enumerate(Q):
            if (q|a).bit_count()>=3: rows[5*l+i]|=z
    return sum(x<<(240*i) for i,x in enumerate(rows))
def minima(xs):
    a=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in a): a.append(x)
    return a
@lru_cache(None)
def cube(n):
    k=np.arange(4**(n-1),dtype=np.uint32)
    c=np.array([0*k]+[(k>>(2*i))&3 for i in range(n-1)],dtype=np.uint8)
    return c,np.uint8(1)<<c
pc=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
def small_records(F):
    n=max(map(max,F))+1; c,b=cube(n); adj=[[] for _ in range(n)]
    for u,v in incidence(F): adj[u].append(v); adj[v].append(u)
    m=[np.bitwise_or.reduce(b[s],axis=0) for s in adj]
    ok=np.ones(c.shape[1],dtype=bool)
    for v in range(3,n): ok &= pc[m[v]]>=min(3,len(adj[v]))
    t=(c[1].astype(np.uint32)|(c[2].astype(np.uint32)<<2)|
       (m[1].astype(np.uint32)<<4)|(m[2].astype(np.uint32)<<8)|(m[0].astype(np.uint32)<<12))
    return {(x&3,(x>>2)&3,top((x>>4)&15),top((x>>8)&15),top(x>>12))
            for x in np.unique(t[ok]).tolist()}

base={}
for name,F,I in [('O',O,(4,5,6)),('H',fan(7),()),('H+',fan(7,True),(7,)),('8',fan(8),())]:
    for G in orbit(F,I): base.setdefault(matrix(small_records(G)),(name,G))
old=minima(base)
assert (len(base),len(old))==(51,11)
print('small-disk baseline reproduced:',len(base),'matrices,',len(old),'inclusion-minimal',flush=True)

# Exact existential projection. Block the downward cone of each SAT witness:
# a strictly new record must see an actual color absent from some non-TOP mask.
def sat_records(E,h,l,r):
    V=sorted(set().union(*E))
    adj={v:set() for v in V}
    for u,v in E: adj[u].add(v); adj[v].add(u)
    assert l in adj[h] and r in adj[h] and len({l,r,h})==3
    x={(v,j):1+4*i+j for i,v in enumerate(V) for j in range(4)}
    y={k:4*len(V)+a for k,a in x.items()}
    cnf=[]
    for v in V:
        cnf.append([x[v,i] for i in range(4)])
        cnf.extend([[-x[v,i],-x[v,j]] for i,j in combinations(range(4),2)])
        for i in range(4):
            cnf.append([-y[v,i]]+[x[u,i] for u in adj[v]])
            cnf.extend([[-x[u,i],y[v,i]] for u in adj[v]])
        if v not in (h,l,r):
            k=min(3,len(adj[v]))
            cnf.extend([[y[v,i] for i in S] for S in combinations(range(4),5-k)])
    data=set()
    for a,b in [(0,0),(0,1),(1,0),(1,1),(1,2)]:
        with Solver(name='g3',bootstrap_with=cnf+[[x[h,0]],[x[l,a]],[x[r,b]]]) as s:
            while s.solve():
                model={i for i in s.get_model() if i>0}
                masks=tuple(top(sum(1<<i for i in range(4) if y[v,i] in model)) for v in (l,r,h))
                block=[y[v,i] for v,m in zip((l,r,h),masks) for i in range(4) if not ((m>>i)&1)]
                for p in permutations((1,2,3)):
                    p=(0,)+p
                    data.add((p[a],p[b],*(sum(1<<p[i] for i in range(4) if (m>>i)&1) for m in masks)))
                if not block: break
                s.add_clause(block)
    return data
assert matrix(sat_records(set(incidence(O)),0,1,2))==matrix(small_records(O))

# (1) Literally combine either of the paper's outer-edge cuts with a deletion
# on the resulting quadrilateral. Take every boundary hub and both orientations.
# (2) Puncture at d and slit along a surviving edge uh from the rim into the
# interior, duplicating u into the two seam mouths. Include every such path.
def link_cycle(v):
    D=defaultdict(list)
    for f in F14:
        if v in f:
            a,b=(w for w in f if w!=v); D[a].append(b); D[b].append(a)
    s=min(D); cyc=[s,min(D[s])]
    while len(cyc)<len(D):
        cyc.append(next(w for w in D[cyc[-1]] if w!=cyc[-2]))
    assert set(cyc)==set(D) and s in D[cyc[-1]]
    return cyc

def big_disks():
    for e in [(0,1),(0,2)]:
        quad=set(e)|set(incidence(F14)[e])
        for d in sorted(quad):
            E={ab for ab in E14 if ab!=e and d not in ab}
            inner=[f for f in F14 if d not in f and not set(e)<=set(f)]
            D=incidence(inner); assert set(D)==E
            rim=defaultdict(list)
            for (u,v),op in D.items():
                if len(op)==1: rim[u].append(v); rim[v].append(u)
            assert all(len(s)==2 for s in rim.values()) and len(E)==3*13-3-len(rim)
            for h,(l,r) in sorted(rim.items()): yield 'edge-cut+delete',(e,d,h,l,r),E,(h,l,r)
    for u in range(14):
        cyc=link_cycle(u)
        for d in cyc:
            for h in cyc:
                if d==h or edge(d,h) in E14: continue
                start=cyc.index(d)
                ring=cyc[start:]+cyc[:start]
                j=ring.index(h)
                A=ring[1:j]; B=ring[j+1:]
                assert A and B
                E={e for e in E14 if d not in e and u not in e}
                E.update(edge(u,w) for w in [h,*A]); E.update(edge(14,w) for w in [h,*B])
                outerlen=len(link_cycle(d))+2
                assert len(E)==3*14-3-outerlen
                yield 'puncture+slit',(d,u,h),E,(h,u,14)

combined=dict(base); stats=defaultdict(Counter); newsets=defaultdict(set)
for kind,tag,E,(h,l,r) in big_disks():
    data=sat_records(E,h,l,r)
    for rev in (0,1):
        T=matrix(data if not rev else ((b,a,y,x,z) for a,b,x,y,z in data))
        covered=any((t&T)==t for t in old)
        stats[kind][covered]+=1; newsets[kind].add(T)
        combined.setdefault(T,(kind,tag,rev))
for kind in stats:
    print(kind,'oriented disk counts by domination by old minimum:',dict(stats[kind]),
          'distinct matrices',len(newsets[kind]),flush=True)
keys=minima(combined)
print('combined minimum family breakdown',Counter(combined[t][0] for t in keys),'total',len(keys),flush=True)

def bits(x):
    while x:
        a=x&-x; yield a.bit_length()-1; x-=a
H=(2,3,6,10,15)
def lift(T):
    rows=[]
    for v in range(20):
        outs=[divmod(t,len(HQ)) for t in bits((T>>(240*v))&((1<<240)-1))]
        for h in H:
            z=0
            for w,j in outs:
                e=top(h|HQ[j])
                for i in weak(e,H): z|=1<<(5*w+i)
            rows.append(z)
    return rows
Ts=[lift(t) for t in keys]
@lru_cache(maxsize=200000)
def advance(t,x):
    z=0
    for j in bits(x): z|=Ts[t][j]
    return z
def pack(rows): return sum(x<<(100*i) for i,x in enumerate(rows))
mask=(1<<100)-1
start=pack(1<<(5*(5+i)) for i in range(5))
acc=pack(1<<(5*(5+i)+4) for i in range(5))
def step(t,x): return pack(advance(t,(x>>(100*i))&mask) for i in range(5))
layer={start:()}; prior={}
for n in range(1,16):
    ch={}
    for x,w in layer.items():
        for i in range(len(Ts)): ch.setdefault(step(i,x),w+(i,))
    ms=minima(ch); layer={x:ch[x] for x in ms}
    print('length',n,'children',len(ch),'minimal',len(ms),
          'closure qualities per minimum',Counter(tuple(i for i in range(5) if (x&acc)>>(100*i)&mask) for x in ms),flush=True)
    if n>=3 and any(not x&acc for x in ms):
        w=next(layer[x] for x in ms if not x&acc)
        print('fails with seam fixed to 1',[(i,combined[keys[i]]) for i in w]); break
    sig=frozenset(ms)
    if n>=3 and sig in prior:
        print('exact minimum layer repeats',prior[sig],n,'bits per minimal reachable set',[x.bit_count() for x in ms]); break
    if n>=3: prior[sig]=n
```
