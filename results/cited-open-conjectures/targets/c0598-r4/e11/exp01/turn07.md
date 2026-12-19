```python
import itertools as I
import time, random
from collections import Counter
import numpy as np
from pysat.solvers import Minicard

# Look for a concrete near miss below the proved W3 cutoff. For each
# rooted quotient allow BOTH deletion of vertices and false-twin
# multiplication. Encode W1 exactly before expanding any graph.
start=time.monotonic()
rng=random.Random(63207)
A={9,18,36,21,42}
cycle=(34,5,10,20,40,17)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def app(g,m):
    return tuple(s|(((m>>i)&1)<<len(g)) for i,s in enumerate(g))+(m,)
def roots(g):
    def dfs(p):
        if len(p)==6:
            if g[p[-1]]>>p[0]&1:yield p
            return
        for u in bits(g[p[-1]]):
            if u not in p and not any(g[u]>>v&1 for v in (p[1:-1] if len(p)==5 else p[:-1])):
                yield from dfs(p+(u,))
    for u in range(len(g)):yield from dfs((u,))
def rename(g,p):
    return tuple(sum(1<<j for j,v in enumerate(p) if g[u]>>v&1) for u in p)
def comp(g,i,allow):
    s=1<<i
    while True:
        t=s
        for j in bits(s):t|=g[j]&allow
        if s==t:return s
        s=t
def p6count(g):
    def f(u,a,d):
        opts=g[u]&a
        if d==1:return opts.bit_count()
        return sum(f(j,a&~g[u]&~(1<<j),d-1) for j in bits(opts))
    z=sum(f(i,((1<<len(g))-1)^(1<<i),5) for i in range(len(g)))
    assert not z%2
    return z//2

seeds=[]
for seq in [(34,82,100,73,896,1261,3154,1124,1097),
            (42,82,100,73,896,1590,1307,1197,9298,5220,3145),
            (42,64,244,498,1001,2028,1638,5733,15706,32729,64854,131029,228173,442323,1014603)]:
    g=cycle
    for m in seq:g=app(g,m)
    seeds.append(g)
# Another reservoir of P6-free completions: disjointness graph of the
# edges of K7. Vertices can be independently deleted or multiplied.
edges=list(I.combinations(range(7),2))
line=tuple(sum(1<<j for j,f in enumerate(edges) if set(e).isdisjoint(f)) for e in edges)
p=tuple(edges.index(tuple(sorted(e))) for e in ((0,2),(1,3),(0,4),(1,2),(0,3),(1,4)))
kg=rename(line,p+tuple(i for i in range(len(line)) if i not in p))
assert all(p6count(g)==0 for g in seeds+[kg])

def info(g):
    k=len(g); full=(1<<k)-1
    zero=sum(1<<i for i in range(6,k) if g[i]&63==0)
    gw={g[i]&63 for i in range(6,k) if g[i]&63 and g[i]&zero}
    if not(zero and len(gw)>=3 and gw&A and gw-A):return
    # A cycle-only killing move even against arbitrarily many false twins
    # cannot be disabled by removing any noncycle vertex.
    for mv in I.product(*[bits((g[u]|1<<u)&63) for u in (1,2,3)]):
        cover=g[mv[0]]|g[mv[1]]|g[mv[2]]
        if cover&32 and not g[5]&~cover:return
    return gw

groups=[[],[],[],[]]
for t,G in enumerate(seeds):
    seen=set()
    for p in roots(G):
        g=rename(G,p+tuple(i for i in range(len(G)) if i not in p))
        if g in seen:continue
        seen.add(g)
        if info(g):groups[t].append(g)
    rng.shuffle(groups[t])
if info(kg):groups[3].append(kg)
print("rooted reservoirs passing necessary mixed-mask and W1 screens:",list(map(len,groups)),flush=True)

def exact(g):
    n=len(g); a=np.array([s|1<<i for i,s in enumerate(g)],dtype=np.uint32)
    nb=[list(bits(int(s))) for s in a]
    W=np.uint32((1<<n)-1) ^ (a[:,None,None]|a[None,:,None]|a[None,None,:])
    tabs=[]
    for base in range(0,n,8):
        tab=np.zeros(256,np.uint32)
        for z in range(1,256):
            j=base+(z&-z).bit_length()-1
            tab[z]=tab[z&(z-1)] | (a[j] if j<n else np.uint32(0))
        tabs.append(tab)
    hist=[]
    while True:
        hist.append(int(W[1,2,3]))
        R=np.zeros_like(W)
        for b,tab in enumerate(tabs):R|=tab[(W>>(8*b))&255]
        for j in range(3):R=np.stack([np.bitwise_and.reduce(R[:,:,vs],axis=2) for vs in nb])
        V=W&R
        if np.array_equal(V,W):break
        W=V
    return hist,sum(bool(W[c]) for c in I.combinations_with_replacement(range(n),3))

def lift(g,w):
    own=list(range(6))+[i for i,t in enumerate(w) for _ in range(t-int(i<6))]
    B=[0]*len(g)
    for j,u in enumerate(own):B[u]|=1<<j
    adj=[sum(B[j] for j in bits(s)) for s in g]
    return tuple(adj[i] for i in own)

def search(g,sx,sy,lo,hi,deadline):
    k=len(g)
    S=Minicard()
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    def cl(*ls):S.add_clause(list(ls))
    def at(vs,b):
        if b<0:cl()
        elif b<len(vs):S.add_atmost(vs,b)
    def atleast(vs,b):at([-v for v in vs],len(vs)-b)
    def condleast(lits,b,act):
        if b<=0:return
        z=[var() for _ in range(b)]
        for v in z:cl(-v,-act)
        atleast(lits+z,b)
    def conj(ls):
        z=var()
        for v in ls:cl(-z,v)
        cl(z,*[-v for v in ls])
        return z
    X=[i for i,s in enumerate(g) if s&14==2]
    Y=[i for i,s in enumerate(g) if s&14==8]
    assert 0 in X and 4 in Y
    assert all(g[i]&49 or i in (0,4) for i in X+Y)
    w=[[var() for _ in range(sx if i in X else sy if i in Y else hi-5)] for i in range(k)]
    b=[v[0] for v in w]
    for i,vs in enumerate(w):
        if i<6:cl(vs[0])
        for a,z in zip(vs,vs[1:]):cl(-z,a)
    flat=sum(w,[])
    at(flat,hi);atleast(flat,lo)
    for us,num in ((X,sx),(Y,sy)):
        ls=[v for u in us for v in w[u]]
        at(ls,num);atleast(ls,num)
    for i,s in enumerate(g):
        # n-deg(i) is the sum of all nonneighbor-class weights, including i.
        condleast([v for j in range(k) if not s>>j&1 for v in w[j]],13,b[i])
    zero=[i for i in range(6,k) if not g[i]&63]
    ztypes={}
    for i in range(6,k):
        m=g[i]&63
        if not m:continue
        for j in zero:
            if g[i]>>j&1:ztypes.setdefault(m,[]).append(conj([b[i],b[j]]))
    active={}
    for m,vs in ztypes.items():
        t=active[m]=var()
        cl(-t,*vs)
    for ms in (A,set(active)-A):cl(*[active[m] for m in active if m in ms])
    atleast(list(active.values()),3)
    # Opponent occupies as many distinct copies of each destination
    # class as possible. Each initial cop in its own class can pass;
    # every entrant from a different class can choose any copy.
    cuts=set()
    for mv in I.product(*(bits(g[u]|1<<u) for u in (1,2,3))):
        D=tuple(sorted(mv))
        if D in cuts:continue
        cuts.add(D)
        cover=g[D[0]]|g[D[1]]|g[D[2]]
        if not cover&32:continue
        ls=[-b[u] for u in set(D) if u>=6]
        for j in bits(g[5]&~cover):
            t=D.count(j)
            if t<len(w[j]):ls.append(w[j][t])
        cl(*ls)

    stats=Counter()
    try:
        for iteration in range(20):
            if time.monotonic()>deadline:break
            S.conf_budget(250)
            sat=S.solve_limited()
            if sat is None:
                stats["limited"]+=1
                continue
            if not sat:
                stats["exhausted"]+=1
                break
            mod=set(S.get_model())
            weights=[sum(v in mod for v in vs) for vs in w]
            present=sum(1<<i for i,t in enumerate(weights) if t)
            pattern=[b[i] if weights[i] else -b[i] for i in range(k)]
            H=comp(g,5,present&~(g[2]|4))
            mx=H&g[1]
            if comp(g,5,present)!=present:
                cl(*[-l for l in pattern]);continue
            bad=[i for i in bits(g[2]&present) if sum(weights[j] for j in bits(H&g[i]))>
                 sum(weights[j] for j in bits(mx))]
            if sum(weights[i] for i in bits(H))<12 or bad:
                act=conj(pattern)
                condleast([v for j in bits(H) for v in w[j]],12,act)
                for i in bad:
                    gz=H&g[i]
                    pos=[v for j in bits(mx&~gz) for v in w[j]]
                    neg=[v for j in bits(gz&~mx) for v in w[j]]
                    condleast(pos+[-v for v in neg],len(neg),act)
                continue
            G=lift(g,weights)
            h=comp(G,5,((1<<len(G))-1)&~(G[2]|4))
            x,y=h&G[1],h&G[3]
            assert ((x&~y).bit_count(),(y&~x).bit_count())==(sx,sy)
            assert h.bit_count()>=12 and max(s.bit_count() for s in G)<=len(G)-13
            assert max((G[v]&h).bit_count() for v in bits(G[2]))==x.bit_count()
            assert info(G) and comp(G,5,(1<<len(G))-1)==(1<<len(G))-1
            hist,st=exact(G)
            assert hist[1]&32
            assert p6count(G)==0
            depth=next((i-1 for i,t in enumerate(hist) if not t&32),999)
            yield (depth,len(G),[s&((1<<i)-1) for i,s in enumerate(G)],
                   h.bit_count(),sorted(info(G)),hist,st)
            # Diversify the represented support, not just twin counts.
            cl(*[-l for l in pattern])
    finally:S.delete()

best={};counts=Counter()
for lo,hi in [(19,19),(20,21),(22,23),(24,26),(27,29),(30,32)]:
    until=time.monotonic()+min(40, max(0,265-(time.monotonic()-start)))
    pool=[]
    for j,G in enumerate(groups):
        pool.extend((i,j,g) for i,g in enumerate(G))
    pool.sort(key=lambda t:(t[0],-t[1]))
    for _,j,g in pool:
        if time.monotonic()>=until:break
        for sp in ((5,2),(4,3)):
            counts[lo,hi,"encodings"]+=1
            for hit in search(g,*sp,lo,hi,min(until,time.monotonic()+0.65)):
                d,n,*rest=hit
                counts[lo,hi,d]+=1
                if sp not in best or (d,-n)>(best[sp][0],-best[sp][1]):
                    best[sp]=hit
                    print("W1+ near-miss record split/reservoir, depth,n,earlier masks,|H|,mixed types,W history,stable rows:",
                          sp,j,hit,flush=True)
    print("order window",lo,hi,"encodings and verified-depth counts",
          {key[-1]:v for key,v in counts.items() if key[:2]==(lo,hi)},
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("best verified near misses",best,flush=True)
```
