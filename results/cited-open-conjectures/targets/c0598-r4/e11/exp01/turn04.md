```python
import itertools as I
from functools import lru_cache
from collections import Counter
import time, random
import numpy as np
from pysat.solvers import Glucose4

start=time.monotonic()
rng=random.Random(63204)
A={9,18,36,21,42}
cycle=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
def app(g,m):
    return tuple(s|(((m>>i)&1)<<len(g)) for i,s in enumerate(g))+(m,)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

P=list(I.combinations(range(6),2))
P6=np.zeros(1<<15,dtype=bool)
for p in I.permutations(range(6)):
    P6[sum(1<<P.index(tuple(sorted(e))) for e in zip(p,p[1:]))]=True
assert P6.sum()==360
def diagrams(g):
    k=len(g)
    ms=np.arange(1<<k,dtype=np.int32)
    def sub(vs):
        return sum(1<<t for t,(i,j) in enumerate(P)
                   if j<len(vs) and g[vs[i]]&(1<<vs[j]))
    def attach(vs,j):
        return sum(((ms>>v)&1)<<P.index((i,j)) for i,v in enumerate(vs))
    keep=np.ones(len(ms),bool)
    for vs in I.combinations(range(k),5):
        keep &= ~P6[sub(vs)|attach(vs,5)]
    ms=ms[keep]
    ok=[np.ones((len(ms),len(ms)),bool) for _ in range(2)]
    for vs in I.combinations(range(k),4):
        t=sub(vs)|attach(vs,4)[:,None]|attach(vs,5)[None,:]
        for e in (0,1):ok[e] &= ~P6[t|(e<<14)]
    return list(map(int,ms)),ok
domain,ok=diagrams(cycle)
D={m:i for i,m in enumerate(domain)}
ALL=sum(1<<m for m in domain)
X=[m for m in domain if m&14==2]
Y=[m for m in domain if m&14==8]
XY=set(X+Y)
assert all(m&49 for m in XY)  # all these vertices belong to the actual H
def adj_choices(a,b):
    return [e for e in (0,1) if ok[e][D[a],D[b]]]

class Game:
    def __init__(self,g):
        k=self.k=len(g)
        ms,(_,adj)=diagrams(g)
        self.enc=[sum(1<<(k+i) for i,m in enumerate(ms) if m&63==a)
                  for a in range(64)]
        nb=[(s|1<<j)|sum(1<<(k+i) for i,m in enumerate(ms) if m>>j&1)
            for j,s in enumerate(g)]
        for i,m in enumerate(ms):
            nb.append(m|(1<<(k+i))|sum(1<<(k+int(j)) for j in np.flatnonzero(adj[i])))
        self.tabs=[]
        for i in range(0,len(nb),8):
            t=[0]*256
            for z in range(1,256):
                j=i+(z&-z).bit_length()-1
                t[z]=t[z&(z-1)]|(nb[j] if j<len(nb) else 0)
            self.tabs.append(t)
        cs=list(I.combinations_with_replacement(range(k),3))
        ix={c:i for i,c in enumerate(cs)}
        self.root=ix[1,2,3]
        self.safe=[((1<<len(nb))-1)&~(nb[i]|nb[j]|nb[l]) for i,j,l in cs]
        self.moves=[tuple(sorted({ix[tuple(sorted(t))] for t in
                      I.product(*(bits(g[v]|1<<v) for v in c))})) for c in cs]
        self.cache={}
    def survive(self,support,depth):
        key=support,depth
        if key in self.cache:return self.cache[key]
        pop=(1<<self.k)-1
        for m in bits(support):pop|=self.enc[m]
        W=[s&pop for s in self.safe]
        for d in range(1,depth+1):
            ds={}
            for w in set(W):
                z=w; u=0
                for tab in self.tabs:
                    u|=tab[z&255]
                    z>>=8
                    if not z:break
                ds[w]=u
            R=[ds[w] for w in W]
            if d==depth:
                b=bool(W[self.root]&32) and all(R[i]&32 for i in self.moves[self.root])
                break
            V=[]
            for w,vs in zip(W,self.moves):
                for i in vs:
                    w&=R[i]
                    if not w:break
                V.append(w)
            if not V[self.root]&32:
                b=False
                break
            if V==W:
                b=True
                break
            W=V
        self.cache[key]=bool(b)
        return bool(b)

@lru_cache(maxsize=160)
def game(anchors,e=0):
    g=cycle
    for i,m in enumerate(anchors):g=app(g,m|((e<<6) if i else 0))
    return Game(g)
def possible(anchors,s,d):
    if len(anchors)<2:return game(anchors).survive(s,d)
    return any(game(anchors,e).survive(s,d) for e in adj_choices(*anchors))

# First try a particularly simple size-independent certificate: specify
# just the exact supports of the two exclusive classes. All nonexclusive
# masks remain available, even if they cannot coexist.
outside=ALL^sum(1<<m for m in XY)
def subsets(L,cap):
    return [t for k in range(1,cap+1) for t in I.combinations(L,k)]
def coarse(sx,sy,d):
    hist=Counter(); survivors=[]
    for x,y in I.product(subsets(X,sx-1),subsets(Y,sy-1)):
        s=outside|sum(1<<m for m in x+y)
        anchors=[()]+[(a,) for a in x+y]
        for a in anchors:
            if not possible(a,s,d):
                hist[len(a)]+=1
                break
        else:survivors.append((x,y))
    return dict(hist),survivors
for sp in ((5,2),(4,3)):
    hist,sur=coarse(*sp,3)
    print("order-free exact exclusive support enumeration",sp,
          "cleared by C6 / one named exclusive",hist,"unresolved",len(sur),
          "first unresolved",sur[:3],flush=True)

# Full support SAT, without ANY order, degree, or H-size bound. This is a
# relaxation: forbid only incompatible pairs, constrain exclusive support
# cardinalities, and require three possible gateway types in both classes.
# Conditional clauses are proved by testing maximal robber support with
# all unmentioned types present. Also allow naming TWO exterior vertices.
learned={2:[],3:[]}
def prove(sx,sy,d,seconds):
    deadline=time.monotonic()+seconds
    S=Glucose4()
    def v(m):return D[m]+1
    def add(a,t):S.add_clause([-v(m) for m in a]+[v(m) for m in bits(t)])
    for group,cap in ((X,sx-1),(Y,sy-1)):
        S.add_clause([v(m) for m in group])
        for tt in I.combinations(group,cap+1):add(tt,0)
    for a,b in I.combinations(domain,2):
        if not adj_choices(a,b):add((a,b),0)
    touch=[m for m in domain if m and 1 in adj_choices(m,0)]
    S.add_clause([v(0)])
    for cls in (A,set(touch)-A):S.add_clause([v(m) for m in touch if m in cls])
    for a,b in I.combinations(touch,2):
        S.add_clause([v(m) for m in touch if m not in (a,b)])
    for j in (2,3):
        if j<=d:
            for a,t in learned[j]:add(a,t)
    hist=Counter(); models=0; pref=None
    def install(anchors,s):
        missing=list(bits(ALL&~s))
        # Restore neutral masks first: prefer obstructions expressible
        # on just the exclusive types where possible.
        rng.shuffle(missing)
        for group in ([m for m in missing if m not in XY],missing):
            z=s|sum(1<<m for m in group)
            if not possible(anchors,z,d):s=z
        for m in sorted(missing,key=lambda m:m in XY):
            if s>>m&1:continue
            if not possible(anchors,s|(1<<m),d):s|=1<<m
        t=ALL&~s
        assert not possible(anchors,ALL^t,d)
        learned[d].append((anchors,t));add(anchors,t)
        hist[len(anchors)]+=1
    try:
        while time.monotonic()<deadline:
            S.set_phases([v(m) for m in domain])
            if not S.solve():return "UNSAT",models,dict(hist),None
            models+=1
            model=set(S.get_model())
            types=[m for m in domain if v(m) in model]
            s=sum(1<<m for m in types)
            one=sorted(types,key=lambda m:(m not in XY,m not in (42,0),m))
            for a in [()]+[(m,) for m in one]:
                if not possible(a,s,d):
                    install(a,s)
                    break
            else:
                pref=types
                # Prioritize near-C6 escape types, then pairs which have
                # only one realizable adjacency value.
                ps=list(I.combinations(types,2))
                ps.sort(key=lambda t:(sum(m not in (34,40,42,0,35,41) for m in t),
                                      len(adj_choices(*t)),sum(m not in XY for m in t),t))
                for a in ps:
                    if time.monotonic()>deadline:return "TIME",models,dict(hist),pref
                    if not possible(a,s,d):
                        install(a,s)
                        break
                else:return "RELAXED-SAT",models,dict(hist),types
        return "TIME",models,dict(hist),pref
    finally:S.delete()

for sp in ((5,2),(4,3)):
    result=prove(*sp,3,95)
    print("NO ORDER BOUND, W3",sp,result,"elapsed",round(time.monotonic()-start,2),flush=True)
for sp in ((5,2),(4,3)):
    if time.monotonic()-start>267:break
    result=prove(*sp,2,min(22,270-(time.monotonic()-start)))
    print("NO ORDER BOUND, W2",sp,result,"elapsed",round(time.monotonic()-start,2),flush=True)
for d in (3,2):
    print("certificate histogram at depth",d,sorted(Counter(
        (len(a),t.bit_count()) for a,t in learned[d]).items()))
    print("sample short conditional clauses",[(a,list(bits(t))) for a,t in
          sorted(learned[d],key=lambda q:q[1].bit_count()+len(q[0]))[:12]])
```
