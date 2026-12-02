```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import itertools as it
import math
import random
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
rng = random.Random(190348)
K = (2, 3, 5, 7, 9, 11)

def edge(a,b):
    return (a,b) if a<b else (b,a)

def cycle(n):
    return {edge(v,(v+1)%n) for v in range(n)}

# Start specifically at the difficult disk patches from the preceding search.
seeds = [
    (16,((2,14),(3,12),(4,11),(6,10),(8,15),(9,13)),(0,1,7,5)),
    (16,((2,14),(3,12),(5,11),(7,10),(8,15),(9,13)),(0,1,6,4)),
    (18,((2,17),(3,15),(4,13),(5,12),(7,11),(9,16),(10,14)),(0,1,8,6)),
    (18,((2,17),(3,15),(4,13),(6,12),(8,11),(9,16),(10,14)),(0,1,7,5)),
    (18,((2,5),(3,16),(4,14),(6,13),(8,12),(10,17),(11,15)),(0,1,9,7)),
    (18,((2,15),(3,13),(5,12),(7,11),(8,17),(9,16),(10,14)),(0,1,6,4)),
]
roots = defaultdict(list)
for n,M,p in seeds:
    E = tuple(sorted(cycle(n) | set(M)))
    a,b,c,d = p
    roots[n].extend([(E,p),(E,(b,d,a,c))])

def disk_faces(n,E,p):
    H = nx.Graph(E)
    a,b,c,d = p
    for i,v in enumerate((a,b,d,c)):
        H.add_edges_from(((v,n+i),(n+i,n+(i+1)%4),(n+i,n+4)))
    ok,em = nx.check_planarity(H)
    assert ok
    seen = set()
    for u,v in em.edges():
        if (u,v) in seen:
            continue
        face = em.traverse_face(u,v,seen)
        yield sorted({edge(a,b) for a,b in zip(face,face[1:]+face[:1]) if max(a,b)<n})

def children(n,E,p):
    pairs = set()
    for face in disk_faces(n,E,p):
        for e,f in it.combinations(face,2):
            if len(set(e+f))==4:
                pairs.add((e,f))
    for (a,b),(c,d) in sorted(pairs):
        H = set(E)
        H.difference_update(((a,b),(c,d)))
        H.update(((a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)))
        yield tuple(sorted(H)),p

class Patch:
    def __init__(self,n,E,p):
        self.n,self.E,self.p = n,E,p
        self.adj = [0]*n
        for u,v in E:
            self.adj[u] |= 1<<v
            self.adj[v] |= 1<<u
        a,b,c,d = p
        right = (1<<c)|(1<<d)
        self.conditions = []
        for x,y in it.product(range(4),repeat=2):
            forced = ((y&1)<<c) | ((y>>1)<<d)
            if y==3 and self.adj[c]&(1<<d):
                continue
            banned = right | ((x&1)<<a) | ((x>>1)<<b)
            if y&1:
                banned |= self.adj[c]
            if y&2:
                banned |= self.adj[d]
            self.conditions.append((x,y,forced,((1<<n)-1)&~banned))

    def local(self,w):
        adj = self.adj
        @lru_cache(None)
        def mw(S):
            if not S:
                return (0,0,0)
            b = S&-S
            v = b.bit_length()-1
            rest = S^b
            z,h,m = mw(rest & ~adj[v])
            return max((z+w[v],h+1,m|b),mw(rest))
        out = [[] for _ in range(4)]
        for x,y,forced,free in self.conditions:
            z,h,m = mw(free)
            z += sum(w[v] for j,v in enumerate(self.p[2:]) if (y>>j)&1)
            out[x].append((y,z,forced|m))
        mw.cache_clear()
        return out

    def valid(self,word):
        a,b,c,d = self.p
        return (all(not (s>>u & s>>v & 1) for s in word for u,v in self.E)
                and all(not ((s>>c & t>>a & 1) or (s>>d & t>>b & 1))
                        for s,t in zip(word,word[1:]+word[:1])))

def closed(T,k):
    best = (-1,())
    for root in range(4):
        dp = {root:(0,())}
        for _ in range(k):
            nxt = {}
            for x,(z,seq) in dp.items():
                for y,h,mask in T[x]:
                    if y not in nxt or z+h>nxt[y][0]:
                        nxt[y] = (z+h,seq+(mask,))
            dp = nxt
        if root in dp and dp[root][0]>best[0]:
            best = dp[root]
    return best

def choose(candidates,limit):
    # Keep both the lowest odd independence ratios and the largest odd
    # loss relative to period two. Cap repeated unit-weight profiles.
    keys = [lambda s:(s[0],s[1],s[2]),
            lambda s:(s[1],s[0],s[2]),
            lambda s:(s[2],s[0],s[1])]
    queues = [iter(sorted(candidates,key=f)) for f in keys]
    out,seen,profiles = [],set(),Counter()
    for _ in range(limit):
        for q in queues:
            for s in q:
                if s[-2:] in seen or profiles[s[3]]>=3:
                    continue
                out.append(s)
                seen.add(s[-2:])
                profiles[s[3]] += 1
                break
            if len(out)==limit:
                return out
    return out

front = []
selected = {}
for n in range(16,29,2):
    incoming = set(roots[n])
    for prior in front:
        if time.monotonic()-start>85:
            break
        incoming.update(children(n-2,*prior[-2:]))
    scores = []
    for E,p in sorted(incoming):
        if time.monotonic()-start>95:
            break
        P = Patch(n,E,p)
        T = P.local((1,)*n)
        a2,a3,a5 = (closed(T,k)[0] for k in (2,3,5))
        profile = tuple((x,y,z) for x,row in enumerate(T) for y,z,m in row)
        scores.append((F(a3,3*n),F(a3,3*n)-F(a2,2*n),F(a5,5*n),
                       profile,rng.random(),E,p))
    if not scores:
        break
    front = choose(scores,15)
    selected[n] = list(dict.fromkeys([(s[-2],s[-1]) for s in front] + roots[n]))
    print("screen",n,"unit-weight DP",len(scores),"retained",len(selected[n]),
          "lowest 3-ring ratio",str(min(s[0] for s in scores)),
          "largest 2-to-3 unit marginal loss",str(-min(s[1] for s in scores)),flush=True)

def integers(xs):
    fs = [F(max(0.,float(x))).limit_denominator(10**7) for x in xs]
    den = math.lcm(*(x.denominator for x in fs))
    a = tuple(int(den*x) for x in fs)
    g = math.gcd(*a)
    assert g>0
    return tuple(x//g for x in a)

def exact(P,k,constants):
    n = P.n
    words = {}
    def add(seq):
        assert P.valid(seq)
        c = tuple(sum((s>>v)&1 for s in seq) for v in range(n))
        if c in words:
            return False
        words[c] = seq
        return True
    for m in constants:
        add((m,)*k)
    unit,word = closed(P.local((1,)*n),k)
    add(word)
    for i in range(180):
        C = np.array(list(words),dtype=float)
        rr = linprog([0]*n+[1],A_ub=np.column_stack((C,-np.ones(len(C)))),
                     b_ub=np.zeros(len(C)),A_eq=[[1]*n+[0]],b_eq=[1],
                     bounds=(0,None),method="highs-ds")
        assert rr.success,rr.message
        w = integers(rr.x[:-1])
        A,seq = closed(P.local(w),k)
        W = k*sum(w)
        assert P.valid(seq)
        assert A == sum(sum(w[v] for v in range(n) if (s>>v)&1) for s in seq)
        if 8*A<3*W:
            return "STRICT",(w,A,W,seq)
        if add(seq):
            continue
        masses = integers(-rr.ineqlin.marginals)
        totals = [0]*n
        law = []
        for mass,(c,word) in zip(masses,words.items()):
            if mass:
                law.append((mass,word))
                for v in range(n):
                    totals[v] += mass*c[v]
        lo = F(min(totals),k*sum(masses))
        hi = F(A,W)
        if lo!=hi:
            return "INTERVAL",(lo,hi)
        return "EXACT",(1/lo,unit,w,A,W,seq,law)
    return "CUT LIMIT",None

def fullring(P,k):
    n,p = P.n,P.p
    E = tuple(sorted(edge(i*n+u,i*n+v) for i in range(k) for u,v in P.E)
              + sorted(edge(i*n+r,((i+1)%k)*n+l) for i in range(k)
                       for l,r in zip(p[:2],p[2:])))
    H = nx.Graph(E)
    assert len(H)==n*k and len(E)==H.number_of_edges() and not nx.number_of_selfloops(H)
    assert nx.is_connected(H) and max(dict(H.degree()).values())==3
    assert not any(nx.triangles(H).values()) and nx.check_planarity(H)[0]
    return E

hist = {k:Counter() for k in K}
complete = Counter()
exceptions = []
closest = None
odd_effect = None
above_five_halves = Counter()
profiles = Counter()
stop = False
# Interleave sizes so larger patches are tested even with a short time budget.
for rank in range(max(map(len,selected.values()))):
    for n,items in selected.items():
        if rank>=len(items):
            continue
        E,p = items[rank]
        P = Patch(n,E,p)
        H = nx.Graph(E)
        H.add_edges_from(zip(p[:2],p[2:]))
        constants = [sum(1<<v for v in s) for s in nx.find_cliques(nx.complement(H))]
        if len(constants)>180:
            constants = rng.sample(constants,180)
        answers = {}
        for k in K:
            if time.monotonic()-start>248:
                stop = True
                break
            flag,res = exact(P,k,constants)
            if flag=="STRICT":
                w,A,W,word = res
                print("STRICT",dict(n=n,ports=p,k=k,patch=E,edges=fullring(P,k),
                                    weights=w*k,W=W,A=A,maximizer=word),flush=True)
                stop = True
                break
            if flag!="EXACT":
                exceptions.append((n,p,k,flag,res))
                continue
            answers[k] = res
            chi,unit,w,A,W,seq,law = res
            hist[k][chi] += 1
            if k>2:
                above_five_halves[k] += int(chi>F(5,2))
        if all(k in answers for k in K):
            complete[n] += 1
            profile = tuple(answers[k][0] for k in K)
            profiles[profile] += 1
            for k in K[1:]:
                chi,unit,w,A,W,seq,law = answers[k]
                delta = chi-answers[2][0]
                z = (chi,delta,-len(law),-n,-k)
                y = (delta,chi,-len(law),-n,-k)
                if (closest is None or z>closest[0]) or (odd_effect is None or y>odd_effect[0]):
                    fullring(P,k)
                    obj = dict(n=n,edges=E,ports=p,k=k,profile=tuple(map(str,profile)),
                               alpha=unit,w=w,W=W,A=A,maximizer=seq,law=law)
                    if closest is None or z>closest[0]:
                        closest = z,obj
                    if odd_effect is None or y>odd_effect[0]:
                        odd_effect = y,obj
        if stop:
            break
    if stop:
        break
print("complete by patch order",dict(complete),"nonexact",exceptions[:8])
for k in K:
    h = hist[k]
    print("k",k,"exact",sum(h.values()),"hist",{str(x):h[x] for x in sorted(h)})
print("unique exact six-period profiles",len(profiles),
      "odd cases exceeding 5/2",dict(above_five_halves))
print("highest odd chi",None if closest is None else closest[1])
print("largest odd-minus-two gap",None if odd_effect is None else odd_effect[1])
```
