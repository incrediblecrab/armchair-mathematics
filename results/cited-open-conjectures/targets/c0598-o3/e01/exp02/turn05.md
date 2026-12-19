```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Solver

end = monotonic() + 235
E = list(combinations(range(4), 2))
orders = list(permutations(range(4), 3))
def edge(i,j):
    return E.index(tuple(sorted((i,j))))
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def pairpath(s,a,b,c):
    # Fixed pairwise overlaps AB=a, AC=b, BC=c. Four special points
    # increase AB and BC by one on the two desired bridges only.
    q = max(0, a+b+1-s, a+c+1-s, b+c+1-s)
    if q > min(a,b,c):
        return None
    w = Counter({63:q,15:a-q,51:b-q,60:c-q,
                 3:s-1-a-b+q,12:s-1-a-c+q,48:s-1-b-c+q,
                 1:1,6:1,24:1,32:1})
    assert min(w.values()) >= 0
    assert sum(w.values()) == 3*s+1-a-b-c+q
    return +w

def checkw(s,w,masks):
    assert all(sum(v for k,v in w.items() if k>>i&1)==s for i in range(6))
    for i,j in combinations(range(6),2):
        t = sum(v for k,v in w.items() if (k>>i)&(k>>j)&1)
        if i//2==j//2:
            assert t<s and j==i+1
        else:
            e = ((0,1),(0,2),(1,2)).index((i//2,j//2))
            assert bool(masks[e]>>t&1)==(j==i+1)

def stage(s,n):
    # Empty clique i has masks private 2,1,0 to the three final cops.
    # U is the old invading cop, D its legal destination. The other
    # cops move within their cliques to C and K. Enumerate the five
    # sets U,D,C,K,X by splitting every four-set atom according to X.
    D = (1<<s)-1
    C = D<<s
    K = (1<<(s-3))-1 | (7<<s)
    U = D ^ 1 ^ (1<<s)
    common = ((1<<s)-1) ^ 7
    masks = (common|4,common|2,common|1)
    assert (masks[0] >> (U&D).bit_count()) & 1
    atoms = Counter(sum(((x>>j)&1)<<i for i,x in enumerate((U,D,C,K)))
                    for j in range(n))
    cells = list(atoms.items())
    safe = total = 0
    for take in product(*(range(v+1) for _,v in cells)):
        if sum(take)!=s:
            continue
        overlap = [sum(t for t,(b,_) in zip(take,cells) if b>>i&1)
                   for i in (1,2,3)]
        ways = 1
        for t,(_,v) in zip(take,cells):
            ways *= comb(v,t)
        total += ways
        if not any((m>>h)&1 for m,h in zip(masks,overlap)):
            safe += ways
    assert total == comb(n,s)
    return safe,total

for s in (6,7,8,10,14):
    common = ((1<<s)-1)^7
    w = pairpath(s,2,1,2)
    checkw(s,w,(common|1,common|4,common|2))
    stop = sum(w.values())
    assert stop==3*s-4
    results = [stage(s,n) for n in range(2*s,stop+1)]
    assert not any(x for x,_ in results)
    print("dense matching s",s,"P6 support",stop,"five-set stage n",
          (2*s,stop),"safe,total at endpoints",results[0],results[-1],
          "P6 Venn",dict(w) if s==6 else "",flush=True)

# For the quota family, use a common core of h-1 points, fixed
# clique-specific fillers, and four special points of one colour.
# This gives an explicit P6 using only the two colour totals below.
def quota_path(h,d,S):
    return min((max(S-2*c+e,3*d-S-2*(h-1-c)+1-e),c,e)
               for c in range(h) for e in (0,1))
def verify_quota(h,d,triple,n,c,e):
    W = []
    for t in (0,1):
        core = c if t==0 else h-1-c
        special = e if t==0 else 1-e
        w = Counter({63:core})
        for i,k in enumerate((3,12,48)):
            v = triple[i] if t==0 else d-triple[i]
            w[k] = v-core-special
        if special:
            w.update((1,6,24,32))
        assert min(w.values())>=0 and sum(w.values())<=n
        assert all(sum(v for k,v in w.items() if k>>i&1)==
                   (triple[i//2] if t==0 else d-triple[i//2]) for i in range(6))
        W.append(w)
    checkw(d,W[0]+W[1],(((1<<(d+1))-(1<<h)),)*3)

def least(n,v,t):
    q,r=divmod(v,n)
    return q*t+max(0,r+t-n)
def dom(h,d,a,n):
    for j in range(4):
        t=a[j]
        b=a[:j]+a[j+1:]
        for m,v in ((3,sum(b)),(2,b[0]+b[1]),(2,b[0]+b[2]),(2,b[1]+b[2]),
                    (1,b[0]),(1,b[1]),(1,b[2])):
            if least(n,v,t)+least(n,m*d-v,d-t)>m*(h-1):
                return True
    return False

totalq = goodq = 0
gap = Counter()
samples=[]
for d in range(9,33):
    for h in range(3,(d-3)//2+1):
        P = {S:quota_path(h,d,S) for S in range(3*h,3*(d-h)+1)}
        first=True
        for a in combinations(range(h,d-h+1),4):
            S=sum(a)
            n,c,e,j=min((*P[S-a[j]],j) for j in range(4))
            if first:
                verify_quota(h,d,a[:j]+a[j+1:],n,c,e)
                first=False
            n0=max(a[-1],d-a[0])
            totalq+=1
            if n<=n0 or dom(h,d,a,n-1):
                goodq+=1
            else:
                lo,hi=n0,n-1
                while lo<hi:
                    mid=(lo+hi)//2
                    if dom(h,d,a,mid): lo=mid+1
                    else: hi=mid
                gap[n-lo]+=1
                if len(samples)<8:
                    samples.append((h,d,a,lo,n-1))
print("all feasible (h,d,quota quartet), d<=32:",totalq,
      "certified for every n:",goodq,"uncovered window lengths",dict(gap),
      "examples",samples,flush=True)

# Exhaustive Boolean mask check, now with both a small-ground P6
# test and a certificate that combines a larger-ground P6 with
# domination on *every* smaller ground.
def idx(s,e,h):
    return 1+e*(s+1)+h
def stars(S,s):
    z=6*(s+1)
    for i in range(4):
        es=[edge(i,j) for j in range(4) if j!=i]
        for pat in (0,1,2,4):
            opts=[]
            for h in range(s+1):
                z+=1
                opts.append(z)
                for k,e in enumerate(es):
                    x=idx(s,e,h)
                    S.add_clause([-z,x if pat>>k&1 else -x])
            S.add_clause(opts)

def inject(S,s,sig):
    for i,j,k in orders:
        for x,y in product(range(2),repeat=2):
            clause=[]
            for e,(p,f),flip in zip((edge(i,j),edge(i,k),edge(j,k)),sig,(x,y,x^y)):
                for mask,sgn in ((p,-1),(f,1)):
                    clause.extend(sgn*idx(s,e,s-h if flip else h) for h in bits(mask))
            S.add_clause(clause)

def sigabc(a,b,c):
    return ((1<<(a+1),1<<a),(0,1<<b),(1<<(c+1),1<<c))

@lru_cache(maxsize=16000)
def guard(s,n,tup):
    F=(1<<(s+1))-1
    for a,b,c in permutations(tup):
        for t in range(s+1):
            # Two disjoint labels and a third using t points of the
            # first and s-t of the second. Enumerate ALL escape overlaps.
            ok=True
            for i in bits(F^a):
                for j in bits(F^b):
                    if not 3*s-n<=i+j<=s:
                        continue
                    L=max(0,i-s+t)+max(0,j-t)
                    H=min(i,t)+min(j,s-t)
                    if ((1<<(H+1))-(1<<L)) & ~c:
                        ok=False
                        break
                if not ok: break
            if ok: return True
    return False

class Find:
    def __init__(self,s):
        self.s = s
        L=[sum(1<<v for v in x) for x in combinations(range(2*s),s)]
        self.L=L
        self.V=np.array(L,dtype=np.uint32)
        self.pop=np.array([i.bit_count() for i in range(1<<(2*s))],dtype=np.uint8)
        self.F=(1<<len(L))-1
        self.rep=[next(i for i,v in enumerate(L) if (v&L[0]).bit_count()==h)
                  for h in reversed(range(s))]
        self.r=lru_cache(3500)(self.row)
    def row(self,m,i):
        cnt=self.pop[self.V & self.L[i]].astype(np.uint32)
        return int.from_bytes(np.packbits(((m>>cnt)&1).astype(np.uint8),
                                          bitorder='little').tobytes(),'little')
    def find(self,g):
        r=self.r
        deadline=min(end,monotonic()+1.3)
        for limit in (4,28,180):
            for i,j,k in orders:
                A,B,C=(g[e] for e in (edge(i,j),edge(i,k),edge(j,k)))
                for y in self.rep:
                    if monotonic()>deadline: return None
                    e=r(A,y)&~r(A,0)
                    f=self.F&~(r(A,0)|r(A,y))
                    gg=self.F&~(r(B,0)|r(B,y))
                    if not (e and f) or gg.bit_count()<2: continue
                    steps=0
                    for iz,z in enumerate(bits(e)):
                        if iz>2*limit: break
                        h=gg&~r(C,z)
                        if h.bit_count()<2: continue
                        for t in bits(f):
                            steps+=1
                            u,v=h&r(C,t),h&~r(C,t)
                            if u and v:
                                labs=[self.L[x] for x in (0,y,z,t,next(bits(u)),next(bits(v)))]
                                w=Counter(sum(((x>>l)&1)<<b for b,x in enumerate(labs))
                                          for l in range(2*self.s))
                                checkw(self.s,w,(A,B,C))
                                sig=[[0,0] for _ in range(3)]
                                for a,b in combinations(range(6),2):
                                    if a//2==b//2: continue
                                    p=((0,1),(0,2),(1,2)).index((a//2,b//2))
                                    sig[p][int(b!=a+1)] |= 1<<(labs[a]&labs[b]).bit_count()
                                return sig
                            if steps>=limit: break
                        if steps>=limit: break

for s in (7,8,9):
    if monotonic()>end-5: break
    tic=monotonic()
    candidates=[]
    F=(1<<(s+1))-1
    with Solver(name='g4') as S:
        stars(S,s)
        for a,b,c in product(range(s),repeat=3):
            w=pairpath(s,a,b,c)
            if w is None: continue
            n=sum(w.values())
            sig=sigabc(a,b,c)
            if n<=2*s:
                if a<=c: inject(S,s,sig)
            else:
                candidates.append((n,a,b,c))
        candidates.sort()
        W=None
        counts=Counter()
        unknown=[]
        exhausted=False
        while monotonic()<end-1 and len(unknown)<5:
            S.conf_budget(30000)
            sat=S.solve_limited()
            if sat is not True:
                exhausted=(sat is False)
                break
            m=set(v for v in S.get_model() if v>0)
            g=tuple(sum(1<<h for h in range(s+1) if idx(s,e,h) in m) for e in range(6))
            best=None
            for n,a,b,c in candidates:
                for i,j,k in orders:
                    es=(edge(i,j),edge(i,k),edge(j,k))
                    A,B,C=(g[e] for e in es)
                    if (A>>a)&3==2 and not (B>>b)&1 and (C>>c)&3==2:
                        best=(n,a,b,c,es)
                        break
                if best: break
            guarded=None
            if best:
                n,a,b,c,es=best
                for i in range(4):
                    star=[e for e in range(6) if i in E[e]]
                    if guard(s,n-1,tuple(sorted(g[e] for e in star))):
                        guarded=star
                        break
            if guarded is not None:
                checkw(s,pairpath(s,a,b,c),tuple(g[e] for e in es))
                literals=[(e,h,-1) for e in guarded for h in bits(g[e])]
                for e,(p,f) in zip(es,sigabc(a,b,c)):
                    literals.extend((e,h,-1) for h in bits(p))
                    literals.extend((e,h,1) for h in bits(f))
                for perm in permutations(range(4)):
                    S.add_clause([sg*idx(s,edge(perm[E[e][0]],perm[E[e][1]]),h)
                                  for e,h,sg in literals])
                counts["dom plus larger P6"]+=1
            else:
                if W is None: W=Find(s)
                sig=W.find(g)
                if sig:
                    inject(S,s,sig)
                    counts["additional small-ground P6"]+=1
                else:
                    unknown.append((g,best and best[0]))
                    for p in permutations(range(4)):
                        S.add_clause([(-1 if g[e]>>h&1 else 1)*
                                      idx(s,edge(p[i],p[j]),h)
                                      for e,(i,j) in enumerate(E) for h in range(s+1)])
        print("s",s,"small-ground elementary paths preblocked; refinements",dict(counts),
              "exhausted",exhausted,"uncertified (mask tuple, elementary P6 support)",
              unknown,"seconds",round(monotonic()-tic,2),flush=True)
        if W: W.r.cache_clear()
        if not exhausted or unknown: break
```
