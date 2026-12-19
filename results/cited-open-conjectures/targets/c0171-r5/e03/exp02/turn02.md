```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import isqrt
import sympy as sp

Q = 10**22

@lru_cache(None)
def bounds(p):
    a = isqrt(Q*Q//p)
    return a, a + (a*a*p != Q*Q)

def score(P,r):
    P = tuple(sorted(P))
    return (sum(bounds(p)[0] for p in P)-r*Q,
            sum(bounds(p)[1] for p in P)-r*Q, P, r)

@lru_cache(None)
def exact(P,r):
    return sum(k/sp.sqrt(p) for p,k in Counter(P).items())-r

def cmp(x,y):
    if x[1] < y[0]: return -1
    if y[1] < x[0]: return 1
    if x[2:] == y[2:]: return 0
    return int(sp.sign(sp.simplify(exact(*x[2:])-exact(*y[2:]))))

def bits(s):
    while s:
        b = s & -s
        yield b
        s -= b

def bfs(A,i):
    seen = f = 1 << i
    full = (1 << len(A))-1
    e = 0
    while seen != full:
        g = 0
        for b in bits(f):
            g |= A[b.bit_length()-1]
        f = g & ~seen
        assert f
        seen |= f
        e += 1
    return e,f

def graph(n,E):
    A = [0]*n
    for u,v in E:
        assert u!=v and not (A[u]>>v)&1
        A[u] |= 1<<v
        A[v] |= 1<<u
    return A

def covers(rows):
    clauses = []
    for c in sorted(set(rows),key=lambda x:(x.bit_count(),x)):
        if not any((c&t)==t for t in clauses):
            clauses.append(c)
    def walk(s,ban):
        opts = [c & ~ban for c in clauses if not c&s]
        if not opts:
            if all(any((c&s)==b for c in clauses) for b in bits(s)):
                yield s
            return
        c = min(opts,key=int.bit_count)
        for b in bits(c):
            yield from walk(s|b,ban)
            ban |= b
    yield from walk(0,0)

zero,one = score((),0),score((),-1)
stats = Counter()
ranks = Counter()
mincore = minaug = mincost = None
rec = cheap = None

# A cyclically ordered set of h terminals, with arbitrary connected
# simple chord graph on ALL terminals, >=4 chords and >=3 fan hubs.
# Vary each intervening rim length independently. This permits chords
# of arbitrary span within the tested orders, including crossing fans.
for h in (4,5):
    pairs = list(combinations(range(h),2))
    sym = []
    for sgn in (1,-1):
        for off in range(h):
            v = tuple((off+sgn*i)%h for i in range(h))
            # arc i -> i+1 maps to arc indexed by its forward start
            a = tuple(v[i] if sgn==1 else v[(i+1)%h] for i in range(h))
            sym.append((v,a,sgn==1))
    lengths = set(product(range(1,6),repeat=h))
    for rest in product((1,2,3),repeat=h-1):
        for i in range(h):
            for long in (8,9,16,17):
                lengths.add(rest[:i]+(long,)+rest[i:])
    lengths = sorted(lengths)
    local = Counter()
    for k in range(4,len(pairs)+1):
        for C in combinations(pairs,k):
            deg = Counter(i for uv in C for i in uv)
            if len(deg)!=h or sum(deg[i]>=2 for i in range(h))<3:
                continue
            B = graph(h,C)
            seen = 1
            while True:
                more = seen
                for b in bits(seen):
                    more |= B[b.bit_length()-1]
                if more==seen: break
                seen = more
            if seen != (1<<h)-1: continue
            stabilizer = []
            for v,a,rot in sym:
                img = tuple(sorted(tuple(sorted((v[i],v[j]))) for i,j in C))
                if img < C: break
                if img == C and a!=tuple(range(h)):
                    stabilizer.append((a,rot))
            else:
                D = [2+deg[i] for i in range(h)]
                chordP = [D[i]*D[j] for i,j in C]
                mustsub = [i for i in range(h)
                           if tuple(sorted((i,(i+1)%h))) in C]
                r_ch = min(bfs(B,i)[0] for i in range(h))
                for ls in lengths:
                    if any(ls[i]==1 for i in mustsub): continue
                    if any((u:=tuple(ls[i] for i in a))<ls or (rot and u==ls)
                           for a,rot in stabilizer): continue
                    n = sum(ls)
                    local["cores"] += 1
                    P = chordP.copy()
                    for i,l in enumerate(ls):
                        j=(i+1)%h
                        if l==1:
                            P.append(D[i]*D[j])
                        else:
                            P.extend((2*D[i],2*D[j]))
                            P.extend([4]*(l-2))
                    # An old chord center reaches every terminal within
                    # r_ch, and every rim point is <= floor(max(ls)/2)
                    # from a terminal. Prune with an integer lower bound.
                    ub = r_ch + max(ls)//2
                    if sum(bounds(p)[0] for p in P) >= (ub+1)*Q:
                        local["pruned_by_hub_center"] += 1
                        continue
                    pos=[0]
                    for l in ls[:-1]: pos.append(pos[-1]+l)
                    E = [(i,(i+1)%n) for i in range(n)]
                    E += [(pos[i],pos[j]) for i,j in C]
                    A=graph(n,E)
                    ef=[bfs(A,i) for i in range(n)]
                    r=min(e for e,f in ef)
                    core=score(P,r)
                    if cmp(core,zero)<0:
                        print("NEGATIVE BARE CORE",h,ls,C,r,Counter(P),flush=True)
                        raise SystemExit
                    if cmp(core,one)>=0: continue
                    local["survivors"] += 1
                    ranks[k+1] += 1
                    centers=tuple(i for i,(e,f) in enumerate(ef) if e==r)
                    local["proper_center_set"] += (len(centers)<n)
                    if mincore is None or cmp(core,mincore)<0: mincore=core
                    d=[a.bit_count() for a in A]
                    assert sorted(P)==sorted(d[i]*d[j] for i,j in E)
                    opt=None
                    for s in covers([ef[i][1] for i in centers]):
                        local["minimal_covers"] += 1
                        S=tuple(b.bit_length()-1 for b in bits(s))
                        dn=[x+((s>>i)&1) for i,x in enumerate(d)]
                        aug=score([dn[i]*dn[j] for i,j in E]+[dn[i] for i in S],r+1)
                        if opt is None or cmp(aug,opt)<0:
                            opt,ss=aug,S
                    assert opt is not None
                    local["cost_below_one"] += (cmp(opt,core)<0)
                    # opt-core+1 is the actual cost L.
                    lo,hi=opt[0]-core[1]+Q,opt[1]-core[0]+Q
                    if mincost is None or lo<=mincost[1]:
                        cost=sp.expand(exact(*opt[2:])-exact(*core[2:])+1)
                        if mincost is None or hi<mincost[0] or sp.sign(cost-mincost[2])==-1:
                            mincost=(lo,hi,cost)
                            cheap=(h,ls,C,ss,r,centers,exact(*core[2:]))
                    if minaug is None or cmp(opt,minaug)<0:
                        augE=E+[(v,n+j) for j,v in enumerate(ss)]
                        AA=graph(n+len(ss),augE)
                        ecc=[bfs(AA,i)[0] for i in range(len(AA))]
                        dd=[a.bit_count() for a in AA]
                        assert min(ecc)==r+1
                        assert score([dd[i]*dd[j] for i,j in augE],min(ecc))==opt
                        minaug=opt
                        rec=dict(h=h,ls=ls,chords=C,support_on_numbered_rim=ss,
                                 r=r,centers=centers,core_products=dict(Counter(P)),
                                 augmented_ecc=ecc,augmented_products=dict(Counter(opt[2])))
                        if cmp(opt,zero)<0:
                            print("COUNTEREXAMPLE",rec,exact(*opt[2:]),flush=True)
                            raise SystemExit
    stats.update(local)
    print("terminals",h,dict(local),flush=True)
print("TOTAL",dict(stats),"survivors_by_rank",dict(ranks))
if minaug is not None:
    print("minimum old gap",exact(*mincore[2:]))
    print("minimum augmented gap",exact(*minaug[2:]),rec)
    print("minimum feasible L",mincost[2],"witness",cheap)
```
