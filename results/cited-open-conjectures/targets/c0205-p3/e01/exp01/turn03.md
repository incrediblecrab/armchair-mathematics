```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
from random import Random
from pysat.solvers import Solver

V = tuple(range(8))
E = tuple((u, v) for u in V for v in V if u != v)
eid = {e:i for i,e in enumerate(E)}
ALL = (1 << 56) - 1
rows = [sum(1 << i for i,(u,v) in enumerate(E) if u == x) for x in V]
cols = [sum(1 << i for i,(u,v) in enumerate(E) if v == x) for x in V]
rng = Random(1497903)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def setup(q):
    I = (0,1,2)
    O = tuple(range(q)) + tuple(range(3,6-q))
    groups = tuple(tuple(sorted(g)) for g in
                   (set(I)-set(O), set(O)-set(I), set(I)&set(O), set(V)-set(I)-set(O)))
    masks = rows + cols
    seam = [int(x in O) for x in V] + [int(x in I) for x in V]
    cuts = set()
    for b in range(1,256):
        U = set(bits(b))
        B = set(V)-U
        for P,rev in ((O,False),(I,True)):
            t = len(U.intersection(P))
            if t < 3:
                for S in combinations(sorted(B),2-t):
                    cuts.add(sum(1 << eid[(v,u) if rev else (u,v)]
                                 for u in U for v in B.difference(S)))
    C = []
    for c in sorted(cuts,key=lambda c:(c.bit_count(),c)):
        if not any(d & c == d for d in C):
            C.append(c)
    cover = [sum(1 << j for j,c in enumerate(C) if c >> i & 1) for i in range(56)]
    return I,O,groups,masks,seam,C,cover

def show(g,I,O):
    return ([sum(1 << v for v in V if v!=u and g >> eid[u,v] & 1) for u in V],
            [((g&cols[x]).bit_count()+(x in I),(g&rows[x]).bit_count()+(x in O)) for x in V])

def greedy(C,cover,I,O):
    need = (1 << len(C))-1
    best, pool = 9, []
    hist = Counter()
    for t in range(6000):
        order = list(range(56))
        if t < 2000:
            rng.shuffle(order)
        else:
            p = rng.choice(pool)
            off = list(bits(ALL^p))
            rng.shuffle(off)
            n = rng.randint(2,min(len(off),16))
            mix = list(bits(p)) + off[:n]
            rng.shuffle(mix)
            order = off[n:] + mix
        suf = [0]*57
        for j in range(55,-1,-1):
            suf[j] = suf[j+1] | cover[order[j]]
        g = h = 0
        for j,i in enumerate(order):
            if h | suf[j+1] != need:
                g |= 1 << i
                h |= cover[i]
        s = sum((g&rows[x]).bit_count()+(x in O)==3 and
                (g&cols[x]).bit_count()+(x in I)==3 for x in V)
        hist[s] += 1
        if s < best:
            best,pool = s,[g]
        elif s == best and len(pool)<100 and g not in pool:
            pool.append(g)
        if not best:
            break
    return hist,pool[0]

def profiles(groups,target,restricted):
    alphabet = (0,1,2,3) if target else (1,2,3)
    flip = (0,2,1,3)
    for p in product(*(combinations_with_replacement(alphabet,len(G)) for G in groups)):
        if sum(a.count(0) for a in p)>target:
            continue
        if restricted:
            counts = tuple(sum(s>=2 for s in a) for a in p)
            if counts not in ((0,0,0,0),(2,3,0,2)):
                continue
        else:
            rev = tuple(tuple(sorted(flip[s] for s in a)) for a in (p[1],p[0],p[2],p[3]))
            if rev < p:
                continue
        yield p

def solve_profile(p,groups,masks,seam,C,budget):
    role = [None]*8
    for G,a in zip(groups,p):
        for x,s in zip(G,a):
            role[x]=s
    high = [bool(s&2) for s in role] + [bool(s&1) for s in role]
    need = [3+int(h)-d for h,d in zip(high,seam)]
    heavy = sum(1 << i for i,(u,v) in enumerate(E) if high[u] and high[8+v])
    allowed, forced = ALL, 0
    while True:
        before = (allowed,forced)
        for mask,t,h in zip(masks,need,high):
            a,f = allowed&mask,forced&mask
            if a.bit_count()<t or (not h and f.bit_count()>t):
                return "prop",None
            if a.bit_count()==t:
                forced |= a
            if not h and f.bit_count()==t:
                allowed &= ~(a^f)
        if forced & ~allowed:
            return "prop",None
        live = heavy & allowed
        poss = {}
        support = 0
        for c in C:
            if not c & allowed:
                return "prop",None
            z = live & c
            f = forced & c
            if f:
                z &= f if f & (f-1)==0 else 0
            if not z:
                continue
            # A private cut contains exactly one selected arc. Even taking
            # every allowed arc outside it, that one arc must repair every
            # unsatisfied degree lower bound.
            outside = allowed & ~c
            for mask,t in zip(masks,need):
                delta = t-(outside&mask).bit_count()
                if delta>0:
                    z = z&mask if delta==1 else 0
                    if not z:
                        break
            if z:
                poss[c]=z
                support |= z
        allowed &= ~(live & ~support)
        if forced & ~allowed:
            return "prop",None
        if before==(allowed,forced):
            break

    F = [[i+1] for i in bits(forced)] + [[-i-1] for i in bits(ALL^allowed)]
    for c in C:
        if not c & forced:
            F.append([i+1 for i in bits(c&allowed)])
    for mask,t,h in zip(masks,need,high):
        a = list(bits(mask&allowed&~forced))
        t -= (mask&forced).bit_count()
        if t>0:
            F.extend([i+1 for i in sub] for sub in combinations(a,len(a)-t+1))
        if not h:
            F.extend([-i-1 for i in sub] for sub in combinations(a,t+1))
    w = 56
    private = [[] for _ in E]
    for c,z in poss.items():
        for i in bits(z):
            w += 1
            private[i].append(w)
            F.extend([-w,-j-1] for j in bits(c&allowed&~(1<<i)))
    for i in bits(allowed&heavy):
        F.append([-i-1,*private[i]])
    with Solver(name="m22",bootstrap_with=F) as solver:
        solver.conf_budget(budget)
        res=solver.solve_limited()
        if res is None:
            return "deferred",None
        if not res:
            return "unsat",None
        model=set(solver.get_model())
        g=sum(1<<i for i in range(56) if i+1 in model)
    assert all(c&g for c in C)
    assert all(any(c&g==1<<i for c in C) for i in bits(g))
    assert all(((g&m).bit_count()+d>=4)==h for m,d,h in zip(masks,seam,high))
    return "sat",g

for q,target,limit in ((1,0,68),(2,0,68),(3,0,68),(0,1,65)):
    start=monotonic()
    I,O,G,M,D,C,cover=setup(q)
    if q:
        hist,g=greedy(C,cover,I,O)
        print("overlap, outputs, greedy histogram, best (rows,degrees):",
              q,O,dict(sorted(hist.items())),show(g,I,O),flush=True)
        if min(hist)==0:
            break
    cases=list(profiles(G,target,not q))
    counts=Counter()
    left=cases
    found=False
    for budget in (1200,12000,60000):
        pending=[]
        for j,p in enumerate(left):
            if monotonic()-start>limit:
                pending.extend(left[j:])
                break
            status,g=solve_profile(p,G,M,D,C,budget)
            if status=="deferred":
                pending.append(p)
            else:
                counts[status]+=1
            if status=="sat":
                print("SAT overlap, target, groups, profile, (rows,degrees):",
                      q,target,G,p,show(g,I,O),flush=True)
                found=True
                break
        left=pending
        if found or not left or monotonic()-start>limit:
            break
    print("overlap,target,cuts,role profiles,decided,pending,seconds:",
          q,target,len(C),len(cases),dict(counts),len(left),round(monotonic()-start,2),
          flush=True)
    if left:
        print("first unresolved profiles:",left[:6],flush=True)
    if found:
        break
```
