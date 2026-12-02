```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
from operator import or_
from time import monotonic

def bits(x):
    while x:
        p = x & -x
        yield p.bit_length()-1
        x ^= p

def rot(x,t,n):
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

def patterns(n):
    # For two cyclic runs, reflection and rotation let us order both
    # run lengths and both gap lengths independently.
    for k in range(4,n-1):
        for a in range(1,k//2+1):
            for g in range(1,(n-k)//2+1):
                yield ((1<<a)-1) | (((1<<(k-a))-1) << (a+g))

def local(U,H,e,n,stats):
    # D_i = U \ M_i; compatibility means D_i union D_j lies in a hole H_t.
    # A D_i contained in just one hole forces every branch into that star.
    sig = defaultdict(int)
    for j,h in enumerate(H):
        d = (h-1)&h
        while d:
            sig[d] |= 1<<j
            d = (d-1)&h
    D = sorted((d for d,s in sig.items() if s.bit_count()>=2),
               key=lambda d:(-d.bit_count(),d))
    # For e<=3, every proper D_i has size at most two. Its nonempty
    # submasks are its points, plus one distinct item if it is a pair.
    cover = [d | ((1<<(n+i)) if d.bit_count()==2 else 0)
             for i,d in enumerate(D)]
    goal = 1<<e
    if 1+reduce(or_,cover,0).bit_count()<=goal:
        return
    stats["passed_union_bound"] += 1
    adj = [sum(1<<j for j in range(i+1,len(D))
               if sig[d]&sig[D[j]] and d&~D[j] and D[j]&~d)
           for i,d in enumerate(D)]

    def dfs(P,covered,path):
        stats["nodes"] += 1
        if 1+covered.bit_count()>goal:
            return [U^D[i] for i in path]
        if len(path)==13 or not P:
            return
        if 1+reduce(or_,(cover[j] for j in bits(P)),covered).bit_count()<=goal:
            return
        while P:
            p = P&-P
            P ^= p
            i = p.bit_length()-1
            win = dfs(P&adj[i],covered|cover[i],path+(i,))
            if win is not None:
                return win
    return dfs((1<<len(D))-1,0,())

def test(n,b,stats):
    T = [rot(b,t,n) for t in range(n)]
    by_extra = defaultdict(list)
    for s in set(T):
        x = s&~b
        if x.bit_count()<=3:
            by_extra[x].append(s)
    # Anchor one used shift at zero. Enumerate every possible union U of
    # witnessing translates with |U|-|B|<=3, not just Fano configurations.
    Z = {0}
    for x in sorted(by_extra,key=int.bit_count):
        if not x:
            continue
        if x.bit_count()==3:
            Z.add(x)
        else:
            Z.update([p|x for p in Z if (p|x).bit_count()<=3])
    for v in Z:
        e = v.bit_count()
        if e<2:
            continue
        U = b|v
        H = []
        w = v
        while True:
            H.extend(U^s for s in by_extra.get(w,()))
            if not w:
                break
            w = (w-1)&v
        stats["envelopes_"+str(e)] += 1
        if len(H)<=2:
            continue
        stats["at_least_3_shifts"] += 1
        M = local(U,H,e,n,stats)
        if M is None:
            continue
        rows = []
        shrunk = [0]*len(M)
        for i,m in enumerate(M):
            row = []
            for j in range(i+1,len(M)):
                t = next(t for t,s in enumerate(T) if not s&~(m&M[j]))
                row.append(t)
                shrunk[i] |= T[t]
                shrunk[j] |= T[t]
            rows.append(row)
        N = sum((-1)**(z+1)*(1<<(n-reduce(or_,J,0).bit_count()))
                for z in range(1,len(M)+1) for J in combinations(shrunk,z))
        assert N > 1<<(n-b.bit_count())
        print("COUNTEREXAMPLE",dict(n=n,B=list(bits(b)),upper_rows=rows,
              M=[list(bits(m)) for m in shrunk],N=N,star=1<<(n-b.bit_count())),
              flush=True)
        raise SystemExit

end = monotonic()+243
tot = Counter()
for n in range(24,101):
    st = Counter()
    complete = True
    for b in patterns(n):
        if monotonic()>=end:
            complete = False
            break
        test(n,b,st)
        st["patterns"] += 1
    tot.update(st)
    if n%5==0 or not complete or n==100:
        print("through n",n,"last order complete",complete,
              "last order patterns",st["patterns"],"cumulative",dict(tot),flush=True)
    if not complete:
        break
```
