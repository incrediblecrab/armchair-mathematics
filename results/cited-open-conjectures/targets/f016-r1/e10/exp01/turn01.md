```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb

def determinant(lengths):
    d = [1]
    for l in lengths:
        d = [x-y for x, y in zip(d+[0]*l, [0]*l+d)]
    return d

def test(h, r):
    H = 1 << h
    n = 2*H
    K = 4*n
    order = 2*H*H
    G = list(product(range(H), range(H), range(2)))
    perms = []
    cycles = []
    for a,b,c in G:
        p = tuple(2*((i//2)^a) + ((i&1)^(((b&(i//2)).bit_count()+c)&1))
                  for i in range(n))
        perms.append(p)
        seen = set()
        cy = []
        for i in range(n):
            if i not in seen:
                mask = 0
                while i not in seen:
                    seen.add(i)
                    mask |= 1 << i
                    i = p[i]
                cy.append((mask, mask.bit_count()))
        cycles.append(cy)
    assert len(set(perms)) == order
    assert {l for cy in cycles for _,l in cy} == {1,2,4}
    types = [tuple(sorted(l for _,l in cy)) for cy in cycles]

    unseen = {sum(1<<i for i in s) for s in combinations(range(n),r)}
    orbits, shadows = [], []
    raw = Counter()
    while unseen:
        C = min(unseen)
        support = [i for i in range(n) if C>>i & 1]
        O = sorted({sum(1<<p[i] for i in support) for p in perms})
        unseen.difference_update(O)
        raw[len(O)] += 1
        shadow = {B ^ (1<<i) for B in O for i in range(n) if B>>i & 1}
        if len(shadow) == r*len(O):
            orbits.append(O)
            shadows.append(shadow)
    adj = [sum(1<<j for j,S in enumerate(shadows) if i!=j and S & shadows[i])
           for i in range(len(orbits))]
    full = (1<<len(orbits))-1
    @cache
    def families(A):
        if not A:
            return 1
        v = (A & -A).bit_length()-1
        B = A ^ (1<<v)
        return families(B) + families(B & ~adj[v])

    @cache
    def part(lengths):
        v = [1]+[0]*(r*K)
        for l in lengths:
            for j in range(l,len(v)):
                v[j] += v[j-l]
        return v

    @cache
    def D(L):
        return tuple(determinant(L))

    def numerator(F,L):
        return tuple(sum(d*F[k-4*j] for j,d in enumerate(D(L)) if d and 4*j<=k)
                     for k in range(K+1))

    @cache
    def uncut(L):
        p = part(L)
        return tuple(sum(d*p[r*m-(m+1)*j] for j,d in enumerate(D(L))
                         if d and r*m >= (m+1)*j) for m in range(K+1))

    @cache
    def rawloss(L,I):
        rest = list(L)
        for l in I:
            rest.remove(l)
        x,y = part(I),part(tuple(rest))
        f = [0]
        for s in range(K):
            f.append(f[-1]+x[s]*y[s])
        return tuple(f)

    @cache
    def loss(L,I):
        return numerator(rawloss(L,I),L)

    def multiplicities(rows):
        v = [[x+y for x,y in zip(rows[j],rows[j+1])] for j in range(0,order,2)]
        step = 1
        while step < len(v):
            for i in range(0,len(v),2*step):
                for j in range(i,i+step):
                    x,y = v[j],v[j+step]
                    v[j] = [s+t for s,t in zip(x,y)]
                    v[j+step] = [s-t for s,t in zip(x,y)]
            step *= 2
        v.append([H*(x-y) for x,y in zip(rows[0],rows[1])])
        assert all(x%order==0 for row in v for x in row)
        return [[x//order for x in row] for row in v]

    base = multiplicities([numerator(uncut(L),L) for L in types])
    weights = []
    splitdata = []
    for O in orbits:
        rows, splits = [], []
        for cy,L in zip(cycles,types):
            cnt = Counter(tuple(sorted(l for mask,l in cy if B & mask))
                          for B in O if all((B & mask) in (0,mask) for mask,l in cy))
            splits.append(cnt)
            row = [0]*(K+1)
            for I,times in cnt.items():
                row = [x+times*y for x,y in zip(row,loss(L,I))]
            rows.append(row)
        weights.append(multiplicities(rows))
        splitdata.append(splits)

    top = max(k for k in range(K+1) if any(v[k] for v in base))
    stats = Counter()
    core = [None,None]
    least = None
    for ch,row in enumerate(base):
        for k,bv in enumerate(row):
            w = [v[ch][k] for v in weights]
            A = sum(1<<i for i,x in enumerate(w) if x>0)
            upper = sum(max(0,x) for x in w)
            gap = bv - upper
            if gap < 0:
                stats["optimization_needed"] += 1
                @cache
                def best(S):
                    if not S:
                        return 0,0
                    i = max((i for i in range(len(w)) if S>>i & 1),
                            key=lambda j:(adj[j]&S).bit_count())
                    B = S ^ (1<<i)
                    x,mask = best(B & ~adj[i])
                    return max(best(B),(x+w[i],mask | (1<<i)))
                opt,sel = best(A)
                best.cache_clear()
                gap = bv-opt
                if gap < 0:
                    print("CANDIDATE",h,r,"k",k,"char",ch,"multiplicity",gap,
                          "deleted orbit representatives",
                          [hex(O[0]) for i,O in enumerate(orbits) if sel>>i&1],
                          flush=True)
                    return
            least = gap if least is None else min(least,gap)
            if 5 <= k <= top-4:
                j = int(ch==H*H)
                item = (gap,k,ch,bv,upper)
                if core[j] is None or item < core[j]:
                    core[j] = item
    print("h,r",h,r,"raw orbits by size",dict(sorted(raw.items())),
          "admissible orbits by size",dict(sorted(Counter(map(len,orbits)).items())),
          "conflict edges",sum(x.bit_count() for x in adj)//2,
          "families incl empty",families(full),"uncut top",top,
          "pairs checked",(H*H+1)*(K+1),"optimized",stats["optimization_needed"],
          "global lower bound",least,
          "core minima (bound,k,char,uncut,sum-positive)",core, flush=True)

    if h==2 and r==4:
        chosen = []
        for i in range(len(orbits)):
            if all(not (adj[i]>>j & 1) for j in chosen):
                chosen.append(i)
        cuts = [C for i in chosen for C in orbits[i]]
        def direct(cy,m):
            lens = [l for _,l in cy]
            tests = [tuple((C & mask).bit_count() for mask,_ in cy) for C in cuts]
            total = 0
            for z in product(range(m+1),repeat=len(cy)):
                if sum(map(int.__mul__,lens,z)) != r*m:
                    continue
                if all(sum(map(int.__mul__,a,z)) <= (r-1)*m for a in tests):
                    total += 1
            return total
        hist = Counter()
        traces = []
        for j,(cy,L) in enumerate(zip(cycles,types)):
            f1,f5 = [direct(cy,m) for m in (1,5)]
            for m,actual in ((1,f1),(5,f5)):
                predicted = uncut(L)[m] - sum(times*rawloss(L,I)[m] for i in chosen
                                              for I,times in splitdata[i][j].items())
                assert actual == predicted
            t5 = f5-L.count(1)*f1
            hist[(f1,f5,t5)] += 1
            traces.append([t5])
        direct_mult = [row[0] for row in multiplicities(traces)]
        assert direct_mult == [row[5]-sum(weights[i][ch][5] for i in chosen)
                               for ch,row in enumerate(base)]
        print("direct example: bit index=2*x+y; deleted orbit reps",
              [hex(orbits[i][0]) for i in chosen],"deleted corners",len(cuts),
              "(F1,F5,T5): frequency",dict(hist),"q^5 multiplicities",direct_mult,
              flush=True)

for h,r in product((2,3),(3,4)):
    test(h,r)
```
