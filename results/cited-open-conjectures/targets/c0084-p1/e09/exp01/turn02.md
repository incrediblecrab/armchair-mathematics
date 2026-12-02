```python
from functools import cache, lru_cache
from collections import Counter, defaultdict

if "base_pairs" not in globals():
    P, L, R, up = [(1,1,1,1)], [0], [[-1]*4], [set()]
    ids = {P[0]: 0}
    def step(v,s):
        u = R[v][s]
        if u != -1: return u
        a,b,c,d = P[v]
        if s == 0: p = (-a,b+a,c+a,d+a)
        elif s == 1: p = (a+b,-b,c+b,d+b)
        elif s == 2: p = (a+c,b+c,-c,d)
        else: p = (a+d,b+d,c,-d)
        u = ids.get(p)
        if u is None:
            u = ids[p] = len(P)
            P.append(p)
            L.append(L[v]+(1 if P[v][s]>0 else -1))
            R.append([-1]*4)
            up.append(set())
        R[v][s],R[u][s] = u,v
        return u
    def elem(q):
        v = 0
        for c in q: v = step(v,ord(c)-97)
        return v
    @cache
    def last(v):
        return next(i for i in range(4) if P[v][i]<0)
    @cache
    def word(v):
        if not v: return ""
        s = last(v)
        return word(step(v,s))+chr(97+s)
    def maximal(v):
        return P[v][2]<0 and P[v][3]<0
    def le(x,y):
        while x and L[x]<=L[y]:
            s = last(y)
            y = step(y,s)
            if P[x][s]<0: x = step(x,s)
        return x==0
    @cache
    def down(v):
        if not v: return ()
        s = last(v)
        h = step(v,s)
        out = (h,)+tuple(step(k,s) for k in down(h))
        assert len(set(out))==L[v] and all(L[k]<L[v] for k in out)
        return out
    @lru_cache(256)
    def ideal(v):
        if not v: return frozenset([0])
        s = last(v)
        A = ideal(step(v,s))
        return A.union(step(k,s) for k in A if P[k][s]>0)
    indexed = set()
    def graph(t):
        A = ideal(t)
        for k in A.difference(indexed):
            for h in down(k): up[h].add(k)
        indexed.update(A)
        return A
    def degree(v,A):
        return L[v]+len(up[v]&A)
    def eligible(x,A):
        return {v for v in up[x]&A if maximal(v)}
    @cache
    def upper(v):
        out = {step(v,s) for s in range(4) if P[v][s]>0}
        for s in range(4):
            if P[v][s]<0:
                out.update(step(h,s) for h in upper(step(v,s)) if P[h][s]>0)
        return frozenset(out)
    @cache
    def mupper(v):
        m = step(step(v,3),2)
        return frozenset(step(step(h,2),3) for h in upper(m)
                         if P[h][2]>0 and P[h][3]>0)
    swaps = [str.maketrans("abcd",t) for t in ("abcd","bacd","abdc","badc")]
    def orbit(v):
        return {elem(word(v).translate(tr)) for tr in swaps}
    def fixed(v):
        return elem(word(v).translate(swaps[2]))==v
    B = orbit(elem("abc"*4+"d"))
    for _ in range(2):
        B |= {h for v in B for h in mupper(v)} | {
            h for v in B for h in down(v) if L[h]+1==L[v] and maximal(h)}
    assert len(B)==528
    base_pairs = []
    for t in sorted({min(orbit(v),key=word) for v in B},key=word):
        if fixed(t): continue
        A = graph(t)
        pos = {k for k in A if maximal(k) and degree(k,A)>L[t]}
        for x in A:
            if maximal(x) and degree(x,A)==L[t]:
                Y = eligible(x,A)&pos
                if len(Y)==1:
                    y = next(iter(Y))
                    if L[y]==L[x]+3: base_pairs.append((t,x,y))

assert len(base_pairs)==48 and sum(len(orbit(t)) for t,x,y in base_pairs)==192
seeds = defaultdict(list)
for t,x,y in base_pairs: seeds[t].append((x,y))
print("seeds (canonical top : sources):",
      [(word(t),sorted(word(x) for x,y in a)) for t,a in sorted(seeds.items(),key=lambda i:word(i[0]))],
      flush=True)

previous = set(B)
for n in range(4,18):
    for direction in (1,-1):
        p = "".join("abc"[(2+(i-n+1)*direction)%3] for i in range(n))
        previous.update(orbit(elem(p+"d")))
        for cut in range(n):
            u = elem(p[:cut]+"d"+p[cut:]+"d")
            if L[u]==n+2: previous.update(orbit(u))
previous.update(orbit(elem("bcabcabcabcabdc")))
@cache
def excluded(u):
    return u in previous or (L[u]<=22 and fixed(u))

def nextlayer(layer):
    return {u for v in layer for u in mupper(v)}

counts = {r:Counter() for r in (1,2,3)}
jumpdist = Counter()
samples = {}
distinct = defaultdict(set)
def run_seed(t,x,y,levels):
    A = graph(t)
    old = eligible(x,A)
    watch = (x,y,*sorted(old-{y}))
    assert x in A and le(x,y) and degree(x,A)==L[t]
    assert [v for v in watch if degree(v,A)>L[t]]==[y]
    for r in (1,2,3):
        target = L[t]+r
        C = counts[r]
        C['seed-top trials before pruning'] += len(levels[r])
        C['outside radius two'] += sum(u not in B for u in levels[r])
        C['outside exclusions'] += sum(not excluded(u) for u in levels[r])
        layer = clean = {t}
        for j in range(1,r+1):
            candidates = nextlayer(layer)
            clean_children = nextlayer(clean)
            keep,clean_keep = set(),set()
            for u in candidates:
                if j==r and excluded(u): continue
                I = graph(u)
                if j<r:
                    ds = [degree(v,I) for v in watch]
                    if max(ds)<=target:
                        keep.add(u)
                        if u in clean_children and max(ds)==L[u]: clean_keep.add(u)
                    continue
                C['finals reached outside exclusions'] += 1
                if any(degree(v,I)>target for v in watch): continue
                assert all(degree(v,I)==L[u]==target for v in watch)
                C['old equalities'] += 1
                new = eligible(x,I)-old
                assert len(new)<=r
                witnesses = sorted((v for v in new if degree(v,I)>target),
                                   key=lambda v:(L[v],word(v)))
                # This scan does not use eligibility or the witness list.
                interval = [v for v in I if le(x,v)]
                z = next((v for v in interval if degree(v,I)>target),None)
                case = ('regular' if z is None else
                        'replacement' if witnesses else 'HIT')
                assert not witnesses or z is not None
                C[case] += 1
                if u not in clean_children: C['needed nonzero intermediate: '+case] += 1
                distinct[r,case].add((u,x))
                if witnesses:
                    jumpdist[r,L[witnesses[0]]-L[x],len(witnesses)] += 1
                if (r,case) not in samples or case=='HIT':
                    samples[r,case] = {
                        'w':word(t),'x':word(x),'old witness':(word(y),degree(y,A)),
                        'U':word(u),'ell(U)':L[u],'d_U(x)':degree(x,I),
                        'interval size':len(interval),
                        'z':None if z is None else (word(z),degree(z,I)),
                        'eligible (word,degree,new)':sorted(
                            (word(v),degree(v,I),v in new) for v in old|new)}
                if case=='HIT':
                    print("HIT",samples[r,case],flush=True)
                    return True
            layer,clean = keep,clean_keep
    return False

done = 0
for t in sorted(seeds,key=lambda v:(L[v],word(v))):
    levels = [{t}]
    for _ in range(3): levels.append(nextlayer(levels[-1]))
    for x,y in sorted(seeds[t],key=lambda p:word(p[0])):
        if run_seed(t,x,y,levels): break
        done += 1
    else:
        if done%5==0 or done==48:
            print("completed seeds",done,"cumulative outcomes",
                  [(r,counts[r]['old equalities'],counts[r]['replacement'],counts[r]['regular'])
                   for r in (1,2,3)],flush=True)
        continue
    break
print("completed",done,"of",len(base_pairs))
for r in (1,2,3): print("gain",r,dict(counts[r]))
print("distinct surviving (U,x) per gain and outcome before diagram expansion:",
      {k:len(v) for k,v in sorted(distinct.items())})
print("replacement histogram (gain,smallest positive jump,number of positive eligible endpoints):",
      sorted(jumpdist.items()))
for k,s in sorted(samples.items()): print("example",k,s)
```
