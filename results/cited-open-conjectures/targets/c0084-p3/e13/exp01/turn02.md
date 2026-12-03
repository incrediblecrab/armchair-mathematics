```python
from functools import cache
from collections import Counter
from types import SimpleNamespace
import gc

# Independent recount: use affine windows for the source and integer
# simple-root matrices for each target, not Dynkin labels of rho.
def engine(identity, multiply, descents):
    states = [identity]
    ids = {identity: 0}

    @cache
    def step(v, s):
        q = multiply(states[v], s)
        t = ids.get(q)
        if t is None:
            t = ids[q] = len(states)
            states.append(q)
        return t

    @cache
    def desc(v):
        return descents(states[v])

    @cache
    def word(v):
        if not v:
            return ()
        s = desc(v)[0]
        return word(step(v, s)) + (s,)

    @cache
    def value(a):
        return step(value(a[:-1]), a[-1]) if a else 0

    @cache
    def down(v):
        a = word(v)
        r = tuple(value(a[:i] + a[i+1:]) for i in range(len(a)))
        assert len(set(r)) == len(a)
        return r

    def graph(w):
        V = {0}
        for s in word(w):
            V |= {step(v, s) for v in V}
        d = {v: len(word(v)) for v in V}
        for y in V:
            for x in down(y):
                d[x] += 1
        assert min(d.values()) == d[w] == len(word(w))
        return d

    def maximal(v):
        return 1 in desc(v) and 3 in desc(v)

    return SimpleNamespace(**locals())

def affine_step(p, i):
    a,b,c,d = p
    return ((d-4,b,c,a+4), (b,a,c,d), (a,c,b,d), (a,b,d,c))[i]

def affine_desc(p):
    a,b,c,d = p
    return tuple(i for i,k in enumerate((d>a+4,a>b,b>c,c>d)) if k)

def matrix_engine(bond):
    A = [[2 if i==j else -int((i-j)%2) for j in range(4)] for i in range(4)]
    i,j = bond
    A[i][j] = A[j][i] = -2
    eye = tuple(tuple(int(i==j) for i in range(4)) for j in range(4))

    def multiply(M,s):
        u = M[s]
        return tuple(v if not a else tuple(vk-a*uk for vk,uk in zip(v,u))
                     for v,a in zip(M,A[s]))

    return engine(eye, multiply, lambda M: tuple(s for s in range(4) if sum(M[s])<0))

B = engine((1,2,3,4), affine_step, affine_desc)
level = {0}
seeds = {}
for h in range(19):
    nxt = set()
    for w in level:
        if h<18:
            nxt.update(B.step(w,s) for s in range(4) if s not in B.desc(w))
        if B.desc(w)!=(1,3) or len(set(B.word(w)))<4:
            continue
        d = B.graph(w)
        long, short = set(), set()
        for y in d:
            if d[y]>h and B.maximal(y):
                for x in B.down(y):
                    if d[x]==h and B.maximal(x):
                        (short if len(B.word(y))==len(B.word(x))+1 else long).add(x)
        if long-short:
            seeds[w] = long-short
    level = nxt

w0,x0,y0 = (B.ids[p] for p in [(-3,-4,18,-1),(1,-2,7,4),(-1,-2,9,4)])
assert x0 in seeds[w0] and (len(seeds),sum(map(len,seeds.values())))==(12,56)

def recount(bond):
    G = matrix_engine(bond)
    @cache
    def lifts(a):
        if not a:
            return frozenset((0,))
        return frozenset(G.step(t,s) for s in B.desc(a) for t in lifts(B.step(a,s)))

    def text(v):
        return ''.join(map(str,G.word(v)))

    hist = Counter()
    for a in [w0]+sorted(set(seeds)-{w0}):
        starts = set().union(*(lifts(b) for b in seeds[a]))
        for w in lifts(a):
            if not G.maximal(w):
                continue
            d = G.graph(w)
            h = len(G.word(w))
            assert h == len(B.word(a))
            hist.update(d[x]-h for x in starts if x in d and G.maximal(x))
            if a!=w0:
                continue
            for x in lifts(x0):
                if x not in d or not G.maximal(x):
                    continue
                elig = [v for v in d if G.maximal(v) and x in G.down(v)]
                old = [(text(y),d[y],G.maximal(y),x in G.down(y))
                       for y in sorted(lifts(y0)) if y in d]
                print("PRIMARY",bond,"w,x",text(w),text(x),"|I|,d(x)",len(d),d[x],
                      "eligible (gain,degree):multiplicity",
                      sorted(Counter((len(G.word(v))-len(G.word(x)),d[v])
                                     for v in elig).items()),
                      "old detector lifts in I: (word,degree,maximal,edge from x)",old,
                      flush=True)
    print("ALL SEED-LIFT PAIRS",bond,"defect:multiplicity",sorted(hist.items()),flush=True)
    lifts.cache_clear()

for bond in [(0,1),(1,2),(2,3),(0,3),(0,2)]:
    recount(bond)
    gc.collect()
```
