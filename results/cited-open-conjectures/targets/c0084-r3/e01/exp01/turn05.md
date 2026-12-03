```python
from itertools import combinations, product

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def finite_check(n, previous):
    h = 2*n+1
    def rank(x): return x if x>0 else h+x
    def sort3(t): return tuple(sorted(t,key=rank))
    T = [sort3(tuple(i*s for i,s in zip(a,sg)))
         for a in combinations(range(1,n+1),3) for sg in product((-1,1),repeat=3)]
    ix = {t:i for i,t in enumerate(T)}
    N = len(T)
    ranks = [tuple(map(rank,t)) for t in T]
    tail = [tuple(k for k in range(1,n+1) if k not in tuple(map(abs,t))) for t in T]
    protected = []
    for t,U in zip(T,tail):
        # Only the nearest unused absolute index on the upward side can
        # replace this letter under a reflection preserving the minimal lift.
        p = {next((j for j in U if j>x),None) if x>0 else
             next((j for j in reversed(U) if j<-x),None) for x in t}
        protected.append(p-{None})
    refs = []
    for i in range(1,n+1):
        for j in [i]+[s*k for k in range(i+1,n+1) for s in (-1,1)]:
            f = {s*k:s*k for k in range(1,n+1) for s in (-1,1)}
            if i==j:
                f[i],f[-i] = -i,i
            else:
                f[i],f[j],f[-i],f[-j] = j,i,-j,-i
            refs.append(f)
    assert len(refs)==n*n

    adj,up = [0]*N,[0]*N
    for a,t in enumerate(T):
        for f in refs:
            raw = tuple(f[x] for x in t)
            tt = sort3(raw)
            if tt==t: continue
            b = ix[tt]
            adj[a] |= 1<<b
            if (raw==tt and all(r<=s for r,s in zip(ranks[a],ranks[b]))
                    and tuple(f[k] for k in tail[a])==tail[b]):
                up[a] |= 1<<b
        assert adj[a].bit_count()==6*n-12

    checks = 0
    if previous is not None:
        oldT,oldUp = previous
        for j in range(1,n+1):
            def embed(x):
                return x if abs(x)<j else x+(1 if x>0 else -1)
            emb = [ix[tuple(map(embed,t))] for t in oldT]
            for a,b in enumerate(emb):
                if j not in protected[b]:
                    assert {emb[z] for z in bits(oldUp[a])}==set(bits(up[b]))
                    checks += 1

    # Bit sets for all triples below/above each coordinate threshold.
    low = [[0]*h for _ in range(3)]
    high = [[0]*h for _ in range(3)]
    for a,t in enumerate(ranks):
        for k,r in enumerate(t):
            low[k][r] |= 1<<a
            high[k][r] |= 1<<a
    for k in range(3):
        for r in range(1,h): low[k][r] |= low[k][r-1]
        for r in reversed(range(h-1)): high[k][r] |= high[k][r+1]
    upper = [high[0][p]&high[1][q]&high[2][r] for p,q,r in ranks]
    intervals = needed = unique = 0
    for b,(p,q,r) in enumerate(ranks):
        I = low[0][p]&low[1][q]&low[2][r]
        d0 = (adj[b]&I).bit_count()
        pos = 0
        for a in bits(I):
            d = (adj[a]&I).bit_count()
            assert d>=d0
            if d>d0: pos |= 1<<a
        intervals += I.bit_count()
        if pos:
            for a in bits(I^pos):
                if upper[a]&pos:
                    needed += 1
                    nw = (up[a]&pos).bit_count()
                    if not nw:
                        c = max(bits(upper[a]&pos),key=lambda j:(adj[j]&I).bit_count())
                        print("FOUND n,A,B,C,D(A),D(B),D(C),neighbors:",n,T[a],T[b],T[c],
                              d0,d0,(adj[c]&I).bit_count(),
                              [(T[y],(adj[y]&I).bit_count()) for y in bits(up[a]&I)],flush=True)
                        raise SystemExit
                    unique += nw==1
    return (T,up),(intervals,needed,unique,checks)

# In a failure retain supp(A,B,C) (at most 9 labels), the three upward
# protectors, and if needed one label with a positive defect increment.
prev = None
total = [0]*4
for n in range(3,14):
    prev,stats = finite_check(n,prev)
    total = [i+j for i,j in zip(total,stats)]
    print(n,*stats,flush=True)
print("bound 13: comparable pairs, detection needed, unique detection, "
      "protected one-index embeddings checked:",*total)
```
