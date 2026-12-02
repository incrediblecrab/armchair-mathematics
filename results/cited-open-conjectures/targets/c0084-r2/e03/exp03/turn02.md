```python
from functools import lru_cache

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def run(m, k):
    A = ((2,-1,0), (-2,2,-1), (0,-k,2))
    rho = (1,1,1)
    def step(v,s):
        return tuple(v[i] - A[i][s]*v[s] for i in range(3))
    def act(v,word):
        for s in word:
            v = step(v,s)
        return v
    def fmt(word):
        return ''.join('abc'[s] for s in word) or 'e'

    # The orbit point v = w^{-1} rho identifies w since rho is strictly dominant.
    pts, ix, words, parent = [rho], {rho:0}, [()], [-1]
    for i,v in enumerate(pts):
        if len(words[i]) == 18:
            break
        for s in range(3):
            t = step(v,s)
            if t not in ix:
                ix[t] = len(pts)
                pts.append(t)
                words.append(words[i]+(s,))
                parent.append(i)
    R = [[ix.get(step(v,s),-1) for s in range(3)] for v in pts]
    D = [sum(1<<s for s in range(3) if v[s]<0) for v in pts]
    N = list(map(len,words))
    B = [1<<i for i in range(len(pts))]
    down, up, ideals = [()], [0]*len(pts), [1]
    for v in range(1,len(pts)):
        h,s = parent[v],words[v][-1]
        ends = (h,)+tuple(R[t][s] for t in down[h])
        assert len(set(ends)) == N[v] and all(0<=t<v for t in ends)
        down.append(ends)
        I = B[v]
        for t in ends:
            up[t] |= B[v]
            if N[t]+1 == N[v]:
                I |= ideals[t]
        ideals.append(I)

    @lru_cache(None)
    def reflection_points(L):
        # A downward reflection label at an endpoint of length <= L is
        # g s g^{-1} for a prefix g of length <= L-1. Enumerate even those
        # conjugates whose prefix is outside the particular interval.
        T = set()
        for g,word in enumerate(words):
            if N[g] >= L:
                break
            for s in range(3):
                T.add(act(step(pts[g],s),reversed(word)))
        return T

    patterns = []
    for p in range(len(pts)):
        if N[p]>5:
            break
        x = R[p][1]
        u = R[x][0]
        z = R[u][1]
        if N[z]==N[p]+3:
            patterns.append((p,x,u,z))

    signal_count = long_only_count = both = 0
    for w,word in enumerate(words):
        if len(set(word))<3 or not D[w]&2:
            continue
        L,I = N[w],ideals[w]
        def degree(v):
            return N[v]+(up[v]&I).bit_count()
        selected = []
        for p,x,u,z in patterns:
            if not I&B[z] or degree(x)!=L:
                continue
            assert degree(u)==degree(z)
            K = D[x]&D[w]
            upward = list(bits(up[x]&I))
            eligible = [y for y in upward if D[y]&K==K]
            good = [y for y in eligible if degree(y)>L]
            signal = degree(z)>L
            long_only = bool(good) and all(N[y]>N[x]+1 for y in good)
            if signal or long_only:
                signal_count += signal
                long_only_count += long_only
                both += signal and long_only
                selected.append((p,x,u,z,K,upward,eligible,signal,long_only))
        if not selected:
            continue

        # Independent certificate: subword interval and direct left reflection
        # action (t v)^{-1}rho = v^{-1}(t rho), without deleting letters.
        S = {0}
        for s in word:
            S |= {R[t][s] for t in S}
        assert sum(B[t] for t in S)==I
        @lru_cache(None)
        def neighbors(v):
            return {y for r in reflection_points(L)
                    if (y:=ix.get(act(r,words[v]),-1)) in S}
        for p,x,u,z,K,upward,eligible,signal,long_only in selected:
            assert set(upward)=={y for y in neighbors(x) if N[y]>N[x]}
            for v in {x,u,z,*upward}:
                assert len(neighbors(v))==degree(v)
            print(dict(m_bc=m,w=fmt(word),L=L,I=len(S),p=fmt(words[p]),
                       x=(fmt(words[x]),degree(x)),u=(fmt(words[u]),degree(u)),
                       z=(fmt(words[z]),degree(z)),K=fmt(tuple(bits(K))),
                       eligible=[(fmt(words[y]),degree(y)) for y in eligible],
                       ineligible_positive=[(fmt(words[y]),degree(y)) for y in upward
                                            if y not in eligible and degree(y)>L],
                       folded_rise=signal,only_noncover_detectors=long_only),flush=True)
    print("summary",m,"folded rises from zero",signal_count,
          "only noncover detectors",long_only_count,"both",both,flush=True)

for m,k in ((4,2),(6,3),("infinity",4)):
    run(m,k)
```
