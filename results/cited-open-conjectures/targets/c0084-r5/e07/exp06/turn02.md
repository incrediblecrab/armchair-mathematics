```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import permutations, product
from math import gcd

def experiment(J, centers, families):
    S = J + centers
    n, m = len(S), len(J)
    idx = {s:i for i,s in enumerate(S)}
    A = tuple(tuple(j for j in range(n) if (i < m) != (j < m)) for i in range(n))
    zero = (0,)*n
    lam = (0,)*m + (1,)*(n-m)

    # Coordinates are c = weight - g(weight). For the regular weight,
    # use inverse elements to read ordinary words from left to right.
    def step(c, i, pairing):
        v = pairing + sum(c[j] for j in A[i]) - c[i]
        return c[:i] + (v,) + c[i+1:]

    def dem(raw):
        c, red = zero, ""
        for s in raw:
            i = idx[s]
            d = step(c, i, 1)
            if d[i] > c[i]:
                c, red = d, red+s
        return c, red

    @lru_cache(maxsize=180000)
    def shift(c, i):
        return step(c, i, lam[i])

    @lru_cache(maxsize=80000)
    def real(b):
        if sum(b) == 1:
            return True
        p = [2*b[i] - sum(b[j] for j in A[i]) for i in range(n)]
        if sum(x*y for x,y in zip(b,p)) != 2:
            return False
        for i,k in enumerate(p):
            if k > 0:
                return k <= b[i] and real(b[:i]+(b[i]-k,)+b[i+1:])
        return False

    @lru_cache(maxsize=90000)
    def base_root(c):
        k = reduce(gcd, c, 0)
        if not k or k*k != sum(c[m:]):
            return None
        b = tuple(v//k for v in c)
        return b if real(b) else None

    def is_edge(c,d):
        delta = tuple(v-u for u,v in zip(c,d))
        if min(delta) < 0 < max(delta):
            return False
        k = reduce(gcd, delta, 0)
        if not k:
            return False
        if min(delta) < 0:
            k = -k
        b = tuple(v//k for v in delta)
        return real(b) and k == sum(b[i]*(lam[i]-2*c[i]+sum(c[j] for j in A[i]))
                                       for i in range(n))

    def test(top, red):
        L = len(red)
        assert all(step(top,i,1)[i] < top[i] for i in range(m))
        # The stabilizer of lam is W_J. Enumerate all cosets below the
        # top by the subword criterion, acting by simple reflections on the left.
        pts, ids, parents, left = [zero], {zero:0}, [-1], [-1]
        for s in reversed(red):
            i = idx[s]
            for p in range(len(pts)):
                c = shift(pts[p],i)
                if c not in ids:
                    assert c[i] > pts[p][i]
                    ids[c] = len(pts)
                    pts.append(c)
                    parents.append(p)
                    left.append(i)
        N = len(pts)
        roots = {v:b for v,c in enumerate(pts) if (b:=base_root(c)) is not None}
        q = m+len(roots)-L
        assert q >= 0
        if q:
            return q, None

        # A downward quotient edge at a minimum u is a deletion from a
        # reduced expression of u, projected to its coset. Keep ordinary
        # group multiplication, not Demazure multiplication, after deletion.
        down, deg, words, up0 = [()], [m]*N, [""], set()
        for v in range(1,N):
            p, i = parents[v], left[v]
            words.append(S[i]+words[p])
            ds = (p,)+tuple(ids[shift(pts[h],i)] for h in down[p])
            assert len(set(ds)) == len(ds) == len(words[v])
            assert all(len(words[h]) < len(words[v]) for h in ds)
            down.append(ds)
            deg[v] += len(ds)
            for h in ds:
                deg[h] += 1
            if 0 in ds:
                up0.add(v)
        assert up0 == roots.keys() and deg[0] == min(deg) == L
        assert max(map(len,words)) == L-m
        pos = [v for v in range(N) if deg[v]>L]
        eligible = {v:b for v,b in roots.items()
                    if all(2*b[i] <= sum(b[j] for j in A[i]) for i in range(m))}
        survivors = [v for v in eligible if deg[v]>L]
        witness = min(pos, key=lambda v:(len(words[v]),words[v]), default=None)
        for v in {0,*eligible,*(() if witness is None else (witness,))}:
            assert m+sum(is_edge(pts[v],c) for c in pts) == deg[v]
        # Every coset maximum in the interval lies above x=w_0(J).
        return 0, dict(red=red, L=L, cosets=N, pos_cosets=len(pos),
                       witness=(words[witness]+J,deg[witness]) if pos else None,
                       pos_up=sum(deg[v]>L for v in roots),
                       eligible=[(words[v]+J,b,deg[v]) for v,b in sorted(eligible.items())],
                       survivors=len(survivors))

    groups = {}
    seen = defaultdict(set)
    for name, candidates in families:
        raw_count = 0
        for raw in candidates:
            top, red = dem(raw)
            groups.setdefault(top, red)
            seen[name].add(top)
            raw_count += 1
        print(name, "inputs",raw_count,"distinct",len(seen[name]),flush=True)
    results = {top:test(top,red) for top,red in groups.items()}
    for name, tops in [*seen.items(),("union",set(groups))]:
        hist = Counter(results[t][0] for t in tops)
        details = [results[t][1] for t in tops if results[t][0]==0]
        decisive = sorted((d for d in details if d["witness"]),
                          key=lambda d:(d["survivors"],-d["pos_up"],d["red"]))
        print(name,"base-defect histogram",sorted(hist.items()),
              "regular above zero base",len(details)-len(decisive),
              "decisive by positive eligible count",sorted(Counter(d["survivors"] for d in decisive).items()),
              flush=True)
        for d in decisive[:2]:
            print("decisive example",d,flush=True)
        if not decisive and details:
            print("zero-base (L,positive cosets) histogram",
                  sorted(Counter((d["L"],d["pos_cosets"]) for d in details).items()),flush=True)
        for d in decisive:
            if not d["survivors"]:
                print("CANDIDATE",d,flush=True)

J, P = "0134","30a4a30a"
replacement = ["ab30"+r+"4"+s+"30"+t+J for r,s,t in product(("a","b","ab"), repeat=3)]
blocks = ["ab"+P[:k]+"b"+u+"b"+P[k:]+J for k in range(len(P)+1)
          for u in [*J,*("".join(p) for p in permutations(J,2))]]
overlap = ["ab"+P[:i]+"30b4b30b".translate(str.maketrans(J,"".join(perm)))[:j]+J
           for i,j in product(range(5,9),repeat=2) for perm in permutations(J)]
experiment(J,"ab",[("replacement",replacement),("block insertion",blocks),("prefix overlap",overlap)])

J, P, Q = "01345","30242302","30252302"
one = ["2"+P[:k]+Q[:r]+P[k:]+J for k in range(len(P)+1) for r in range(4,9)]
experiment(J,"2",[("one-center insertion",one)])
```
