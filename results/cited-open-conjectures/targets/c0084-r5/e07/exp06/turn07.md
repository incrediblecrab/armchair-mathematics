```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import gcd

def full_graph_checker(J, C):
    S = J + C
    m, n = len(J), len(S)
    zero = (0,) * n
    adj = [tuple(j for j in range(n) if (i < m) != (j < m)) for i in range(n)]

    def step(v, i):
        z = 1 + sum(v[j] for j in adj[i]) - v[i]
        return v[:i] + (z,) + v[i+1:]

    def dem(raw):
        c, red = zero, ""
        for s in raw:
            i = S.index(s)
            d = step(c, i)
            if d[i] > c[i]:
                c, red = d, red+s
        return c, red

    @lru_cache(maxsize=60000)
    def real(b):
        if sum(b) == 1:
            return True
        pair = tuple(2*b[i]-sum(b[j] for j in adj[i]) for i in range(n))
        if sum(x*y for x,y in zip(b,pair)) != 2:
            return False
        i = next((i for i in range(n) if pair[i] > 0), None)
        return i is not None and b[i] >= pair[i] and real(b[:i]+(b[i]-pair[i],)+b[i+1:])

    def direct_degree(c, points):
        pair = tuple(1-2*c[i]+sum(c[j] for j in adj[i]) for i in range(n))
        degree = 0
        for d in points:
            delta = tuple(v-u for u,v in zip(c,d))
            k = reduce(gcd, delta, 0)
            if not k or min(delta) < 0 < max(delta):
                continue
            if min(delta) < 0:
                k = -k
            b = tuple(a//k for a in delta)
            degree += real(b) and sum(x*y for x,y in zip(b,pair)) == k
        return degree

    cache = {}
    def check(raw):
        top, red = dem(raw)
        if top in cache:
            return cache[top]
        L = len(red)
        pts, ids, words, parents = [zero], {zero:0}, [""], [None]
        for s in red:
            i = S.index(s)
            for p in range(len(pts)):
                d = step(pts[p],i)
                if d not in ids:
                    assert d[i] > pts[p][i]
                    ids[d] = len(pts)
                    pts.append(d)
                    words.append(words[p]+s)
                    parents.append((p,i))
        R = [[ids.get(step(c,i),-1) for c in pts] for i in range(n)]
        assert all(min(R[i]) >= 0 and len(words[R[i][ids[top]]]) == L-1 for i in range(m))
        x = ids[dem(J)[0]]
        degree, down, up = list(map(len,words)), [()], []
        for v,(p,i) in enumerate(parents[1:],1):
            ds = (p,) + tuple(R[i][h] for h in down[p])
            assert len(set(ds)) == len(ds) == len(words[v]) and -1 not in ds
            down.append(ds)
            for h in ds:
                degree[h] += 1
            if x in ds:
                up.append(v)
        assert degree[x] == degree[0] == m+len(up) and min(degree) == degree[ids[top]] == L
        above = [h for h,w in enumerate(words) if all(j in w for j in J)]
        pos = [h for h in above if degree[h] > L]
        elig = [h for h in up if all(len(words[R[i][h]]) < len(words[h]) for i in range(m))]
        surv = [h for h in elig if degree[h] > L]
        z = min(pos, key=lambda h:(len(words[h]),words[h]), default=None)
        if degree[x] == L and z is not None:
            for h in {x,z,*elig}:
                assert direct_degree(pts[h],pts) == degree[h]
        ax = ids.get(dem(C[0]+J)[0])
        rec = dict(w=red,L=L,N=len(pts),above=len(above),base=degree[x],
                   first_center_x=None if ax is None else degree[ax],
                   positive_above=len(pos),positive_up=sum(degree[h]>L for h in up),
                   eligible=[(words[h],degree[h]) for h in elig],survivors=len(surv),
                   witness=None if z is None else (words[z],degree[z]),
                   degree_range=(min(degree),max(degree)))
        cache[top] = rec
        return rec
    return check

J = "0134"
check = full_graph_checker(J,"ab")
caps = ("","a","b","ab")
def status(d):
    if d["base"] > d["L"]:
        return "base+"
    return "regular" if d["witness"] is None else "decisive/"+str(d["survivors"])

paths = Counter()
bycap = {cap:Counter() for cap in caps}
for r,s,t in product(("a","b","ab"), repeat=3):
    body = "30"+r+"4"+s+"30"+t+J
    path = []
    for cap in caps:
        d = check(cap+body)
        result = status(d)
        bycap[cap][result] += 1
        path.append(result)
        if r == s == t == "a":
            print("pure seed, cap",repr(cap),d,flush=True)
        if result == "decisive/0":
            print("CANDIDATE",repr(cap),(r,s,t),d,flush=True)
    paths[tuple(path)] += 1
print("27 replacement inputs under each cap",bycap)
print("paired status paths, in cap order empty/a/b/ab",sorted(paths.items()))

# Recompute the exceptional supertop classes in the full group, with no
# quotient degree formula, and check regularity even below the specified base.
tail = "ba310a310a0134"
for prefix,expected_L,expected_cosets in [
    ("",14,48), ("a0",16,96), ("b1a0"*2,22,480),
    ("a0"+"b1a0"*3,28,1344), ("b1a0"*5,34,2880)
]:
    d = check(prefix+tail)
    assert d["L"] == expected_L and d["N"] == 16*expected_cosets
    assert d["degree_range"] == (expected_L,expected_L)
    print("full graph",d["w"],"I_w",d["N"],"[x,w]",d["above"],
          "degree range",d["degree_range"],"eligible upward",len(d["eligible"]),flush=True)

check_one = full_graph_checker("01345","2")
d = check_one("23102310201345")
assert d["N"] == 32*24 and d["degree_range"] == (14,14)
print("full graph, one center",d,flush=True)
```
