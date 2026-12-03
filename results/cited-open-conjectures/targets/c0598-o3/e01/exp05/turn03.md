```python
from functools import lru_cache
from itertools import product, combinations

K = 12

def search(width, q, edge, portable_half=False):
    words = list(product(range(q), repeat=width))
    N = len(words)
    U = (1 << N) - 1
    eq = [[0] * q for _ in range(width)]
    le = [0] * (width - 1)
    for i, w in enumerate(words):
        b = 1 << i
        for j, a in enumerate(w):
            eq[j][a] |= b
            if j and w[j-1] <= a:
                le[j-1] |= b
    allowed = []
    for row in eq:
        v = 0
        rr = []
        for mask in row:
            v |= mask
            rr.append(v)
        allowed.append(rr)

    def distances(w, idx):
        masks = [U]
        for j in idx:
            e = eq[j][w[j]]
            masks = [(m & e) | (p & ~e)
                     for m, p in zip(masks + [0], [0] + masks)]
        return masks

    @lru_cache(None)
    def neighbors(i):
        w = words[i]
        if portable_half:
            a = distances(w, (0, 1))
            b = distances(w, (2, 3))
            return a[1] & b[1], (a[0]&b[2]) | (a[1]&b[1]) | (a[2]&b[0])
        masks = distances(w, range(width))
        E = sum(masks[t] for t in edge)
        return E, E

    counts = [0] * K
    def rec(path, free, mx, ties):
        t = len(path)
        counts[t-1] += 1
        if t == K:
            return tuple(words[i] for i in path)
        step, chord = neighbors(path[-1])
        cand = step & free
        for j in range(width):
            if mx[j] + 1 < q - 1:
                cand &= allowed[j][mx[j]+1]
        for j in ties:
            cand &= le[j]
        free &= ~chord & ~(1 << path[-1])
        while cand:
            bit = cand & -cand
            cand ^= bit
            v = bit.bit_length() - 1
            w = words[v]
            res = rec(path + (v,), free, tuple(map(max, mx, w)),
                      tuple(j for j in ties if w[j] == w[j+1]))
            if res is not None:
                return res

    # A prefix is represented once per histogram: identical columns
    # are kept sorted, and a fresh symbol receives the next unused name.
    ties = tuple(j for j in range(width-1) if not portable_half or j != 1)
    res = rec((0,), U, (0,)*width, ties)
    if res is not None:
        for i,j in combinations(range(K), 2):
            diff = [int(x!=y) for x,y in zip(res[i],res[j])]
            assert sum(diff) > 0
            if portable_half:
                a,b = sum(diff[:2]), sum(diff[2:])
                if j == i+1:
                    assert (a,b) == (1,1)
                else:
                    # For d>=2 distance is a+(d-1)b. With 0<=a,b<=2,
                    # equality to d for any d>=2 implies a+b=2.
                    assert a+b != 2
            else:
                assert (sum(diff) in edge) == (j == i+1)
    return res, tuple(counts)

def show(w):
    return " ".join("".join(format(x,"x") for x in row) for row in w)

for q in range(3, K//2+1):
    w,c = search(4, q, set(), True)
    if w:
        print("portable exact-half P12 for d>=2 and q>=",q,show(w),flush=True)
        break
    print("restricted portable construction failed at q=",q,c,flush=True)

for m in range(1, K):
    w,c = search(m,2,{1})
    if w:
        print("ordinary binary unit P12: width",m,show(w),
              "; covers every s greater than this width",flush=True)
        break

for s in range(2,m+1):
    pos = []
    for d in range(s, K-1 + (s-1)*((K-1)//s)):
        if d == s == 2:
            print("s=d=2: complete, all q",flush=True)
            continue
        if any(dd <= d and qq == 2 for dd,qq in pos):
            break
        for q in range(2,K+1):
            if any(dd<=d and qq<=q for dd,qq in pos):
                break
            w,c = search(d,q,{1,s})
            if w:
                pos.append((d,q))
                print("P12 frontier (s,d,q)",(s,d,q),show(w),flush=True)
                break
            print("NO P12 (s,d,q)",(s,d,q),"longest",max(i+1 for i,n in enumerate(c) if n),
                  "prefix histogram counts",c,flush=True)
```


