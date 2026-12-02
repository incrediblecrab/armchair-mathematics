```python
from math import comb

# In the parity-row case the even row E={u:2u in A} must itself
# be cube-free. Compute its exact maximum with at most two cyclic runs.
def experiment(h):
    full = (1 << h) - 1
    def bits(v):
        while v:
            q = v & -v
            yield q.bit_length() - 1
            v ^= q
    def back(v, z):
        return (v >> z) | ((v << (h-z)) & full)
    def bad(v, first=False):
        result = []
        for z in bits(v):
            d = v & back(v, z)
            if any(d & back(d, x) for x in bits(d)):
                result.append(z)
                if first:
                    break
        return result

    # Interval preimages for quickly rejecting x,x,x and x,x,z cubes.
    pref = []
    for m in (1, 2, 3):
        p = [0] * (h+1)
        for x in range(h):
            p[1 + (m*x) % h] |= 1 << x
        for j in range(h):
            p[j+1] |= p[j]
        pref.append(p)
    tab = [[tuple(p[e+1] ^ p[a] for p in pref) for e in range(a,h)]
           for a in range(h)]
    def free(v, u, w):
        pairs = v & u
        if pairs & w:
            return False
        for x in bits(pairs):
            if v & back(v,x) & back(v,2*x % h):
                return False
        return not bad(v, True)

    def find(k):
        # 0 cannot occur, so the two runs are ordinary disjoint
        # intervals in [1,h-1]. Endpoints below are inclusive.
        checked = 0
        for a in range(1, h-k+1):
            checked += 1
            if free(*tab[a][k-1]):
                return ((a,a+k-1),), checked
        for l in range(1,k):
            r = k-l
            for a in range(1,h-k):
                v,u,w = tab[a][l-1]
                for b in range(a+l+1,h-r+1):
                    checked += 1
                    V,U,W = tab[b][r-1]
                    if free(v|V,u|U,w|W):
                        return ((a,a+l-1),(b,b+r-1)), checked
        assert checked == h-k + (k-1)*comb(h-k,2)
        return None, checked

    lo, hi = 1, h-1
    while lo < hi:
        k = (lo+hi+1)//2
        if find(k)[0] is None:
            hi = k-1
        else:
            lo = k
    runs, _ = find(lo)
    assert runs is not None
    v = sum(((1 << (b-a+1))-1) << a for a,b in runs)
    fail, count = find(lo+1)
    assert fail is None and v.bit_count()==lo and not bad(v)
    print("H", h, "max", lo, "runs", runs, "bad_shifts", bad(v),
          "exhausted_at_max_plus_one", count,
          "12*(max+2) vs 7*H", (12*(lo+2), 7*h), flush=True)

for H in (8,16,32,64,128,256):
    experiment(H)
```
