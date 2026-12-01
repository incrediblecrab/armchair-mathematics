```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb

# Can a negative mixture be obtained just by selecting existing terminal
# pairs, each at most once, rather than assigning arbitrary rational weights?
core = {1, 2, 3, 4, 5, 8, 16, 32, 62}
unused = sorted(set(range(1, 64)) - core)
kernels = [sum(1 << v for v in range(1, 64) if (v & w).bit_count() % 2 == 0)
           for w in range(1, 64)]
group = []
for ab in permutations((1, 2)):
    for tail in permutations((3, 4, 5)):
        p = (0,) + ab + tail
        group.append([sum(1 << p[i] for i in range(6) if v >> i & 1)
                      for v in range(64)])

def columns(s):
    return tuple(i for i in range(1, 64) if s >> i & 1)

@cache
def rank(s):
    basis = {}
    for v in columns(s):
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)

@cache
def pred(s):
    return tuple(sorted((f, (s ^ f) & -(s ^ f)) for f in {s & z for z in kernels}
                        if rank(f) == rank(s) - 1))

@cache
def prefix(f, right, right_up):
    if not f:
        return (1, 0, 0)
    co = [0, 0, 0]
    for e, label in pred(f):
        up = label < right
        if up and right_up:
            continue
        for j, a in enumerate(prefix(e, label, up)):
            if a:
                co[j + up] += a
    return tuple(co)

@cache
def local(h, final):
    return tuple((f, p) for f, b in pred(h) if b > final
                 if any(p := prefix(f, b, False)))

def D(p):
    return p[1]**2 - 4*p[0]*p[2]

@cache
def cross(p, q):
    A, C = D(q), D(p)
    assert min(A, C) >= 0
    B = 2*p[1]*q[1] - 4*(p[0]*q[2] + p[2]*q[0])
    return (A, B, C) if B < 0 and B*B > 4*A*C else None

@cache
def bounded(p, q, nmax, mmax):
    coeff = cross(p, q)
    if coeff is None:
        return None
    A, B, C = coeff
    for total in range(2, nmax + mmax + 1):
        for n in range(max(1, total-mmax), min(nmax, total-1) + 1):
            m = total-n
            if C*n*n + B*n*m + A*m*m < 0:
                return total,n,m,p,q
    return None

@cache
def best(hist):
    return min((z for (p,n),(q,m) in combinations(hist,2)
                if (z := bounded(p,q,n,m)) is not None), default=None)

stats, records = Counter(), {}
for k in range(3):
    for ext in combinations(unused,k):
        rep = all(ext <= tuple(sorted(p[v] for v in ext)) for p in group)
        top = sum(1 << v for v in core | set(ext))
        bags = [(h, local(h, a)) for h,a in pred(top)]
        by_h = [(h, Counter(p for f,p in bag)) for h,bag in bags]
        allcounts = Counter()
        for h,c in by_h:
            allcounts.update(c)
        g = tuple(sum(p[j]*n for p,n in allcounts.items()) for j in range(3))
        global_hit = best(tuple(sorted(allcounts.items())))
        same_hit = min(((z,h) for h,c in by_h
                        if (z := best(tuple(sorted(c.items())))) is not None), default=None)
        for mode,hit,h0 in (("any H", global_hit, None),
                             ("same H", same_hit[0] if same_hit else None,
                              same_hit[1] if same_hit else None)):
            if hit is None:
                continue
            for scope in (("labeled","rep") if rep else ("labeled",)):
                stats[k,scope,mode] += 1
            total,n,m,p,q = hit
            key = (k,total,ext,n,m,p,q)
            if mode not in records or key < records[mode][0]:
                chosen = []
                for shape,num in ((p,n),(q,m)):
                    pairs = [(f,h) for h,bag in bags if h0 is None or h0==h
                             for f,s in bag if s==shape]
                    assert len(pairs) >= num
                    chosen.append((shape,num,len(pairs),
                                   (columns(pairs[0][0]),columns(pairs[0][1]))))
                mix = tuple(n*a+m*b for a,b in zip(p,q))
                H = tuple(sum(g[i]*comb(5-2*i,j-i) for i in range(3)
                              if 0<=j-i<=5-2*i) for j in range(6))
                records[mode] = (key,chosen,mix,D(mix),g,H,D(g))
for k in range(3):
    for scope in ("rep","labeled"):
        print(k,scope,"bounded two-profile failure (any H, same H):",
              stats[k,scope,"any H"],stats[k,scope,"same H"])
for mode in ("any H","same H"):
    print(mode,"smallest witness, minimizing extension size then number of selected pairs:",
          records.get(mode))
```
