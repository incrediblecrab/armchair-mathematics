```python
from collections import Counter
from itertools import permutations
from math import comb

delta = (2, 1, 0)
weyl = [(w, (-1)**sum(w[i] < w[j] for i in range(3) for j in range(i+1, 3)))
        for w in permutations(delta)]

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def addshift(dst, src, shift, c):
    if not c or not src:
        return
    if len(dst) < shift + len(src):
        dst.extend([0] * (shift + len(src) - len(dst)))
    if c == 1:
        for i, a in enumerate(src, shift):
            dst[i] += a
    elif c == -1:
        for i, a in enumerate(src, shift):
            dst[i] -= a
    else:
        for i, a in enumerate(src, shift):
            dst[i] += c*a

def divide_exact(p, sparse):
    trim(p)
    terms = sorted((i, c) for i, c in sparse.items() if c)
    top, lead = terms.pop()
    assert abs(lead) == 1
    out = [0] * max(0, len(p)-top)
    for j in reversed(range(len(out))):
        a = p[j+top]*lead
        out[j] = a
        if a:
            p[j+top] = 0
            for i, c in terms:
                p[i+j] -= c*a
    assert not any(p), "nonzero remainder in eigenvector recursion"
    return trim(out)

def hook_product(r, k):
    p = [1]
    for row, width in enumerate((2*r, r)):
        for col in range(1, width+1):
            h = k*(width-col) + int(row == 0 and col <= r) + 1
            q = [0]*(len(p)+h-1)
            s = 0
            for i in range(len(q)):
                if i < len(p):
                    s += p[i]
                if i >= h:
                    s -= p[i-h]
                q[i] = s
            p = q
    return p

def kernel(eta, r):
    # Section 4.1 extraction: (1-y)/(1-ty) on each of the three roots.
    b = Counter()
    for x, y, z in set(permutations(eta)):
        a, c = x-r, r-z
        for j in range(min(a, c)+1):
            mult = (a-j, j, c-j)
            h = sum(m > 0 for m in mult)
            s = sum(mult)-h
            for i in range(h+1):
                b[s+i] += (-1)**(h-i)*comb(h,i)
    return b

def full(r, k):
    lam = (2*r,r,0)
    el = Counter(k*a+b for a,b in zip(lam,delta))
    hooks = hook_product(r,k)
    M = {lam: hooks}
    H = []
    for x in range(2*r, r-1, -1):
        for y in range(min(x,3*r-x), (3*r-x+1)//2-1, -1):
            eta = (x,y,3*r-x-y)
            if eta != lam:
                # Coefficient of z^(eta+delta) after multiplying the first
                # Macdonald eigen-equation by the Vandermonde alternant.
                rhs = []
                for w, sign in weyl[1:]:
                    a = tuple(eta[i]+delta[i]-w[i] for i in range(3))
                    if min(a)<0 or max(a)>2*r:
                        continue
                    src = M[tuple(sorted(a,reverse=True))]
                    diff = Counter(k*b+c for b,c in zip(a,w))
                    diff.subtract(el)
                    for shift, c in diff.items():
                        addshift(rhs,src,shift,sign*c)
                divisor = el.copy()
                divisor.subtract(k*a+b for a,b in zip(eta,delta))
                M[eta] = divide_exact(rhs,divisor)
            for shift, c in kernel(eta,r).items():
                addshift(H,M[eta],shift,c)
    return trim(H), hooks

def zeroth(r, v):
    # Coefficient at codegree v predicted by the q^0 term alone.
    if v < 0:
        return 0
    m = 3*r-2
    def term(s,e):
        return sum((-1)**i * comb(e,i) * comb(v-s-2*i+m-1,m-1)
                   for i in range(e+1) if v >= s+2*i)
    return term(0,2)+sum(term(j,3) for j in range(1,r))+term(r,1)+2*term(r+1,1)

cases = [(r,r) for r in range(2,15)] + [(5,1),(5,2),(5,13),(9,2),(9,17)]
for r,k in cases:
    H,hooks = full(r,k)
    D = k*(comb(2*r,2)+comb(r,2))+3*r
    assert len(H) == D+1
    assert all(H[D-v] == zeroth(r,v) for v in range(k))
    if k == 1:
        # K_{(2r,r),(r,r,r)}(t) = t^r + ... + t^(2r).
        other = []
        for j in range(r,2*r+1):
            addshift(other,hooks,j,1)
        assert H == other
    lo = next(i for i,c in enumerate(H) if c)
    bad = next(((d,c) for d,c in enumerate(H) if c<0), None)
    corr = [H[D-v]-zeroth(r,v) for v in range(k,2*k)]
    print((r,k), "support bounds", (lo,D), "end coefficients", (H[lo],H[D]),
          "interior minimum", min(H[lo:]), "negative", bad,
          "second strip endpoints", (H[D-k], H[D-2*k+1]),
          "q-correction", corr if r<=5 else (min(corr),max(corr)),
          flush=True)
```
