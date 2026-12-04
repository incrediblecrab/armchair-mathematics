```python
from math import ceil, isqrt, log2
from fractions import Fraction
from collections import Counter

N = 199

def above(p, s, weights, b=0, mult=0):
    """Number of eigenvalues of the full tree strictly above p/2**s, for p >= 0."""
    assert p >= 0
    # Sturm variations of 2**(sj) D_j(p/2**s), ignoring zeros.
    prev, cur = 1, p
    sign, changes = 1, 0
    for w in weights:
        prev, cur = cur, p*cur - ((w*prev) << (2*s))
        if cur:
            nxt = 1 if cur > 0 else -1
            changes += nxt != sign
            sign = nxt
    # The omitted zero and negative eigenvalues cannot exceed the test point.
    return changes + mult * (p*p < (b << (2*s)))

def gap_box(weights, s, center, b=0, mult=0):
    """Integer bounds (lo,hi) with lo/2**s < gap < hi/2**s."""
    def count(p):
        return above(p, s, weights, b, mult)
    step = 1
    while True:
        left, right = max(0, center-step), center+step
        if count(left) >= 2 and count(right) == 0:
            break
        step *= 2
    roots = []
    for rank in (1, 2):
        l, r = left, right
        while r-l > 1:
            m = (l+r)//2
            if count(m) >= rank:
                l = m
            else:
                r = m
        roots.append((l, r))
    (l1, r1), (l2, r2) = roots
    return l1-r2, r1-l2

def comet(n):
    # The paper's upper bound only SELECTS a witness. Compute its actual
    # gap enclosure independently from the adjacency characteristic polynomial.
    score, k = max(((k-1)**(n-2*k-2), k) for k in range(3, (n-2)//2+1))
    ell = n-2*k
    s = max(20, (score.bit_length()+1)//2+16)
    c = isqrt((k*k << (2*s))//(k-1))
    lo, hi = gap_box((k,) + (1,)*(ell-1) + (k,), s, c)
    assert 0 < lo < hi
    return k, s, lo, hi

def crown_center(a, b, s):
    # Floor of 2**s times the infinite-handle limiting radius. This is
    # only a probe location: all conclusions use finite-tree Sturm counts.
    A = a+b-2
    disc = A*A + 4*(a-1)
    t = 2*s
    h = isqrt((a*a*disc) << (2*t)) - ((a*A) << t)
    return isqrt(((a+b) << t) + h//(2*(a-1)))

comets = {n: comet(n) for n in range(14, N+1)}
pairs = [(a,b) for a in range(2,N) for b in range(2,N)
         if 2+2*a*(b+1) <= N]
pairs.sort(key=lambda ab: (ab == (2,2), sum(ab), ab))
rows, unresolved = [], []
parity = Counter()
for a,b in pairs:
    A = a+b-2
    y = (A+(A*A+4*(a-1))**0.5)/2
    for L in range(1, N-2*a*(b+1)):
        n = L+1+2*a*(b+1)
        w = (b,a) + (1,)*L + (a,b)
        assert len(w)+1 + 2*a*(b-1) + 4*(a-1) == n
        k, t, clo, chi = comets[n]
        s = 2+ceil((L-1)*log2(y)/2)  # precision hint only
        while True:
            c = crown_center(a,b,s)
            if (above(c-1,s,w,b,2*(a-1)) == 1 and
                above(c+1,s,w,b,2*(a-1)) == 1):
                break
            s += 1
            assert s < 600
        # Both endpoints lie between the top two full-tree eigenvalues.
        ratio = Fraction(2 << t, chi << s)
        if ratio <= 1:
            s = max(s+16,t)
            lo, hi = gap_box(w,s,crown_center(a,b,s),b,2*(a-1))
            ratio = Fraction(lo << t, chi << s)
            if ratio <= 1:
                unresolved.append((n,a,b,L,k,(lo,hi,s),(clo,chi,t)))
        rows.append((ratio,n,a,b,L,k))
        parity[L%2] += 1

print("crowns:", len(rows), "end shapes:", len(pairs),
      "even/odd connectors:", parity[0], parity[1])
print("not strictly excluded by their one same-order comet:", len(unresolved))
print("unresolved records:", unresolved[:20])
print("bands: n range, count, smallest certified crown/comet lower bound, (n,a,b,L,k)")
for l,r in [(14,20),(21,34),(35,59),(60,99),(100,149),(150,199)]:
    group = [row for row in rows if l <= row[1] <= r]
    v,*arg = min(group)
    print((l,r),len(group),str(v),tuple(arg))
print("ten weakest certificates:", [(str(v),n,a,b,L,k)
      for v,n,a,b,L,k in sorted(rows)[:10]])
```
