```python
from functools import cache, reduce
from math import comb
from operator import and_

@cache
def C(r):
    return comb(2*r, r) // (r+1)

def A(r, k):
    return sum((-1)**i * comb(k, i) * C(r-i) for i in range(k+1))

def J(r, L):
    return sum((-1)**i * comb(L+1-i, i) * C(r-i)
               for i in range((L+1)//2+1))

def counts(k):
    M = 2*k+4
    x = 2*C(k+3) + C(k+2)
    j, h = J(M, 2*k), J(M-2, 2*k)
    assert j == comb(2*k+7, 3) - comb(2*k+7, 2)
    assert h == 2*k+2
    loss = 2*A(M, k) - 2*A(M-2, k) - j + 2*h
    assert loss >= A(M, k) >= C(k+4) > x
    return C(M), x, loss

def direct(k):
    m = 2*k+5
    u, n = m+1, m+2
    diagonals = [(i,j) for i in range(n) for j in range(i+2,n)
                 if (i,j) != (0,n-1)]
    bit = {d: 1 << h for h,d in enumerate(diagonals)}
    def chord(i,j):
        return bit.get((min(i,j), max(i,j)), 0)

    def generate(i,j):
        if j-i <= 2:
            yield 0
            return
        for h in range(i+1,j):
            sides = chord(i,h) | chord(h,j)
            for left in sub(i,h):
                for right in sub(h,j):
                    yield left | sides | right
    @cache
    def sub(i,j):
        return tuple(generate(i,j))

    P = sum(chord(t-1,t+1) for t in range(3,2*k+3,2))
    Q = sum(chord(t-1,t+1) for t in range(4,2*k+3,2))
    p, q = chord(u,1), chord(u,m-1)
    a, b, ell, e = chord(1,m), chord(0,m-1), chord(1,m-1), chord(0,m)
    packets = (P|p|a, P|q|b, Q|p|q|ell)
    incident = sum(chord(u,j) for j in range(m+1))
    star, X, group = [], [], [0,0,0]
    total = 0
    for t in generate(0,n-1):
        total += 1
        assert t.bit_count() == n-3
        if t & e:
            star.append(t)
        matches = [h for h,d in enumerate(packets) if t & d == d]
        if matches:
            h, = matches
            assert not (t & e) and (t & incident).bit_count() == (1,1,2)[h]
            group[h] |= 1 << len(X)
            X.append(t)
    sub.cache_clear()
    assert total == C(n-2) and reduce(and_, X) == 0

    # For each actual chord, index every outsider containing it.
    by_chord = [0]*len(diagonals)
    for i,t in enumerate(X):
        while t:
            d = t & -t
            by_chord[d.bit_length()-1] |= 1 << i
            t ^= d
    all_x = (1 << len(X))-1
    def met(t):
        result = 0
        while t and result != all_x:
            d = t & -t
            result |= by_chord[d.bit_length()-1]
            t ^= d
        return result

    assert all(met(t) == all_x for t in X)
    loss = 0
    for s in star:
        actual = met(s)
        for g,d in zip(group, packets):
            assert (actual & g == g) == bool(s & d)
        assert (actual == all_x) == bool((s & P) and (s & (Q|ell)))
        loss += actual != all_x
    assert (len(star), len(X), loss) == counts(k)
    print(k, n, tuple(g.bit_count() for g in group), len(star), loss,
          len(star)-loss+len(X), len(X)-loss)

print("direct: k n packet_sizes star distinct_loss completed gain")
for k in range(1,5):
    direct(k)

print("inclusion-exclusion: k outsiders distinct_loss completed gain")
for k in (8,16,32):
    s,x,d = counts(k)
    print(k,x,d,s-d+x,x-d)
```
