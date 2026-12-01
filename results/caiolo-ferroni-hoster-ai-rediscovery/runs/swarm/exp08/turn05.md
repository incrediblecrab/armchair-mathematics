```python
from functools import cache
from itertools import combinations, permutations
from math import comb

Z = 1 << 128  # Evaluate at Z; every flag count below is smaller than Z.

def coeffs(v):
    out = []
    while v:
        v, digit = divmod(v, Z)
        out.append(digit)
    return tuple(out)

@cache
def refined(n):
    if n == 1:
        return (1,), (0,), (1,)
    A, _, Q = refined(n-1)
    a = tuple(sum(Q[i:]) for i in range(n))
    d = tuple(Z*sum(A[:i]) for i in range(n))
    return a, d, tuple(x+y for x,y in zip(a,d))

def predicted(k,p,q,h):
    _, D, Q = refined(k)
    total = q*h*sum(D)
    W = 0
    for i in range(k):
        W += comb(p+q-1-i,k-i) - comb(p-1-i,k-i)
        weight = W-(i+1)*q*h
        assert weight >= 0
        total += weight*Q[i]
    return total

def marked_interval(k):
    # Actual maximal chains of U_{k-1,k} plus a coloop labelled k+1.
    labels = set(range(1,k+1))
    value = last_coloop = 0
    for prefix in permutations(sorted(labels),k-2):
        word = prefix + (min(labels.difference(prefix)),)
        for pos in range(k):
            w = word[:pos] + (k+1,) + word[pos:]
            asc = sum(1<<j for j in range(k-1) if w[j]<w[j+1])
            if not (asc & (asc<<1)):
                term = Z**asc.bit_count()
                value += term
                if pos == k-1:
                    last_coloop += term
    _, D, Q = refined(k)
    assert last_coloop == sum(D)
    assert value == last_coloop + sum((k-1-i)*f for i,f in enumerate(Q))
    return coeffs(value)

def literal_matroid(k,p,q,h):
    blocks = [sum(1<<i for i in s) for s in combinations(range(p),k)
              if sum(s)%p==0]
    assert len(blocks)*p == comb(p,k)
    marked = set(blocks[:h])
    n = p+q
    assert n**(k+1) < Z
    full = (1<<n)-1
    old = (1<<p)-1
    rankN = bytearray(min(k,S.bit_count())-(S in marked) for S in range(1<<p))
    rank = bytearray(min(k+1,rankN[S&old]+(S>>p).bit_count())
                     for S in range(1<<n))

    @cache
    def covers(F):
        result = []
        free = full^F
        while free:
            bit = free & -free
            S = F|bit
            r = rank[S]
            G = S
            other = full^S
            while other:
                t = other & -other
                other ^= t
                if rank[S|t] == r:
                    G |= t
            assert bit == ((G^F) & -(G^F))
            result.append((G,bit))
            free &= ~G
        return tuple(result)

    @cache
    def paths(F,prev,was_asc):
        if F == full:
            return 1
        v = 0
        for G,e in covers(F):
            asc = prev < e
            if asc and (was_asc or G==full):
                continue
            v += paths(G,e,asc) * (Z if asc else 1)
        return v

    value = paths(0,1<<n,False)
    assert value == predicted(k,p,q,h)
    paths.cache_clear()
    covers.cache_clear()
    return coeffs(value)

for k in range(5,10):
    print("marked interval exact EL gamma", k, marked_interval(k), flush=True)
for k,p,q in [(5,17,2),(6,17,2),(5,17,3)]:
    H = comb(p,k)//p
    for h in (1,H//2,H):
        print("literal zero-sum blocks, rank oracle and EL gamma",
              (k,p,q,h), literal_matroid(k,p,q,h), flush=True)
```
