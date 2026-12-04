```python
from math import comb
from bisect import bisect_right
from functools import lru_cache
import numpy as np
from sympy import primerange, prevprime, isprime

# First exhaust the D=0 branch. A word is stored as the mask of its ones.
# At the ends bit i means F(i); in the center bit i means F(floor(n/2)-i).
def weights(h, p, j):
    assert h < p
    b = 1
    out = []
    for u in range(h+1):
        x = h-2*u
        a = (-1 if u & 1 else 1)*b*x**j
        out.append((a % p, a*x*x % p))
        if u < h:
            b = b*(h-u)*pow(u+1, -1, p) % p
    return out

def sig(word, C, p):
    s = t = 0
    while word:
        v = word & -word
        a, b = C[v.bit_length()-1]
        s += a
        t += b
        word -= v
    return s % p, t % p

def sums(C, p):
    a = np.zeros((2, 1 << len(C)), dtype=np.int32)
    for i, v in enumerate(C):
        m = 1 << i
        a[:, m:2*m] = a[:, :m] + np.array(v, dtype=np.int32)[:, None]
    return a % p

def extend(states, length, C, p, target=(0,0)):
    # Meet on two exact modular residues. Keep every tied key.
    g = len(C)-length
    assert 0 <= g <= 38, (p, g)
    split = g//2
    A = sums(C[length:length+split], p)
    B = sums(C[length+split:], p)
    key = B[0]*p+B[1]
    order = np.argsort(key)
    key = key[order]
    out = set()
    cache = {}
    for w in states:
        v = sig(w, C, p)
        t = ((target[0]-v[0]) % p, (target[1]-v[1]) % p)
        if t not in cache:
            wanted = ((t[0]-A[0]) % p)*p + ((t[1]-A[1]) % p)
            lo = key.searchsorted(wanted)
            hits = np.flatnonzero(key[np.minimum(lo, len(key)-1)] == wanted)
            hi = key.searchsorted(wanted[hits], side="right")
            cache[t] = [int(i) | (int(b) << split)
                        for i, e in zip(hits, hi) for b in order[lo[i]:e]]
        out.update(w | (u << length) for u in cache[t])
    return out

def run(n):
    j = n % 2
    first = 8147
    last_center = 3299
    assert isprime(first) and isprime(last_center)
    last_end = int(prevprime(2*last_center+1))
    L = n-first+1
    # Turn 2's complete unfolded end join, retaining only l=r.
    E = {0}
    alt = lambda d: sum(1 << i for i in range(1,d,2))
    if n & 1:
        E.add(alt(L))
    big_end = []
    peak = 0
    for p in reversed(list(primerange(last_end, first))):
        h = n-p
        E = extend(E, L, weights(h,p,j), p)
        L = h+1
        peak = max(peak,len(E))
        if len(E) > 2:
            big_end.append((p,len(E)))
    expected = {0, alt(L)} if n & 1 else {0}
    print(n, "end width", L, "words", len(E), "template-only", E == expected,
          "peak", peak, "exceptional end joins", big_end, flush=True)

    # For p near n/2, n=2p+h. Lucas and F(k)=F(n-k) give
    # sum w(u) F(p+u) = sum w(u) F(u), in both moment coordinates.
    # Check the RHS for every end survivor, not just for a representative.
    m = n//2
    first_c = 4079
    d = m-first_c+1
    S = {0, (1 << d)-1}  # complete central projections from turn 2
    peak = len(S)
    last_constant = first_c
    big_center = []
    for p in reversed(list(primerange(last_center, first_c))):
        h = n-2*p
        assert h < L
        W = weights(h,p,j)
        rhs = {sig(e & ((1 << (h+1))-1), W, p) for e in E}
        C = []
        for i in range(h//2+1):
            u = h//2-i
            a,b = W[u]
            if 2*u != h:
                c,f = W[h-u]
                a,b = a+c,b+f
            C.append((a % p, b % p))
        S = set().union(*(extend(S, d, C, p, t) for t in rhs))
        d = len(C)
        peak = max(peak,len(S))
        if S == {0,(1 << d)-1}:
            last_constant = p
        else:
            big_center.append((p,len(S)))
    print(n, "center width on half", d, "words", len(S),
          "peak",peak,"last all-constant checkpoint",last_constant,
          "exceptional center joins",big_center,flush=True)

    # Complement the constant central block to zero. For a largest occupied
    # t outside it, use the test x^j(c-x^2), c=(n-2t+2a)^2. Only earlier
    # terms of opposite sign can cancel the term at t, since F is binary.
    B = 1
    pref = [[0] for _ in range(4)]
    histogram = {}
    failed = []
    for t in range(last_constant):
        x = n-2*t
        w = B*x**j
        s = t & 1
        for a in range(1,17):
            c = (x+2*a)**2
            cut = max(0,t-a+1)
            lower = pref[2+s][cut] - c*pref[s][cut]
            upper = (c*(pref[1-s][t]-pref[1-s][cut])
                       -(pref[3-s][t]-pref[3-s][cut]))
            assert lower >= 0 and upper >= 0
            if w*(c-x*x) > lower+upper:
                histogram[a] = histogram.get(a,0)+1
                break
        else:
            failed.append(t)
        for k in range(4):
            pref[k].append(pref[k][-1] +
                           (w*(x*x if k>=2 else 1) if k%2 == s else 0))
        B = B*(n-t)//(t+1)
    print(n, "largest occupied indices tested",last_constant,
          "dominance witnesses by a",histogram,"not excluded",failed[:40],
          "total not excluded",len(failed),flush=True)

for n in (8247,8252,8253):
    run(n)
```
