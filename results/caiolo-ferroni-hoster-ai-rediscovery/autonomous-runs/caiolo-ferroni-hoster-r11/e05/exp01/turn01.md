```python
from functools import cache
from itertools import product, zip_longest
from math import comb, gcd, prod
from collections import Counter
import numpy as np

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def ranks(mask):
    return [i+1 for i in range(mask.bit_length()) if (mask >> i) & 1]

@cache
def splits(mask, a, b):
    # A weak rank sequence in a child uniquely determines its repetitions,
    # bottom and top once the rank split has been fixed.
    rs = ranks(mask)
    gaps = [v-u for u, v in zip([0]+rs, rs)]
    counts = Counter()
    for steps in product(*(range(d+1) for d in gaps)):
        i = A = B = 0
        for h, di in zip(rs, steps):
            i += di
            j = h-i
            if i > a or j > b:
                break
            if 0 < i < a:
                A |= 1 << (i-1)
            if 0 < j < b:
                B |= 1 << (j-1)
        else:
            counts[A, B] += 1
    return tuple((A, B, k) for (A, B), k in counts.items())

@cache
def weight(r, mask):
    # In K^{-1}B, pair the chain stopping at its last proper flat
    # with the same chain followed by the top: the last factor is B_D-K_D.
    rs = ranks(mask)
    gaps = [v-u for u, v in zip([0]+rs, rs+[r])]
    p = [(-1)**(r+len(rs)+1)]
    for i, d in enumerate(gaps):
        u = [0]*(len(p)+d-(i == len(gaps)-1))
        for j, c in enumerate(p):
            for k in range(d+1-(i == len(gaps)-1)):
                u[j+k] += c
        p = u
    assert len(p) == r and p == p[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(p[j]-sum(c*comb(r-1-2*i, j-i) for i, c in enumerate(g)))
    return tuple(g)

def labels(s):
    return [('U', s, n) for n in (s, s+3, s+19, 1009)] + [
        ('P', s, q) for q in (2, 11, 64, 257)]

@cache
def leaf(L):
    kind, s, v = L
    f = []
    for mask in range(1 << (s-1)):
        upper = v if kind == 'U' else s
        c = 1
        for j in reversed(ranks(mask)):
            c *= comb(upper, j) if kind == 'U' else gaussian(upper, j, v)
            upper = j
        f.append(c)
    mu = [(-1)**j*(comb(v, j) if kind == 'U' else
           gaussian(s, j, v)*v**(j*(j-1)//2)) for j in range(s)]
    return tuple(f), tuple(mu+[-sum(mu)])

@cache
def branch(a, s, t):
    assert max(s,t) < a < s+t
    patterns = [splits(mask,s,t) for mask in range(1 << (a-1))]
    names, flags, mus = [], [], []
    for L, R in product(labels(s), labels(t)):
        lf, lm = leaf(L)
        rf, rm = leaf(R)
        names.append((L,R))
        flags.append([sum(k*lf[i]*rf[j] for i,j,k in row) for row in patterns])
        mu = [sum(lm[i]*rm[h-i] for i in range(max(0,h-t),min(s,h)+1))
              for h in range(a)]
        mus.append(mu+[-sum(mu)])
    return names, np.array(flags,dtype=object), np.array(mus,dtype=object)

@cache
def kernel(r, a, b):
    assert max(a,b) < r < a+b
    m = (r-1)//2
    T = np.zeros((m+1, 1 << (a-1), 1 << (b-1)),dtype=object)
    for mask in range(1 << (r-1)):
        w = weight(r,mask)
        for i,j,k in splits(mask,a,b):
            for z,c in enumerate(w):
                T[z,i,j] += c*k
    return T

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [v//d for v in p] if d > 1 else p

def variations(s):
    s = [x > 0 for x in s if x]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(p):
    # Primitive pseudo-remainders, scaled only by POSITIVE integers.
    # Return negative roots (distinct, with multiplicity), and endpoint variations.
    p = primitive(list(p))
    a, b = p, primitive([i*p[i] for i in range(1,len(p))])
    chain = [a]
    while b:
        chain.append(b)
        w = a[:]
        while w and len(w) >= len(b):
            lead, u, shift = b[-1], w[-1], len(w)-len(b)
            w = [abs(lead)*c for c in w]
            u *= 1 if lead > 0 else -1
            for i,c in enumerate(b):
                w[shift+i] -= u*c
            w = primitive(w)
        a,b = b, [-v for v in w]
    left = variations([(-1)**(len(q)-1)*q[-1] for q in chain])
    right = variations([q[0] for q in chain])
    distinct = left-right
    extra = sturm(chain[-1])[1] if len(chain[-1]) > 1 else 0
    return distinct, distinct+extra, (left,right)

def cubic(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def run(layout):
    r,a,b,s,t,u,v = layout
    N,F,M = branch(a,s,t)
    O,G,J = branch(b,u,v)
    gamma = [(F @ W) @ G.T for W in kernel(r,a,b)]
    C = np.array([[(-1)**(r+1)*int(i+j < r) for j in range(b+1)]
                  for i in range(a+1)],dtype=object)
    assert np.array_equal(gamma[0], (M @ C) @ J.T)
    hist = Counter()
    min_disc = None
    worst_ratio = None
    for i,j in product(range(len(N)),range(len(O))):
        g = tuple(int(z[i,j]) for z in gamma)
        assert all(c > 0 for c in g)
        if r == 7:
            D = cubic(g)
            hist['disc+' if D > 0 else 'disc0' if D == 0 else 'disc-'] += 1
            if min_disc is None or D < min_disc:
                min_disc = D
            ok = D > 0 or (D == 0 and sturm(g)[1] == 3)
        else:
            distinct, total, pair = sturm(g)
            hist[distinct,total,pair] += 1
            ok = total == 4
        if not ok:
            print("ROOT-COUNT FAILURE",layout,N[i],O[j],g,sturm(g),flush=True)
            return False
        for h in range(1,len(g)-1):
            num,den = g[h]**2,g[h-1]*g[h+1]
            if worst_ratio is None or num*worst_ratio[1] < worst_ratio[0]*den:
                worst_ratio = num,den,i,j,h
    num,den,i,j,h = worst_ratio
    print("layout",layout,"cases",len(N)*len(O),"root tests",dict(hist),
          "min disc",min_disc,"min adjacent ratio floor(1000*Q)",1000*num//den,
          "at",N[i],O[j],"index",h,flush=True)
    if a <= 4 and (r,a,b) in ((7,4,4),(9,4,6)):
        i,j = 7, 5*8+2
        print("mixed example",layout,N[i],O[j],
              tuple(int(z[i,j]) for z in gamma),flush=True)
    return True

assert tuple(sum(weight(3,m)[i]*leaf(('U',3,4))[0][m] for m in range(4))
             for i in range(2)) == (3,5)
assert sturm([4,8,5,1])[:2] == (2,3)
assert sturm([1,0,2,0,1])[:2] == (0,0)

layouts = [
 (7,4,4,2,3,3,3), (9,4,6,2,3,4,4),
 (7,3,5,2,2,3,4), (9,5,5,3,3,3,4),
 (7,4,6,3,3,4,5), (9,3,7,2,2,4,5),
 (7,5,5,3,4,2,4), (9,5,7,3,4,4,6),
 (7,3,6,2,2,3,5), (9,6,6,4,4,3,5),
 (7,4,5,3,3,3,3), (9,4,7,3,3,3,5)]
for layout in layouts:
    if not run(layout):
        break
else:
    print("Completed all", len(layouts)*8**4, "ordered parameter assignments.")
```
