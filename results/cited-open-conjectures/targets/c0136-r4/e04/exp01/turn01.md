```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import comb, factorial, lcm, prod
from sympy import factorint, primerange

G = 13
odd = [1]  # odd[d] = (2d+1)!!
for d in range(1, 3 * G + 1):
    odd.append((2 * d + 1) * odd[-1])

def partitions(s, lo=1):
    if s == 0:
        yield ()
    for k in range(lo, s + 1):
        for tail in partitions(s - k, k):
            yield (k,) + tail

def ordered(t):
    return tuple(sorted(t))

def groups(t):
    return [(e, len(tuple(run))) for e, run in groupby(t)]

def labeled_splits(runs):
    # Return both subtuples, the left degree excess, and the number of
    # labeled allocations represented by this choice of multiplicities.
    choices = [
        [((e,) * j, (e,) * (m-j), j * (e-1), comb(m, j))
         for j in range(m + 1)]
        for e, m in runs
    ]
    def visit(i, left, right, excess, mult):
        if i == len(choices):
            yield left, right, excess, mult
            return
        for L, R, s, c in choices[i]:
            yield from visit(i+1, left+L, right+R, excess+s, mult*c)
    yield from visit(0, (), (), 0, 1)

@cache
def W(g, t):
    # W = 24^g g! * product_i (2t_i+1)!! * <prod_i tau_(t_i)>_g.
    n = len(t)
    assert g >= 0 and n and 2*g-2+n > 0 and sum(t) == 3*g-3+n
    if g == 0:
        return (factorial(n-3) // prod(factorial(e) for e in t)
                * prod(odd[e] for e in t))
    if n == 1:
        return odd[t[0]]  # one-point formula, paper (16)

    k, rest = t[0], t[1:]
    if k == 1:
        return 3 * (2*g-2+len(rest)) * W(g, rest)

    runs = groups(rest)
    merge = 0
    pos = 0
    for e, m in runs:
        if k+e >= 1:
            child = ordered(rest[:pos] + rest[pos+1:] + (k+e-1,))
            merge += m * (2*e+1) * W(g, child)
        pos += m
    if k == 0:
        return merge  # string equation

    pairs = [(a, k-2-a, 1 if a == k-2-a else 2)
             for a in range((k-2)//2 + 1)]
    nonsep = sum(c * W(g-1, ordered(rest+(a,b))) for a,b,c in pairs)
    sep = 0
    for L, R, s, mult in labeled_splits(runs):
        for a,b,c in pairs:
            # Dimension on the left forces 3h = sum_{e in L}(e-1)+a+2.
            h, rem = divmod(s+a+2, 3)
            if rem or h > g:
                continue
            if 2*h-1+len(L) <= 0 or 2*(g-h)-1+len(R) <= 0:
                continue
            sep += (mult*c*comb(g,h) * W(h, ordered(L+(a,)))
                    * W(g-h, ordered(R+(b,))))
    assert sep % 2 == 0
    return merge + 12*g*nonsep + sep//2

tuples = sorted((tuple(k+1 for k in lam) for lam in partitions(3*G-3)),
                key=lambda t: (len(t), t))
assert len(tuples) == len(set(tuples)) == 17977
scale = 24**G * factorial(G)
D = 1
rows = []
for t in tuples:
    assert min(t) >= 2 and sum(t) == 3*G-3+len(t)
    x = Fraction(W(G,t), scale * prod(odd[e] for e in t))
    rows.append((t,x))
    D = lcm(D,x.denominator)
assert rows[0] == ((37,), Fraction(1,scale))

def vp(d,p):
    e = 0
    while d % p == 0:
        d //= p
        e += 1
    return e

fac = {int(p): int(e) for p,e in factorint(D).items()}
print("partitions:",len(rows), "LCM:",D, "factorization:",fac)
print("5-adic denominator histogram:",
      sorted(Counter(vp(x.denominator,5) for t,x in rows).items()))
for p,e in sorted(fac.items()):
    t,x = next((t,x) for t,x in rows if vp(x.denominator,p) == e)
    print("prime:",p,"maximum:",e,"tuple:",t,"reduced integral:",x)
print("mismatches (prime, observed, predicted):",
      [(p,fac.get(p,0),26//(p-1))
       for p in primerange(5,max(28,max(fac)+1))
       if fac.get(p,0) != 26//(p-1)])
```
