```python
from collections import Counter, defaultdict
from math import comb
import sympy as sp

# Independent of the proposed split: use ordinary recurrent partitions
# and count reverse histories by inserting row sizes in order.
P = tuple(int(c == "B") for c in "WWBBBWWWBB")
p, h = len(P), 25
k = h + 2
m = k*p
roots = set()
for i in range(p):
    bits = (P[i:] + P[:i])*k
    roots.add(tuple(z for j,b in enumerate(bits, 1) if (z := m-j+b) > 0))
assert len(roots) == p
levels = [len(roots)] + [0]*h

for root in roots:
    # Within depth h, newly created rows have size <= h and cannot be
    # played: partition length falls by at most one per reverse step.
    assert len(root)-h-1 > h
    freq = Counter(m-z for z in root)
    for z in sorted(set(root), reverse=True):
        if z < len(root)-1:
            break
        i = root.index(z)
        child = tuple(a+1 for a in root[:i]+root[i+1:]) + (1,)*(z-len(root)+1)
        if child in roots:
            continue
        d = m-z
        assert d <= 2
        # The first move is fixed. Successive remaining offsets satisfy
        # e <= previous+2. Count words without using excursions or gates.
        dp = {(0, 0, 1): 1}
        for e in range(2*h+1):
            nxt = defaultdict(int)
            cap = freq[e] - int(e == d)
            for (a,b,t), count in dp.items():
                # Insert the new maximum e. Its runs may start just after
                # e-2 or e-1, or at the beginning of the remaining word.
                slots = a+b+int(e <= d+2)
                nxt[b,0,t] += count
                if slots:
                    for c in range(1, min(cap,h-t)+1):
                        nxt[b,c,t+c] += count*comb(slots+c-1,c)
            dp = nxt
        for (_,_,t), count in dp.items():
            levels[t] += count

print("stable levels 0..25:", levels)
x = sp.symbols("x")
M = sp.Matrix([[levels[t-j] for j in range(1,6)] for t in range(21,26)])
q = [1] + list(M.inv()*sp.Matrix([-levels[t] for t in range(21,26)]))
Q = sp.Poly.from_list(q[::-1],x)
prod = [sum(q[j]*levels[t-j] for j in range(min(t,5)+1)) for t in range(h+1)]
N = sp.Poly.from_list(prod[::-1],x)
print("N, Q:", N.as_expr(), Q.as_expr())
print("cross-product degree bound:", max(2*p+Q.degree(),p+N.degree()))
a,b = [sp.Poly(f.as_expr(),x,modulus=5) for f in (N,Q)]
print("degrees mod 5:", a.degree(),b.degree())
while b.degree() > 0:
    r = a.rem(b)
    assert not r.is_zero
    if r.degree() > 0:
        r = r.monic()
    print("remainder mod 5:", r.as_expr())
    a,b = b,r
```
