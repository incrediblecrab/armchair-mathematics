```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

def ear_table(p):
    s = tuple(p[i] + p[i-1] for i in range(3))
    stride = (1, s[0]+1, (s[0]+1)*(s[1]+1))
    w = (3**sum(p)).bit_length()
    w = (w+7)//8
    G = 1
    for i, power in enumerate(p):
        for _ in range(power):
            G += (G + (G << (8*w*stride[i]))) << (8*w*stride[(i+1)%3])
    raw = G.to_bytes(w*prod(v+1 for v in s), "little")
    g = [int.from_bytes(raw[i:i+w], "little") for i in range(0,len(raw),w)]
    assert sum(g) == 3**sum(p)
    return s,stride,g

def direct_numerator(p):
    # Seven expanded terms of each rotated Ptolemy numerator, in (a,u) order.
    F = {(0,)*6: 1}
    for i,power in enumerate(p):
        j,r = (i+1)%3,(i+2)%3
        terms = [(i,), (i,i), (i,j), (i,i,j),
                 (r,3+j), (r,i,3+j), (j,3+i,3+j)]
        shifts = [tuple(t.count(v) for v in range(6)) for t in terms]
        for _ in range(power):
            H = Counter()
            for alpha,c in F.items():
                for v in shifts:
                    H[tuple(a+b for a,b in zip(alpha,v))] += c
            F = H
    return F

tot = Counter()
for m,h in product(range(2,17), (0,1,3)):
    p = (m,m,m+h)
    s,stride,g = ear_table(p)
    stats = Counter()
    for e in product(*(range(v+1) for v in s)):
        off = sum(a*b for a,b in zip(e,stride))
        if not g[off]:
            continue
        t = tuple(v-q for v,q in zip(s,e))
        # At e the allowable k form a box with side lengths t_i+1.
        box = prod(v+1 for v in t)
        stats["Laurent support points"] += box
        for j in range(3):
            l,r = (j+1)%3,(j+2)%3
            fibers = (t[l]+1)*(t[r]+1)
            stats["central nonzero slices"] += fibers
            stats["central positive-neighbor tests"] += fibers*max(0,t[j]-1)
            prev = e[j]>0 and g[off-stride[j]]>0
            nxt = e[j]<s[j] and g[off+stride[j]]>0
            # Count starts of ear slices: support is an interval by the g scan
            # and the linear box inequalities. Subtract overlap with previous box.
            stats["ear nonzero slices"] += box - (t[j]+1)*t[l]*t[r]*int(prev)
            if prev and nxt:
                stats["ear positive-neighbor tests"] += t[j]*max(0,t[l]-1)*max(0,t[r]-1)
    if (m,h) == (2,0):
        F = direct_numerator(p)
        assert len(F) == stats["Laurent support points"]
        for alpha,c in F.items():
            k,e = alpha[:3],alpha[3:]
            lower = [k[i]-p[i]-e[i-1]+e[(i+1)%3] for i in range(3)]
            assert all(0<=lower[i]<=s[i]-e[i] for i in range(3))
            assert c == g[sum(a*b for a,b in zip(e,stride))]*prod(
                comb(s[i]-e[i],lower[i]) for i in range(3))
        print("Ptolemy numerator coefficients checked directly at (2,0):",len(F))
    tot.update(stats)
print("All 45 products:",dict(tot))
assert tot["ear positive-neighbor tests"] == 2915499290

# Independent Ptolemy extraction at the previously minimizing full ear triple:
# e2=0 forces factor 1 to take only its no-ear term, and rules out
# paired ears in factor 2. e1=6 chooses six nonconstant ear terms in
# factor 0. Extracting a0^10 uses its minimum possible power, leaving
# C(16,6)*a1^16*(1+a1)^26*(1+a2)^35*(a2+a1*u0)^25.
def boundary_coeff(q):
    return comb(16,6)*comb(25,q)*comb(26,25-q)*comb(35,5+q)
R = Fraction(boundary_coeff(12)**2, boundary_coeff(11)*boundary_coeff(13))
assert R == Fraction(13034,8619)
print("Independently extracted minimum full ear ratio:",R)
```
