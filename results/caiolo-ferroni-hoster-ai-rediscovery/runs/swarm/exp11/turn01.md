```python
from math import comb
from itertools import product, permutations, accumulate
from collections import Counter
import sympy as sp

uv = (0, 3)
core = [(a, b) for a in range(3) for b in range(3, 6) if (a, b) != uv]
edges = core + [uv]

def nullity(mask):
    parent = list(range(6))
    def find(a):
        while a != parent[a]:
            a = parent[a]
        return a
    z = 0
    for e, (a, b) in enumerate(edges):
        if mask >> e & 1:
            a, b = find(a), find(b)
            if a == b:
                z += 1
            else:
                parent[a] = b
    return z

nu = [nullity(k) for k in range(512)]
def cyclic(k):
    return all(nu[k ^ (1 << e)] < nu[k] for e in range(9) if k >> e & 1)
def connected(k):
    return nu[k | 256] > nu[k]

# Independent Whitney subset sum at zero: a forest contains at most one
# edge of each link; all n links may survive only if K disconnects u,v.
forest_sum = sum((-1)**k.bit_count() for k in range(256) if nu[k] == 0)
joined_sum = sum((-1)**k.bit_count() for k in range(256) if nu[k] == 0 and connected(k))
print("signed core forest sums (all, endpoints joined):", forest_sum, joined_sum, flush=True)

actions = []
for p, q, flip in product(permutations((1, 2)), permutations((4, 5)), range(2)):
    v = [0, *p, 3, *q]
    if flip:
        v = [(a+3) % 6 for a in v]
    actions.append([core.index(tuple(sorted((v[a], v[b])))) for a,b in core])
canon = [min(sum(1 << perm[e] for e in range(8) if k >> e & 1)
             for perm in actions) for k in range(256)]

# B: just isolated digon choices and a cyclic core.
# X: a transversal exists, with at least one single link.
# Z: a transversal exists, with every link doubled.
valid = {'B': [k for k in range(256) if cyclic(k)],
         'X': [k for k in range(256) if cyclic(k | 256)]}
valid['Z'] = valid['X']
reps = {t: sorted({canon[k] for k in ks}, key=int.bit_count) for t,ks in valid.items()}
base = {(t,k): nu[k | (256 if t != 'B' else 0)] for t in reps for k in reps[t]}
print("core orbit counts:", {t:len(v) for t,v in reps.items()}, flush=True)

def subcounts(k,t,proper=False,disconnected=False):
    return Counter(canon[h] for h in valid[t] if (h & k) == h
                   and not (proper and h == k) and not (disconnected and connected(h)))
lower, same = {}, {}
for t in reps:
    for k in reps[t]:
        lower[t,k] = [(u,h,c) for u in ('B',) + (('X',) if t != 'B' else ())
                      for h,c in subcounts(k,u).items()]
        same[t,k] = [(t,h,c) for h,c in subcounts(k,t,proper=True).items()]
        if t != 'B':
            same[t,k] += [('B',h,c) for h,c in subcounts(k,'B',disconnected=(t=='Z')).items()]

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g

x = sp.Symbol('x')
def primitive_sturm(coeff):
    a = sp.Poly.from_list(coeff[::-1],x,domain=sp.ZZ).primitive()[1]
    b = a.diff().primitive()[1]
    seq = [a,b]
    while b.degree() > 0:
        # Positive-leading divisor makes pseudo-remainder a positive
        # multiple of the ordinary remainder, without changing that remainder's sign.
        c = -a.prem(b if b.LC()>0 else -b)
        if c.is_zero:
            break
        c = c.primitive()[1]
        a,b = b,c
        seq.append(b)
    def variations(v):
        s = [int(sp.sign(a)) for a in v if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (variations([s.LC()*(-1)**s.degree() for s in seq]),
            variations([s.TC() for s in seq]),seq[-1].degree())

H = {}
for i in range(37):
    for t in ('B','X','Z'):
        if t == 'Z' and i == 0:
            continue
        for k in reps[t]:
            R = i + base[t,k]
            if not R:
                H[t,k,i] = [1]
                continue
            # Work with (1-x)H: a Q_d multiplication is two shifted additions.
            a = [0]*(R+1)
            a[0] = (-1)**(R+1)
            a[R] = -a[0]
            def add(u,h,j,w):
                r = j + base[u,h]
                if not r:
                    return
                d = R-r
                assert d>0
                w *= (-1)**(d+1)
                for l,v in enumerate(H[u,h,j]):
                    y = w*v
                    a[l] += y
                    a[l+d+1] -= y
            for u,h,c in same[t,k]:
                add(u,h,i,c)
            for u,h,c in lower[t,k]:
                for j in range(i):
                    w = c*comb(i,j)
                    if u=='X':
                        w <<= i-j
                    add(u,h,j,w)
            a = list(accumulate(a))
            assert a.pop()==0 and a==a[::-1]
            H[t,k,i] = a
    if i < 4:
        continue
    h = H['Z',255,i]
    assert len(h)==i+4 and h[0]==forest_sum-(2**i)*joined_sum
    g = gamma(h)
    vl,vr,gcddeg = primitive_sturm(g)
    ok = g[-1]>0 and gcddeg==0 and vl-vr==len(g)-1
    if i in (4,5,6,12,24,36) or not ok:
        print("n",i,"H(0)",h[0],"gamma Sturm V(-inf),V(0),gcd degree",
              (vl,vr,gcddeg),"H low half" if i<=6 or not ok else "",
              h[:(len(h)+1)//2] if i<=6 or not ok else "",flush=True)
    if not ok:
        print("investigate full H:",h,flush=True)
        break
else:
    print("Every n from 4 through 36 passed the exact distinct-negative-root test.")
```
