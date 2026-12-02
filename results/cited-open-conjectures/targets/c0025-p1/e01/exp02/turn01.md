```python
from fractions import Fraction as F
from math import gcd, prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

I = np.eye(6, dtype=np.int16)
C = 2*I
for i, j in [(1,3), (3,4), (4,5), (5,6), (2,4)]:
    C[i-1,j-1] = C[j-1,i-1] = -1
S = [I - np.outer(e, e @ C) for e in I]

def orbit(x, moves):
    xs = [tuple(x)]
    seen = set(xs)
    for x in xs:
        for y in moves(np.array(x)):
            k = tuple(y)
            if k not in seen:
                seen.add(k)
                xs.append(k)
    return np.array(xs, dtype=np.int64)

weights = orbit(I[0], lambda x: (x @ s for s in S))
roots = orbit(I[0], lambda x: (s @ x for s in S))
assert len(weights) == 27 and len(roots) == 72
roots = roots[(roots >= 0).all(axis=1)]
assert len(roots) == 36
forms = roots @ C
wi = {tuple(x): i for i, x in enumerate(weights)}
def perm(xs):
    return [wi[tuple(x)] for x in xs]

edges = []
for r, a in zip(roots, forms):
    p = perm(weights - np.outer(weights @ r, a))
    edges.append([(i,j) for i,j in enumerate(p) if i < j])

W = [(I, "")]
remaining = {I.tobytes()}
for w, word in W:
    for i, s in enumerate(S, 1):
        v = w @ s
        k = v.tobytes()
        if k not in remaining:
            remaining.add(k)
            W.append((v, word + str(i)))
assert len(W) == 51840

classes = []
for w, word in W:
    if w.tobytes() not in remaining:
        continue
    orbit_w = [w]
    remaining.remove(w.tobytes())
    for u in orbit_w:
        for s in S:
            v = s @ u @ s
            k = v.tobytes()
            if k in remaining:
                remaining.remove(k)
                orbit_w.append(v)
    p = perm(weights @ w)
    cycles = []
    left = set(range(27))
    while left:
        i = min(left)
        cyc = []
        while i in left:
            left.remove(i)
            cyc.append(i)
            i = p[i]
        cycles.append(cyc)
    classes.append((word or "id", w, len(W)//len(orbit_w), p, cycles))
assert len(classes) == 25 and sum(F(1,c) for _,_,c,_,_ in classes) == 1

def fails(mask, p):
    parent = list(range(27))
    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    while mask:
        bit = mask & -mask
        mask -= bit
        for i,j in edges[bit.bit_length()-1]:
            parent[find(i)] = find(j)
    return all(find(i) != find(j) for i,j in enumerate(p))

def torus_matrix(q,w):
    M = sp.Matrix(q*w.astype(np.int64) - I)
    d = abs(int(M.det()))
    return M, d

def inverse_numerator(M,d):
    B = M.inv()*d
    assert all(x.is_Integer for x in B)
    return np.array(B.tolist(), dtype=np.int64)

def count(q,w,p,cycles):
    M,d = torus_matrix(q,w)
    if any(len(cyc) == 1 for cyc in cycles):
        return 0,d
    N = inverse_numerator(M,d)
    diag = list(map(int, hermite_normal_form(M).diagonal()))
    assert prod(diag) == d
    bits = 1 << np.arange(36, dtype=np.int64)
    hist = {}
    for lo in range(0,d,8192):
        digits = np.arange(lo,min(lo+8192,d),dtype=np.int64)
        cols = []
        for h in diag:
            cols.append(digits % h)
            digits = digits // h
        X = np.column_stack(cols) @ N.T % d
        if q == 2:
            assert len(np.unique(X,axis=0)) == len(X)
            assert not np.any(X @ np.array(M.tolist(),dtype=np.int64).T % d)
        masks = ((X @ forms.T) % d == 0) @ bits
        keys, ns = np.unique(masks, return_counts=True)
        for k,n in zip(keys.tolist(),ns.tolist()):
            hist[k] = hist.get(k,0) + n
    assert sum(hist.values()) == d
    return sum(n for k,n in hist.items() if fails(k,p)), d

target = F(89,325)
exact = {q:F(0) for q in (2,4,8)}
weyl = F(0)
weighted_cycles = F(0)
print("simple-reflection word | |C_W(w)| | (b,|T|) at q=2,4,8", flush=True)
for word,w,c,p,cycles in classes:
    if all(len(x)>1 for x in cycles):
        weyl += F(1,c)
        weighted_cycles += F(len(cycles),c)
    row = []
    for q in exact:
        b,d = count(q,w,p,cycles)
        row.append((b,d))
        exact[q] += F(b,c*d)
    print(word,c,*row,flush=True)
print("Weyl limit",weyl,"weighted number of cycles on deranging classes",weighted_cycles)
for q,v in exact.items():
    order = q**36 * prod(q**i-1 for i in [2,5,6,8,9,12]) // gcd(3,q-1)
    degree = (q**9-1)*(q**12-1)//((q-1)*(q**4-1))
    assert (order*v).denominator == 1
    print("q,degree,derangements,order,delta,delta-target:",q,degree,int(order*v),order,v,v-target)

# A fixed R_t-orbit forces (lambda*w-lambda)(t)=1 for at least one
# representative lambda of a w-cycle. The kernel fraction is 1/m,
# where m is the order of this character on T_w.
for q in (16,32,64,128):
    lower = F(0)
    for _,w,c,p,cycles in classes:
        if any(len(x)==1 for x in cycles):
            continue
        M,d = torus_matrix(q,w)
        N = inverse_numerator(M,d)
        loss = F(0)
        for cyc in cycles:
            a = weights[p[cyc[0]]] - weights[cyc[0]]
            loss += F(gcd(d,*map(int,a @ N)),d)
        lower += max(0,1-loss)/F(c)
    print("q, certified lower bound, margin:",q,lower,lower-target)

# In root-length-squared 2 normalization, ||lambda||=sqrt(4/3).
# For m*(lambda*w-lambda)=nu*(qw-I), a nonzero integral weight nu
# has norm >=1/sqrt(2), by pairing with a simple coroot. Thus
# m >= (q-1)*sqrt(3/32) > (q-1)/4, uniformly in w and the cycle.
tail = weyl - 4*weighted_cycles/255
print("uniform lower bound for q>=256, margin:",tail,tail-target)
```
