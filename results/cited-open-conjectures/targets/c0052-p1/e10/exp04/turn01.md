```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod

P, Q = (0, 1, 3, 4, 6), (0, 2, 3, 5, 6)
offsets = sorted({p-q for p in P for q in Q})
ref = (1, 4, 0)
start = 8

# Enumerate the size-four prefixes directly from plane-tree shapes and labels.
def prefix_weights(word):
    labels = tuple(k for k, r in enumerate(word, 1) for _ in range(r))
    assignments = set(permutations(labels))
    ans = Counter()
    for tail in product(range(1, 5), repeat=3):
        depth = (0, 1) + tail
        if any(v > u+1 for u, v in zip(depth, depth[1:])):
            continue
        parent = [max(j for j in range(i) if depth[j] == depth[i]-1)
                  for i in range(1, 5)]
        kids = [[i for i in range(1, 5) if parent[i-1] == j] for j in range(5)]
        for assignment in assignments:
            label = (0,) + assignment
            if any(label[i] < label[parent[i-1]] for i in range(1, 5)):
                continue
            if any(label[i] > label[j] for ch in kids for i,j in zip(ch,ch[1:])):
                continue
            a = [0, 0, 0]
            for i, ch in enumerate(kids):
                a[2 if len(ch) % 2 else depth[i] % 2] += 1
            ans[tuple(a)] += 1
    return tuple(sorted(ans.items()))

groups = defaultdict(list)
for mask in range(8):
    cuts = [0] + [k for k in range(1,4) if mask & (1 << (k-1))] + [4]
    word = tuple(v-u for u,v in zip(cuts,cuts[1:]))
    groups[prefix_weights(word)].append(word)
assert len(groups) == 4
for weights, words in groups.items():
    print("prefixes", words, "raw weights", weights, flush=True)

def det(rows):
    a = [list(row) for row in rows]
    sign = previous = 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k,len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        v = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j] = (v*a[i][j]-a[i][k]*a[k][j]) // previous
        previous = v
    return sign*a[-1][-1]

# K(a,b) = G prod_k (b_k+h_k-1)!/(h_k! b_k!), h=(r+a-b)/2.
# G = prod_k(r+a_k) - sum_k h_k prod_{l!=k}(r+a_l), of degree <= 2.
bs, hs, us = (4,2,6), (4,5,3), (8,7,9)
atoms = sorted({a for weights in groups for a,_ in weights})
def shifts(a,s):
    b = (0, 1+2*s, 5-2*s)
    h = tuple((1+v-w)//2 for v,w in zip(a,b))
    assert all((1+v-w) % 2 == 0 for v,w in zip(a,b))
    return b, h, tuple(v+w-1 for v,w in zip(b,h))

sh = {(a,s): shifts(a,s) for a in atoms for s in offsets}
B = tuple(max(v[0][k] for v in sh.values()) for k in range(3))
H = tuple(max(v[1][k] for v in sh.values()) for k in range(3))
U = tuple(min(v[2][k] for v in sh.values()) for k in range(3))
print("offsets", offsets, "Umin,Hmax,Bmax", U,H,B)

# D is K(ref,b(0)) divided by the common factorial scale with shifts U,H,B.
# Multiplying every reference-normalized entry by this same positive D
# gives the polynomial entries below.
factors = {}
for key,(b,h,u) in sh.items():
    factors[key] = [(slope,c) for slopes,lo,hi in
                    ((us,U,u),(hs,h,H),(bs,b,B))
                    for slope,l,v in zip(slopes,lo,hi) for c in range(l+1,v+1)]
assert all(start*s+c > 0 for fs in factors.values() for s,c in fs)
bound = 5*max(len(fs)+2 for fs in factors.values())
print("entry factor lengths", sorted({len(fs) for fs in factors.values()}),
      "determinant degree bound", bound, flush=True)

@cache
def scaled(n,a,s):
    r = 12*n+1
    b,h,u = sh[a,s]
    h = tuple(v*n+c for v,c in zip(hs,h))
    R = tuple(r+v for v in a)
    G = prod(R) - sum(h[k]*R[(k+1)%3]*R[(k+2)%3] for k in range(3))
    return G*prod(v*n+c for v,c in factors[a,s])

@cache
def raw(n,a,s):
    j, d, r = n+s, 4*n+2, 12*n+1
    b = (4*n, 2*j+1, 2*(d-j)+1)
    h = tuple((v+r-w)//2 for v,w in zip(a,b))
    diag = [comb(w+k,k) for w,k in zip(b,h)]
    off = [-comb(w+k-1,k-1) if k else 0 for w,k in zip(b,h)]
    return det([[diag[j] if i==j else off[j] for j in range(3)] for i in range(3)])

def matrix(c):
    return [[c[p-q] for q in Q] for p in P]

def shifted_coeffs(values):
    work, newton, k = values[:], [], 0
    while work:
        v,rem = divmod(work[0],factorial(k))
        assert not rem
        newton.append(v)
        work = [b-a for a,b in zip(work,work[1:])]
        k += 1
    while newton and not newton[-1]:
        newton.pop()
    coeff = []
    for k in reversed(range(len(newton))):
        coeff = ([newton[k]] + coeff) if not coeff else (
            [newton[k]-k*coeff[0]] +
            [a-k*b for a,b in zip(coeff,coeff[1:])] + [coeff[-1]])
    return coeff

for weights, words in groups.items():
    def entries(n, fn):
        return {s:sum(mult*fn(n,a,s) for a,mult in weights) for s in offsets}
    c8, f8 = entries(start,raw), entries(start,scaled)
    assert raw(start,ref,0) > 0 and scaled(start,ref,0) > 0
    assert all(c8[s]*scaled(start,ref,0) == f8[s]*raw(start,ref,0) for s in offsets)
    vals, diagvals = [], []
    for n in range(start,start+bound+1):
        mat = matrix(entries(n,scaled))
        vals.append(det(mat))
        diagvals.append(prod(mat[k][k] for k in range(5)))
        if vals[-1] < 0:
            orig = matrix(entries(n,raw))
            print("COUNTEREXAMPLE", words[0]+(12*n+1,), "n,i",n,2*n,
                  "matrix",orig,"det",det(orig),flush=True)
            break
    if len(vals) < bound+1:
        continue
    f,g = shifted_coeffs(vals), shifted_coeffs(diagvals)
    for n in (start+bound+1, 2*bound+start):
        assert sum(v*(n-start)**k for k,v in enumerate(f)) == det(matrix(entries(n,scaled)))
    signs = [1 if v>0 else -1 for v in f if v]
    print("prefix",words[0],"unscaled det at n=8", det(matrix(c8)))
    print("degree",len(f)-1,"shifted (+,0,-)",
          (sum(v>0 for v in f),f.count(0),sum(v<0 for v in f)),
          "Descartes variations above 8",sum(a!=b for a,b in zip(signs,signs[1:])),
          "sign at 8",(f[0]>0)-(f[0]<0),
          "det/diagonal product asymptotic: power, constant",
          len(f)-len(g),Fraction(f[-1],g[-1]),flush=True)
```
