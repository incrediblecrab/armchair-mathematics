```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd

V = tuple(range(1, 13))
E = set(combinations(V, 2)) - {(a, a+1) for a in range(1, 12, 2)}

def graph_parts(vertices):
    edges = {e for e in E if set(e) <= set(vertices)}
    missing = sorted(set(combinations(vertices, 2)) - edges)
    paired = [v for e in missing for v in e]
    assert len(set(paired)) == len(paired)
    assert all(any(tuple(sorted((a,c))) in edges and tuple(sorted((b,c))) in edges
                   for c in vertices) for a,b in missing)
    return missing + [(v,) for v in vertices if v not in paired], len(edges)

def count(parts, m):
    # Polar potentials satisfy |p_a-p_b|<=1 on edges; normalize min p=0.
    # If max p<=1, their maximum pairing with x of sum zero is sum(x_i^+).
    # Otherwise the max and min occur at a missing pair a,b. Write max p=1+t;
    # every other coordinate lies in [t,1]. Thus p is a convex combination
    # with weights t,1-t of (2 at a,0 at b,1 elsewhere) and a cube potential.
    # Both kinds of potentials are feasible, so the remaining constraints on x
    # are precisely |x_a-x_b|<=m on the missing pairs.
    totals = {(0,0): 1}
    for part in parts:
        local = Counter()
        for x in product(range(-m,m+1), repeat=len(part)):
            if max(x)-min(x) <= m:
                p = sum(v for v in x if v > 0)
                n = -sum(v for v in x if v < 0)
                if p <= m and n <= m:
                    local[p,n] += 1
        new = Counter()
        for (p,n), k in totals.items():
            for (q,r), h in local.items():
                if p+q <= m and n+r <= m:
                    new[p+q,n+r] += k*h
        totals = new
    return sum(totals.get((v,v),0) for v in range(m+1))

def derivative(a):
    return [j*a[j] for j in range(1,len(a))]

def sturm(q):
    seq = [q, derivative(q)]
    while True:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c = F(a[-1], b[-1])
            for j,h in enumerate(b):
                a[shift+j] -= c*h
            while a and not a[-1]:
                a.pop()
        if not a:
            return seq
        seq.append([-h for h in a])

def sign(x):
    return int(x>0) - int(x<0)

def variations(s):
    v = [k for k in s if k]
    return sum(a!=b for a,b in zip(v,v[1:]))

def verify(vertices):
    parts, edges = graph_parts(vertices)
    d = len(vertices)-1  # Connected: edge differences span the sum-zero hyperplane.
    counts = [count(parts,m) for m in range(d+1)]
    assert counts[1] == 1+2*edges
    delta = [sum((-1)**k*comb(d+1,k)*counts[j-k] for k in range(j+1))
             for j in range(d+1)]
    print("parts, edges, H(0..d), delta:", list(map(len,parts)), edges, counts, delta)

    # Newton interpolation, computing 2^d*d!*H((t-1)/2) in ascending powers.
    row, basis, coeff = counts[:], [1], [0]*(d+1)
    for k in range(d+1):
        weight = row[0]*2**(d-k)*(factorial(d)//factorial(k))
        for j,h in enumerate(basis):
            coeff[j] += weight*h
        basis = [a-(2*k+1)*b for a,b in zip([0]+basis, basis+[0])]
        row = [b-a for a,b in zip(row,row[1:])]

    # t=i*z and multiplication by i^(-d).
    assert all(not coeff[j] for j in range(1-d%2,d+1,2))
    A = [h*(-1 if (d-j)%4==2 else 1) for j,h in enumerate(coeff)]
    content = gcd(*A)
    q = [h//content for h in A[d%2::2]]
    seq = sturm(q)
    lo, hi = [sign(p[0]) for p in seq], [sign(p[-1]) for p in seq]
    print("content, Q descending:", content, q[::-1])
    print("Sturm degrees, signs at 0,+inf:", [len(p)-1 for p in seq], lo, hi)
    assert q[0] and len(seq[-1]) == 1
    on = d%2 + 2*(variations(lo)-variations(hi))
    print("roots on/off R:", on, d-on)
    return A, 2**d*factorial(d)

A, a = verify(V)
B, b = verify(V[:-1])
def at(x, p):
    return sum(h*x**j for j,h in enumerate(p))
x = F(3,2)  # z=2y for y=3/4.
print("Wronskian:", 2*(at(x,derivative(A))*at(x,B)-at(x,A)*at(x,derivative(B)))/(a*b))
```
