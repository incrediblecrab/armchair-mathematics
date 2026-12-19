```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import gcd, lcm

P = 101

@cache
def compositions(n):
    return tuple((a, b, c, n-a-b-c)
                 for a in range(n+1)
                 for b in range(n-a+1)
                 for c in range(n-a-b+1))

@cache
def arrays(u, v):
    return tuple(sorted(tuple(zip(x, y))
                        for x in compositions(u) for y in compositions(v)
                        if all((x[j]+y[j]) % 2 == (j >= 2) for j in range(4))))

def canonical(A, s, t):
    a, b, c, d = A
    if (a == b and s == -1) or (c == d and t == -1):
        return None, 0
    z = 1
    if a > b:
        a, b, z = b, a, z*s
    if c > d:
        c, d, z = d, c, z*t
    return (a, b, c, d), z

def matrix(k, s, t):
    cols = [A for A in arrays(k, k) if canonical(A, s, t)[0] == A]
    idx = {A:i for i, A in enumerate(cols)}
    labels, rows = [], []
    for h in range(2, 2*k+1, 2):
        for u in range(max(0, h-k), min(k, h)+1):
            v = h-u
            for C in arrays(k-u, k-v):
                if canonical(C, s, t)[0] != C:
                    continue
                row = {}
                for j, (a, b) in enumerate(C):
                    A = C[:j] + ((a+u, b+v),) + C[j+1:]
                    rep, z = canonical(A, s, t)
                    if z:
                        i = idx[rep]
                        m, n = row.get(i, (0, 0))
                        row[i] = (m+z, n+z*(a+b))
                labels.append(((u, v), C))
                rows.append({i:x for i,x in row.items() if x != (0, 0)})
    return cols, labels, rows

def primitive(v):
    g = 0
    for a in v.values():
        g = gcd(g, a)
    if g > 1:
        return {i:a//g for i,a in v.items()}
    return v

def classical(rows, n):
    piv = {}
    for row in rows:
        v = {i:a for i,(a,b) in row.items() if a}
        while v:
            j = min(v)
            if j not in piv:
                piv[j] = primitive(v)
                break
            w = piv[j]
            g = gcd(w[j], v[j])
            a, b = w[j]//g, v[j]//g
            v = {i:a*v.get(i,0)-b*w.get(i,0) for i in v.keys() | w.keys()}
            v = primitive({i:x for i,x in v.items() if x})
    free = sorted(set(range(n)) - piv.keys())
    kernel = []
    for f in free:
        x = [Fraction(i == f) for i in range(n)]
        for j in sorted(piv, reverse=True):
            w = piv[j]
            x[j] = -sum((a*x[i] for i,a in w.items() if i != j), Fraction(0))/w[j]
        den = lcm(*(a.denominator for a in x))
        y = {i:int(a*den) for i,a in enumerate(x) if a}
        assert all(sum(a*y.get(i,0) for i,(a,b) in row.items()) == 0 for row in rows)
        kernel.append(y)
    return len(piv), kernel

def modrank(rows, q):
    piv, witnesses, det = {}, [], 1
    for h, row in enumerate(rows):
        v = {i:(a+q*b) % P for i,(a,b) in row.items() if (a+q*b) % P}
        while v:
            j = min(v)
            z = v[j]
            if j not in piv:
                iz = pow(z, -1, P)
                piv[j] = {i:a*iz % P for i,a in v.items()}
                det = det*z % P
                witnesses.append((h,j,det))
                break
            for i,a in piv[j].items():
                b = (v.get(i,0)-z*a) % P
                if b:
                    v[i] = b
                else:
                    v.pop(i,None)
    return witnesses

for k in (5,6):
    total_cols = total_null = 0
    for s,t in product((1,-1), repeat=2):
        cols, labels, rows = matrix(k,s,t)
        r, ker = classical(rows, len(cols))
        w0, w1, w2 = (modrank(rows,q) for q in (0,1,2))
        total_cols += len(cols)
        total_null += len(ker)
        print("k, swaps, rows, cols, rank_Q(0), null_Q(0), ranks_mod101(0,1,2):",
              k,(s,t),len(rows),len(cols),r,len(ker),tuple(map(len,(w0,w1,w2))),
              flush=True)
        for q,w in ((1,w1),(2,w2)):
            if len(w) > r:
                sub = w[:r+1]
                print("HIT k, swaps, q, determinant mod 101:", k,(s,t),q,sub[-1][2])
                print("Zero-based row indices:", [i for i,j,z in sub])
                print("Zero-based column indices in matching order:", [j for i,j,z in sub])
                print("Classical integer kernel (column index: coefficient):", ker)
                if len(w0) == r:
                    print("Classical rank minor, rows:", [i for i,j,z in w0])
                    print("Classical rank minor, columns:", [j for i,j,z in w0])
                    print("Classical rank minor determinant mod 101:", w0[-1][2])
    assert total_cols == len(arrays(k,k))
    print("Bidegree, parity-sector dimension, classical harmonic dimension:",
          (k,k),total_cols,total_null,flush=True)
```
