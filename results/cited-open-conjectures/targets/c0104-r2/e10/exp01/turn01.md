```python
from itertools import permutations
from math import factorial, prod

G = (2, 3, 4, 6, 8, 12, 16, 24)
fac = [factorial(k) for k in range(217)]
perms = [(s, (-1)**sum(s[i] > s[j] for i in range(5) for j in range(i+1, 5)))
         for s in permutations(range(5))]

def falling_coeffs(values):
    out = []
    while values:
        c, rem = divmod(values[0], fac[len(out)])
        assert rem == 0
        out.append(c)
        values = [b-a for a, b in zip(values, values[1:])]
    return out

def monomials(falling):
    c = [falling[-1]]
    for k in range(len(falling)-2, -1, -1):
        c = ([falling[k] - k*c[0]]
             + [a-k*b for a, b in zip(c, c[1:])] + [c[-1]])
    return c

def horner(c, z):
    value = 0
    for h in reversed(c):
        value = value*z + h
    return value

def scan(p, q):
    I = (0, 1, p, p+1, 2*p)
    J = (0, 1, q, 2*q, 2*q+1)
    D = sum(I) + sum(J)
    L = D-4
    indices = sorted({i+j for i in I for j in J if i+j >= 2})

    def moments(a, b):
        d = a-b
        P = {0: 1, 1: 1}
        for n in indices:
            P[n] = (prod(range(1+n*b+d, 1+n*a, d)) if d
                    else (1+n*a)**(n-1))
        return P

    def node(a, b):
        s = a+b
        if s == 0:
            return 0  # Only called at (0,0): every entry is 1.
        P = moments(a, b)
        # Condense on rows and columns (0,1), whose determinant is s.
        A,B,C,E,F,K,M,N,R = (
            s*(P[i+j]-P[i]*P[j]) - (P[i+1]-P[i])*(P[j+1]-P[j])
            for i in I[2:] for j in J[2:])
        h, rem = divmod(A*(F*R-K*N)-B*(E*R-K*M)+C*(E*N-F*M), s*s)
        assert rem == 0
        return h

    # Total-degree interpolation on a+b <= L. Reflect only a,b, never p,q.
    T = [[0]*(L-i+1) for i in range(L+1)]
    for i in range(L+1):
        for j in range(min(i, L-i)+1):
            T[i][j] = T[j][i] = node(i, j)
    T = [falling_coeffs(row) for row in T]
    U = [monomials(falling_coeffs([T[i][k] for i in range(L-k+1)]))
         for k in range(L+1)]
    C = [monomials([U[k][u] for k in range(L-u+1)]) for u in range(L+1)]
    assert all(c == C[v][u] for u, row in enumerate(C) for v, c in enumerate(row))

    # Off-grid check against the uncondensed 120-term determinant.
    P = moments(2, L+3)
    spare = sum(sign*prod(P[I[i]+J[s[i]]] for i in range(5)) for s, sign in perms)
    assert horner([horner(row, L+3) for row in C], 2) == spare

    def direct(u, v):
        # Independent coefficient certificate in the original homogeneous basis.
        total = 0
        for perm, sign in perms:
            ns = [I[i]+J[perm[i]] for i in range(5)]
            exps = (D-u-v-sum(n > 0 for n in ns), u, v)
            if min(exps) < 0:
                continue
            r, s, t = sorted(range(3), key=exps.__getitem__)
            e, f = exps[r], exps[s]
            w = [[0]*(f+1) for _ in range(e+1)]
            w[0][0] = 1
            for n in ns:
                for h in range(1, n):
                    z = (1, h, n-h)
                    for i in range(e, -1, -1):
                        row = w[i]
                        for j in range(f, -1, -1):
                            row[j] = (z[t]*row[j] + (z[r]*w[i-1][j] if i else 0)
                                      + (z[s]*row[j-1] if j else 0))
            total += sign*w[e][f]
        return total

    counts = [0, 0, 0]  # positive, zero, negative
    for u in range(9, L//2+1):
        for v in range(u, L-u+1):
            c = C[u][v]
            counts[0 if c > 0 else 1 if c == 0 else 2] += 1
            if c < 0:
                assert direct(u, v) == c
                print("NEGATIVE", I, J, "(x,a,b)", (D-u-v, u, v), c, flush=True)
    assert sum(counts) == sum(L-2*u+1 for u in range(9, L//2+1))
    if (p, q) in ((2, 2), (2, 3), (3, 2), (24, 24)):
        u, v = (9, 9) if p+q < 6 else (73, 74)
        if p+q < 6:
            assert direct(u, v) == C[u][v]
        print("sample", (p, q), "(x,a,b)", (D-u-v, u, v), C[u][v], flush=True)
    return counts

grand = [0, 0, 0]
for p in G:
    row = [0, 0, 0]
    for q in G:
        counts = scan(p, q)
        row = [a+b for a, b in zip(row, counts)]
    grand = [a+b for a, b in zip(grand, row)]
    print("p =", p, "(positive, zero, negative) =", tuple(row), flush=True)
print("TOTAL: 64 ordered pairs;", tuple(grand), flush=True)
```
