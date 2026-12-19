```python
from math import gcd

# Extension elements are base-p digit vectors, constant coefficient first.
extensions = {
    4: (2, [1, 1, 1]), 8: (2, [1, 1, 0, 1]),
    9: (3, [1, 0, 1]), 16: (2, [1, 1, 0, 0, 1]),
    25: (5, [2, 0, 1]),
}

def field(q):
    if q not in extensions:
        return ([[ (x+y) % q for y in range(q)] for x in range(q)],
                [[ (x*y) % q for y in range(q)] for x in range(q)])
    p, f = extensions[q]
    d = len(f) - 1
    digits = [[x // p**i % p for i in range(d)] for x in range(q)]
    def pack(v):
        return sum((t % p) * p**i for i, t in enumerate(v))
    def mul(x, y):
        v = [0] * (2*d-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                v[i+j] += a*b
        for j in range(2*d-2, d-1, -1):
            for i in range(d):
                v[j-d+i] -= v[j]*f[i]
        return pack(v[:d])
    return ([[pack([a+b for a,b in zip(x,y)]) for y in digits] for x in digits],
            [[mul(x,y) for y in digits] for x in digits])

def experiment(q, full):
    A, M = field(q)
    neg = [row.index(0) for row in A]
    inv = [None] + [M[x].index(1) for x in range(1,q)]
    def powers(x, n):
        out = [1]
        for _ in range(n):
            out.append(M[out[-1]][x])
        return out
    g = next(x for x in range(1,q) if len(set(powers(x,q-2))) == q-1)
    G = powers(g,q-2)

    # Matching coefficients by deletion/contraction, independent of orbit formula.
    def combine(base, e, interior):
        out = base + [0]*max(0, len(interior)+1-len(base))
        for j, t in enumerate(interior, 1):
            out[j] = A[out[j]][M[e][t]]
        return out
    def path(edges):
        prev, cur = [1], [1]
        for e in edges:
            prev, cur = cur, combine(cur,e,prev)
        return cur
    def cycle(c):
        return combine(path(c[:-1]), c[-1], path(c[1:-2]))

    # Rebuild a circuit from a passing weighting and check directly using (1).
    def circuit(c):
        n = len(c)
        k = 2*n-4
        w = [1]
        for e in c[:-1]:
            w.append(inv[M[e][w[-1]]])
        assert c[-1] == neg[inv[M[w[-1]][w[0]]]]
        alpha = w + [neg[x] for x in w]
        l, r = [0]*(k+1), [0]*(k+1)
        seen = set()
        for u,v in zip(alpha[::2],alpha[1::2]):
            seen.update(((0,tuple(l)), (1,tuple(r))))
            L = [A[l[0]][u]] + [0]*k
            R = [A[r[0]][v]] + [0]*k
            for i in range(2,k+1):
                t = M[r[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][r[i-2]]
                L[i] = A[t][neg[r[i]]]
                if i == 2:
                    L[1] = L[2]
            for i in range(2,k+1):
                t = M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]]
                R[i] = A[t][neg[L[i]]]
            l, r = L, R
        assert not any(l+r) and len(seen) == 2*n, (q,c,alpha,l,r,len(seen))
        return alpha

    # Normalize a=1: multiplying all edge weights by a multiplies mu_j by a^j.
    summary = []
    for m in range(2,q):
        if (q-1)%m or (not full and m != q-1):
            continue
        roots = [G[e] for e in range(1,q-1) if (q-1)//gcd(q-1,e) == m]
        tested = passed = 0
        for zeta in (roots if full else [g]):
            orbit = powers(zeta,m-1)
            phase = orbit[(m*(m-1)//2) % m]
            for b in (range(1,q) if full else [1]):
                c = [v for x in orbit for v in (x,M[b][x])]
                coeff = cycle(c)
                bm = powers(b,m)[-1]
                expected = M[phase][A[1][bm]]
                assert coeff == [1]+[0]*(m-1)+[expected], (q,m,zeta,b,coeff)
                tested += 1
                if coeff[-1] == 0:
                    alpha = circuit(c)
                    passed += 1
                    if (q,m,zeta,b) == (17,4,13,2):
                        print("direct certificate: q=17 k=12 zeta=13 c=",c,
                              "mu=",coeff[1:],"increments=",alpha)
                if m == q-1 and zeta == g and b == 1:
                    print("maximal orbit (q,m,zeta,zero-prefix,mu_m):",
                          (q,m,g,next((j-1 for j in range(1,m+1) if coeff[j]),m),
                           coeff[-1]))
        if full:
            hits = m if q%2 == 0 or ((q-1)//m)%2 == 0 else 0
            assert passed == len(roots)*hits
            summary.append((m,passed,tested))
    if full:
        print("all normalized (m,closed by Eq.1,tested), q =",q,":",summary)

for q in (4,5,7,8,9,11,13,16,17,25):
    experiment(q,True)
for q in (19,31,61,127,257):
    experiment(q,False)
```
