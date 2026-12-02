```python
from fractions import Fraction
from itertools import accumulate, combinations_with_replacement
from math import factorial, lcm

def parts(k, j):
    mu = {6*i+s for i in range(k) for s in (2, 3, 6)}
    extra = {6*k+1, 6*j+1, 6*(k-1-j)+4}
    assert len(extra) == 3 and not mu & extra and sum(extra) == 12*k
    return mu, extra

def columns(t, mu, extra):
    # A pinned diagonal count is a minor of F, with particle positions x_i+i.
    # The minor of U[u,v]=[u<=v] imposes X_i<=Y_i<X_{i+1}.
    # For a shrinking diagonal, append a terminal particle at the last site.
    F = []
    for d in range(max(extra), 0, -1):
        if d in extra:
            F = [list(accumulate(reversed(col)))[::-1] + [0] for col in F]
            F.append([1]*(t+len(F)))
        elif d in mu:
            F = [list(accumulate(col)) for col in F]
        else:
            F = [list(accumulate(reversed(col)))[::-1] for col in F]
    assert all(len(col) == t+2 for col in F)
    return F

def det(x, y, z):
    a,b,c = x
    d,e,f = y
    g,h,i = z
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)

def groups_at(t, mu, extra):
    F = columns(t, mu, extra)
    rows = list(zip(*F))
    pref = list(zip(*(list(accumulate(col, initial=0)) for col in F)))
    tot = pref[-1]
    out = [0]*4
    for b in range(1, len(rows)-1):
        x, y, z = rows[b-1:b+2]
        before = pref[b-1]
        after = tuple(u-v for u,v in zip(tot, pref[b+2]))
        out[0] += det(x, y, z)
        out[1] += det(before, y, z)
        out[2] += det(x, y, after)
        out[3] += det(before, y, after)
    return out

def direct_rows(t, mu, extra, abc, complete):
    # Independent row transfer on the literal cells of P or of its completion Q.
    lam = sorted(mu | extra, reverse=True)
    s = len(mu)
    inner = sorted(mu, reverse=True) + [0]*3
    prev, dp = (), {(): 1}
    for i, n in enumerate(lam):
        lo = s if complete and i >= s else i+inner[i]
        row = tuple(range(lo, i+n))
        meet = [(prev.index(c), row.index(c)) for c in row if c in prev]
        new = {}
        for v in combinations_with_replacement(range(t), len(row)):
            if i >= s and v[row.index(i)] != abc[i-s]:
                continue
            new[v] = sum(w for u,w in dp.items() if all(u[a] <= v[b] for a,b in meet))
        prev, dp = row, new
    return sum(dp.values())

def differences(values):
    C = []
    while values:
        C.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    assert C.pop() == 0 and min(C) >= 0
    return C

def monomials(C):
    m = len(C)-1
    D = factorial(m)
    A = [C[m]]
    for r in range(m-1, -1, -1):
        A = [u-r*v for u,v in zip([0]+A, A+[0])]
        A[0] += C[r]*(D//factorial(r))
    assert A[0] == 0 and sum(A) == D and A[-1] == C[-1]
    return A

seed_omega2 = {(3,0):60778,(3,1):37139,(4,0):1947358,(4,1):1229393,
               (5,0):62385514,(5,1):39499683,(5,2):23684988}
nshapes = npos = nzero = nneg = npinned = 0
record = None
for k in range(3, 15):
    summary = []
    for j in range((k-1)//2+1):
        mu, extra = parts(k, j)
        m = 12*k
        vals = [[0]*4] + [groups_at(t, mu, extra) for t in range(1, m+2)]
        if (k,j) in seed_omega2:
            assert sum(vals[2]) == seed_omega2[k,j]
            F = list(zip(*columns(3, mu, extra)))
            unweighted = weighted = 0
            for a,b,c in combinations_with_replacement(range(3), 3):
                p = direct_rows(3, mu, extra, (a,b,c), False)
                q = direct_rows(3, mu, extra, (a,b,c), True)
                V = (b-a+1)*(c-b+1)*(c-a+2)//2
                assert p == det(F[a], F[b+1], F[c+2]) and q == V*p
                unweighted += q//V
                weighted += q
                npinned += 1
            assert unweighted == sum(vals[3])
            print("seed", k,j, "P(3), Q(3):", unweighted, weighted, flush=True)
        G = [differences(list(v)) for v in zip(*vals)]
        C = list(map(sum, zip(*G)))
        A = monomials(C)
        den = lcm(*range(1, m+1))
        L = [Fraction(sum((1 if r%2 else -1)*(den//r)*g[r]
                          for r in range(1, m+1)), den) for g in G]
        ell = Fraction(A[1], factorial(m))
        assert sum(L) == ell
        ratio = ell/sum(map(abs, L))
        summary.append((j, ell, ratio, tuple((v>0)-(v<0) for v in L)))
        if record is None or ratio < record[0]:
            record = (ratio,k,j,ell,L)
        nshapes += 1
        npos += sum(x > 0 for x in A[1:])
        nzero += sum(x == 0 for x in A[1:])
        nneg += sum(x < 0 for x in A[1:])
        if min(A[1:]) < 0:
            print("CERTIFICATE:", k,j, sorted(mu|extra, reverse=True), sorted(mu, reverse=True),
                  C, [(d,str(Fraction(v,factorial(m)))) for d,v in enumerate(A) if v<0],
                  list(map(str,L)), flush=True)
    smallest = min(summary, key=lambda row: row[1])
    print("k", k, "min linear at j", smallest[0], "=", str(smallest[1]),
          "ratio range", *(round(float(f(row[2] for row in summary)), 9) for f in (min,max)),
          "linear decreases with j", all(x[1]>y[1] for x,y in zip(summary,summary[1:])),
          "group sign patterns", sorted({row[3] for row in summary}), flush=True)
print("totals: shapes, positive-degree coefficients (+,0,-), pinned triple checks:",
      nshapes, (npos,nzero,nneg), npinned)
print("minimum relative remainder:", str(record[0]), "at", record[1:3],
      "linear", str(record[3]), "groups", list(map(str,record[4])))
```
