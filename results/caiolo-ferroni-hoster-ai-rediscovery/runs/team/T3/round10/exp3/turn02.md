```python
from math import comb, factorial
from fractions import Fraction

N = 20
qs = (2, 3, 4, 8, 32)
cycles = [[0]*(N+1) for _ in range(N+1)]
cycles[0][0] = 1
for n in range(1, N+1):
    for h in range(1, n+1):
        cycles[n][h] = cycles[n-1][h-1] + (n-1)*cycles[n-1][h]

def gamma(H):
    d = len(H)-1
    a = H[:]
    g = []
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):
            a[i+j] -= g[-1]*comb(d-2*i, j)
    assert not any(a)
    return g

def endpoints_by_mobius_chains(q):
    # R counts chains in which EVERY edge has factor x+...+x^(jump-1).
    # In H* (4.1) the first edge may instead be the initial Mobius factor.
    mu = [1]
    for i in range(N):
        mu.append(mu[-1]*(1+i*q))
    R, loss = [[1]], [[0]]
    out = {}
    for n in range(1,N+1):
        H, D, C, L = ([0]*n for _ in range(4))
        for h in range(n):
            j = n-h
            tot = sum(comb(n,z)*mu[z]*cycles[n-z][h]*q**(j-z)
                      for z in range(j+1))
            # For a specified omitted mark lying in Z, the local |mu| loses mu[z-1].
            inzero = sum(comb(n-1,z-1)*mu[z-1]*cycles[n-z][h]*q**(j-z)
                         for z in range(1,j+1))
            # Otherwise a loss propagates upstairs only if Z is empty and the
            # specified omitted mark remains in a singleton nonzero block.
            single = q**j*cycles[n-1][h-1] if h else 0
            for i,(a,b) in enumerate(zip(R[h],loss[h])):
                f = tot*a
                delta = inzero*a + single*b
                H[i] += f
                D[i] += delta
                for l in range(1,j):
                    H[i+l] += f
                    D[i+l] += delta
                    C[i+l] += f
                    L[i+l] += delta
        R.append(C)
        loss.append(L)
        if n >= 7:
            assert H[0] == mu[n] and D[0] == mu[n-1]
            out[n] = (gamma([a-n*b for a,b in zip(H,D)]), gamma(H))
    return out

# Each endpoint coefficient is a polynomial of degree at most r in q:
# a jump of size j has Mobius-weighted multiplicities of degree at most j.
E = {q:endpoints_by_mobius_chains(q) for q in sorted(set(range(2,N+3))|set(qs))}
assert E[2][7] == ([62370,1505700,3719100,685440],
                    [135135,3200568,7678944,1370880])

def power_coeffs(vals):
    # Convert the forward differences at q=2 into powers of u=q-2.
    r = len(vals)-1
    scale = factorial(r)
    v = vals[:]
    ans, falling = [0]*(r+1), [1]
    for i in range(r+1):
        w = v[0]*(scale//factorial(i))
        for j,b in enumerate(falling):
            ans[j] += w*b
        falling = [a-i*b for a,b in zip([0]+falling,falling+[0])]
        v = [b-a for a,b in zip(v,v[1:])]
    assert all(c%scale == 0 for c in ans)
    return [c//scale for c in ans]

def ev(p,t):
    n,d = t.numerator,t.denominator
    v,s = p[-1],1
    for a in reversed(p[:-1]):
        s *= d
        v = n*v + s*a
    return v

exps = [
    (-3,0), (-4,-1), (-5,-2,0), (-6,-3,-1),
    (-6,-3,-1,1), (-7,-4,-2,0), (-8,-4,-2,-1,1), (-9,-5,-3,-1,0),
    (-9,-5,-3,-2,0,2), (-10,-6,-4,-2,-1,1), (-11,-6,-4,-3,-1,0,2),
    (-11,-7,-4,-3,-2,0,1), (-12,-7,-5,-3,-2,-1,0,2),
    (-13,-8,-5,-4,-2,-1,0,1)
]
def findseps(rows,m):
    for div in (1,4,16,64):
        result = []
        for e in range(-32,13):
            for j in range(div,2*div):
                t = -(Fraction(2)**e)*j/div
                if all((-1)**(len(result)+1)*ev(p,t)>0 for p in rows):
                    result.append(t)
                    if len(result) == m-1:
                        return result
    return None

totrows = strict = 0
for r in range(7,N+1):
    m = (r-1)//2
    rows = []
    for side in range(2):
        cols = [power_coeffs([E[2+s][r][side][i] for s in range(r+1)])
                for i in range(m+1)]
        for q in qs:
            assert [sum(c*(q-2)**j for j,c in enumerate(col)) for col in cols] == E[q][r][side]
        rows.extend(p for p in zip(*cols) if any(p))
    totrows += len(rows)
    endsok = all(p[0]>0 and p[-1]>0 for p in rows)
    sep = [-Fraction(2)**e for e in exps[r-7]]
    if any(min((-1)**i*ev(p,t) for p in rows)<=0 for i,t in enumerate(sep,1)):
        sep = findseps(rows,m)
    if sep and endsok:
        strict += len(rows)
        print(r, "rows",len(rows),"strict common separators",*[str(t) for t in sep])
        if r==7:
            print("rank 7 minimum scaled signed values (constant, separators, leading):",
                  [min(p[0] for p in rows)] +
                  [min((-1)**i*ev(p,t) for p in rows) for i,t in enumerate(sep,1)] +
                  [min(p[-1] for p in rows)])
    else:
        print(r, "inconclusive for coefficient cone; rows",len(rows),"end signs",endsok)
print("strictly certified coefficient polynomials / nonzero coefficient polynomials:",strict,totrows)
```
