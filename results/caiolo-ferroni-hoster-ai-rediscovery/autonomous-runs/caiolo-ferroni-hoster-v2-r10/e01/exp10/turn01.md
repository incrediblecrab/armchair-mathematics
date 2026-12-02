```python
from math import comb, prod

NMAX = 56
S = [[0] * (NMAX + 1) for _ in range(NMAX + 1)]
S[0][0] = 1
for a in range(1, NMAX + 1):
    for b in range(1, a + 1):
        S[a][b] = b*S[a-1][b] + S[a-1][b-1]

stable = [s for s in range(32) if not (s & (s << 1))]

def gamma_endpoints(n, m, lo):
    trans = {}
    for u in range(6):
        N = n-u
        for v in range(u+1, 7):
            h, L = v-u, n-v
            W = sum(comb(N,z)*S[N-z][L]*m**(h-z) for z in range(h+1))
            B = S[N-1][L-1]*m**h
            I = S[N-1][L]*m**(h-1)
            trans[u,v] = W,B,I
    flags, lost, eligible = [1]*64, [0]*64, [1]*64
    for mask in range(1,64):
        v = mask.bit_length()
        prev = mask ^ (1 << (v-1))
        W,B,I = trans[prev.bit_length(),v]
        flags[mask] = flags[prev]*W
        lost[mask] = lost[prev]*W + eligible[prev]*I
        eligible[mask] = eligible[prev]*B
    def gamma(p):
        beta = [f-p*d for f,d in zip(flags,lost)]
        for bit in (1,2,4,8,16,32):
            for mask in range(64):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        g = [0]*4
        for s in stable:
            g[s.bit_count()] += beta[63 ^ s]
        if n == 7:
            assert g[0] == prod(1+j*m for j in range(6))*(1+6*m-p)
        return tuple(g)
    return gamma(lo), gamma(n)

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def data(n,m,lo):
    A,B = gamma_endpoints(n,m,lo)
    def D(z):
        return disc([a+z*b for a,b in zip(A,B)])
    c0,c4 = disc(A),disc(B)
    plus,minus = D(1),D(-1)
    c2 = (plus+minus)//2 - c0-c4
    odd = (plus-minus)//2
    c3,rem = divmod(D(2)-c0-4*c2-16*c4-2*odd,6)
    assert rem == 0
    C = (c0,odd-c3,c2,c3,c4)
    assert D(3) == sum(c*3**i for i,c in enumerate(C))
    return A+B+C

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

# Each endpoint gamma has degrees <= (12,6) in (n,m):
# S(N,N-h) has degree <= 2h in N, and insertion I saves two
# degrees in N before multiplication by the deletion count.
# Thus every coefficient of disc(A+zB) has degrees <= (48,24).
# The full forward-difference table gives an exact Newton expansion.
for ns,lo in [(range(7,8),1), (range(8,57),0)]:
    grid = [[data(n,m,lo) for m in range(3,28)] for n in ns]
    print("base n,m,lo =",ns.start,3,lo)
    print("base gamma(lo), gamma(n), disc coefficients in z:",grid[0][0])
    counts = []
    failures = []
    for k in range(13):
        rows = [differences([entry[k] for entry in row]) for row in grid]
        pos=zero=neg=0
        for j in range(25):
            for i,c in enumerate(differences([row[j] for row in rows])):
                if c>0: pos+=1
                elif c==0: zero+=1
                else:
                    neg+=1
                    if len(failures)<6:
                        failures.append((k,i,j,c))
        counts.append((pos,zero,neg))
    print("Newton coefficients (positive, zero, negative), A then B then disc:", counts)
    print("first negative Newton coefficients:",failures)
    if failures:
        for ni,n in enumerate(ns):
            for mj,m in enumerate(range(3,28)):
                row=grid[ni][mj]
                A,B=row[:4],row[4:8]
                for p in range(lo,n+1):
                    g=tuple(((n-p)*a+(p-lo)*b)//(n-lo) for a,b in zip(A,B))
                    if disc(g)<0:
                        print("COUNTEREXAMPLE n,m,p,g,disc =",n,m,p,g,disc(g))
                        raise SystemExit
        print("No integer counterexample on interpolation grid.")
```
