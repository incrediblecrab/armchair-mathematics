```python
from math import comb, factorial
from fractions import Fraction

# Gessel's Toeplitz determinants T_a(t) = sum_s u_a(s)t^s/(s!)^2.
# Desnanot-Jacobi gives T_{a+1}T_{a-1} = T_a(t T_a')' - t(T_a')^2.
def gessel_rows(N):
    S = 2*N - 1
    b = [[comb(s, i) for i in range(s+1)] for s in range(S+1)]
    prev, cur = [1] + [0]*S, [1]*(S+1)
    U = [prev[:N+1], cur[:N+1]]
    for a in range(1, N):
        nxt = []
        for s in range(len(cur)-1):
            w = b[s]
            v = sum(q*q*cur[i]*cur[s-i+1] for i, q in enumerate(w))
            v -= sum(w[i]*w[i+1]*cur[i+1]*cur[s-i] for i in range(s))
            v -= sum(w[i]**2*nxt[i]*prev[s-i] for i in range(s))
            nxt.append(v)
        U.append(nxt[:N+1])
        prev, cur = cur, nxt
    rows = {}
    for s in range(1, N+1):
        row = [0] + [U[a][s]-U[a-1][s] for a in range(1, s+1)]
        assert min(row[1:]) > 0 and sum(row) == factorial(s)
        rows[s] = row
    return rows

short = gessel_rows(60)
assert short[5] == [0, 1, 41, 61, 16, 1]
pairs = [(m, m*m//c, c) for m in range(28, 61) for c in (4, 6, 8)]
want = {s for _, n, _ in pairs for s in (n, n+1)}
long = {}
old = [0, 1, 0]
for s in range(1, max(want)):
    new = [0]*(s+3)
    new[s+1] = 1
    for a in range(s, (s+1)//2-1, -1):
        num = (s+1)**2*(old[a]+old[a+1]) - (s+a+1)*new[a+1]
        new[a], rem = divmod(num, s-a+1)
        assert rem == 0 and new[a] > 0
    if s+1 <= 60:
        lo = (s+2)//2
        assert new[lo:s+2] == short[s+1][lo:]
    if s+1 in want:
        long[s+1] = new
    old = new

records = []
multi = []
for m, n, c in pairs:
    lo = (n+1)//2
    p, q = long[n], long[n+1]
    best_num, best_den = 1, 1
    centers = []
    for k in range(lo, n):
        A, B = p[k], (m-1)**2*p[k+1]
        num, den = abs(A-B), A+B
        cmp = num*best_den - best_num*den
        if cmp < 0:
            best_num, best_den, centers = num, den, [k]
        elif cmp == 0:
            centers.append(k)
    if len(centers) != 1:
        multi.append((m, n, centers))
    ks = sorted({k for t in centers for k in range(max(lo, t-2), min(n, t+3))})
    for k in ks:
        rt = [short[m][m-j]*p[k+j] for j in range(min(m-1, n-k)+1)]
        lt = [short[m-1][m-1-j]*q[k+1+j] for j in range(min(m-2, n-k)+1)]
        A, B = rt[:2]
        assert A == p[k] and B == (m-1)**2*p[k+1]
        H, C = A+B-lt[0], sum(lt[1:])-sum(rt[2:])
        L, R = sum(lt), sum(rt)
        D = L-R
        assert D == C-H
        records.append(dict(m=m, n=n, c=c, k=k, d=m+k, center=k in centers,
                            A=A, B=B, lead=lt[0], H=H, C=C, D=D, R=R, L=L))

def ident(r):
    return tuple(r[x] for x in ('m', 'n', 'c', 'k', 'd', 'center'))

def relative(r):
    return Fraction(r['D'], r['R'])

def compensation(r):
    return Fraction(r['C'], r['H'])

def imbalance(r):
    return Fraction(abs(r['A']-r['B']), r['A']+r['B'])

def extrema(rs, f):
    if not rs:
        return None
    a, b = min(rs, key=f), max(rs, key=f)
    # Exact floors; each reported value bounds the ratio to within 10^-6.
    return [(ident(r), (10**6*f(r))//1) for r in (a, b)]

print("pairs", len(pairs), "nonunique minimizers", multi)
for c in (4, 6, 8):
    rs = [r for r in records if r['c'] == c]
    ts = [r for r in rs if r['center']]
    hs = [r for r in rs if r['H'] > 0]
    print("c", c, "centers", len(ts), "tests", len(rs),
          "H>0", len(hs), "H=0", sum(r['H']==0 for r in rs),
          "D<0,=0,>0", [sum((r['D']>0)-(r['D']<0)==v for r in rs) for v in (-1,0,1)])
    print("center imbalance extrema (id, floor ppm)", extrema(ts, imbalance))
    print("D/R extrema (id, floor ppm)", extrema(rs, relative))
    print("C/H extrema for H>0 (id, floor ppm)", extrema(hs, compensation))
    print("endpoint centers (m,n,k; floor ppm D/R)",
          [(r['m'], r['n'], r['k'], (10**6*relative(r))//1)
           for r in ts if r['m'] in (28,60)])

def certificate(label, r):
    print(label, "(m,n,c,k,d,center)", ident(r))
    for key in ('A','B','lead','H','C','L','R','D'):
        print(key, r[key])

certificate("smallest full D", min(records, key=lambda r:r['D']))
certificate("smallest-row c=8 minimizer",
            next(r for r in records if r['m']==28 and r['c']==8 and r['center']))
```
