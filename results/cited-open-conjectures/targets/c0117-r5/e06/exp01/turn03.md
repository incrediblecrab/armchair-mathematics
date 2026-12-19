```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial

def row(s, H):
    assert s >= 2*H
    w = [0] * (H+1)
    lead = 1
    for ell in range(H+1):
        # Put t-i=ell+p, t-j=ell+q in G. The constraint is p+q <= t-ell.
        # Vandermonde and the alternating partial sum give
        # W_t = sum_ell ell! C(s,ell)^2 (-1)^(t-ell) C(2s-2ell-1,t-ell).
        term = lead
        w[ell] += term
        N = 2*(s-ell)-1
        for u in range(1, H-ell+1):
            term = -term*(N-u+1)//u
            w[ell+u] += term
        lead = lead*(s-ell)**2//(ell+1)
    return w

published = [
    [1], [1,1], [1,4], [1,9,13], [1,16,61],
    [1,25,181,381], [1,36,421,1821], [1,49,841,6105,17557],
    [1,64,1513,16465,83029], [1,81,2521,38281,296326,1100902],
    [1,100,3961,79861,874886,5122877],
    [1,121,5941,153341,2250887,18943343,87116283],
    [1,144,8581,275705,5213287,59367101,399080475],
    [1,169,12013,469925,11110464,164060352,1508071384,8312317976],
    [1,196,16381,766221,22128576,410474625,4927007100,37558353900],
    [1,225,21841,1203441,41662441,947236425,14353045401,143938455225,927716186325],
    [1,256,28561,1830561,74797417,2043822961,38094121561,484748595081,4142947526101],
    [1,289,36721,2708305,128922442,4166173834,93574631242,1470147102730,16029615164446,118504614869214]
]

# Resolve printed-row discrepancies independently: count standard tableaux
# by adding one outer corner, then sum squared counts by first-row length.
dims = {(): 1}
discrepancies = []
checked = 0
for s, printed in enumerate(published, 1):
    nxt = defaultdict(int)
    for lam, f in dims.items():
        nxt[lam+(1,)] += f
        for i, k in enumerate(lam):
            if i == 0 or lam[i-1] > k:
                nxt[lam[:i]+(k+1,)+lam[i+1:]] += f
    dims = nxt
    exact = [0]*s
    for lam, f in dims.items():
        exact[s-lam[0]] += f*f
    assert sum(exact) == factorial(s)
    H = s//2
    assert row(s,H) == exact[:H+1], s
    assert len(printed) == H+1
    checked += H+1
    for t, v in enumerate(printed):
        if exact[t] != v:
            discrepancies.append((s,s-t,v,exact[t]))
print("Independent exact stable coefficients matched:", checked)
print("Printed discrepancies (s, exponent, supplied text, RSK):", discrepancies, flush=True)

def original(s, t):
    b = [(-1)**a * comb(s,a) for a in range(t+1)]
    c = [[comb(a,k) for k in range(a+1)] for a in range(t+1)]
    fac = [factorial(k) for k in range(t+1)]
    total = 0
    for a in range(t+1):
        for j in range(a+1):
            G = sum(c[a][k]*c[j][k]*fac[k] for k in range(max(0,a+j-t),j+1))
            total += (1 if a == j else 2)*b[a]*b[j]*G
    return total

for s,t in [(98,49),(193,96),(256,128),(16384,128)]:
    assert original(s,t) == row(s,t)[t], (s,t)
print("Original G sum matched at all four search-scale points.", flush=True)

cases = []
need = defaultdict(int)
for h in range(49,129):
    for m in sorted({2*h+1, 3*h, 4*h, 8*h, h*h//4, h*h//2, h*h}):
        for gap in (0,1,2,7):
            n = m+gap
            if n >= 193:
                cases.append((h,m,n))
                for s in (m-1,m,n,n+1):
                    need[s] = max(need[s],h)
rows = {s:row(s,H) for s,H in need.items()}

def product(a,b,h):
    A,B = rows[a],rows[b]
    return sum(A[t]*B[h-t] for t in range(h+1))

signs = Counter()
ratios = {}
best_h = {}
by_hg = defaultdict(list)
by_hm = defaultdict(list)
for h,m,n in cases:
    L,R = product(m-1,n+1,h),product(m,n,h)
    assert R > 0
    D = L-R
    signs[(D>0)-(D<0)] += 1
    if D < 0:
        print("NEGATIVE h,m,n,d,L,R:",h,m,n,m+n-h,L,R, flush=True)
    q = ratios[h,m,n] = Fraction(D,R)
    key = (q,h,m,n)
    if h not in best_h or key < best_h[h]:
        best_h[h] = key
    by_hg[h,n-m].append(q)
    by_hm[h,m].append(q)

q,h,m,n = min(best_h.values())
print("Cases, signs, distinct row sizes:",len(cases),dict(signs),len(rows))
print("Minimum h,m,n,d:",h,m,n,m+n-h)
print("Exact minimum D/R:",q)
print("Approximate minimum D/R:",float(q))
print("Deficits whose minimum occurs at m=n=h^2:",
      sum(m==n==h*h for _,h,m,n in best_h.values()),"of",len(best_h))
print("Strict decreases in h-wise minimum:",
      sum(best_h[h][0] > best_h[h+1][0] for h in range(49,128)),"of 79")
for label,groups,increasing in [("m at fixed h,gap",by_hg,False),
                                 ("gap at fixed h,m",by_hm,True)]:
    pairs = [(a,b) for seq in groups.values() for a,b in zip(seq,seq[1:])]
    print(label, "strictly", "increasing:" if increasing else "decreasing:",
          sum((a<b if increasing else a>b) for a,b in pairs),"of",len(pairs))
for h in (49,96,128):
    print("h, diagonal (m, D/R, m^2 D/(hR)):",h,
          [(m,float(r),float(r*m*m/h)) for (hh,m,n),r in ratios.items()
           if hh==h and m==n])
```
