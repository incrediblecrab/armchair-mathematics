```python
from math import comb, prod
from fractions import Fraction
from itertools import product
import sympy as sp

# W[T][d] is the coefficient of flag count alpha(T) in gamma_d (Thm 4.9).
W = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    U = 63 ^ S
    T = U
    while True:
        W[T][S.bit_count()] += (-1)**(U.bit_count()-T.bit_count())
        if not T:
            break
        T = (T-1) & U

# Group each flag by its last tip-free support size k and final support size j.
# Choose k marked arms with their points, then j-k additional unmarked arms.
V = {(k,j): [0]*4 for j in range(7) for k in range(j+1)}
for T in range(64):
    ranks = [r for r in range(1,7) if T & (1 << (r-1))]
    for cut in range(len(ranks)+1):
        A = ranks[:cut]
        C = [r-1 for r in ranks[cut:]]
        k = A[-1] if A else 0
        j = C[-1] if C else k
        ways = prod(comb(b,a) for a,b in zip(A,A[1:]))
        ways *= prod(comb(b-k,a-k) for a,b in zip(C,C[1:]))
        for d in range(4):
            V[k,j][d] += ways*W[T][d]
V = {key:v for key,v in V.items() if any(v)}

def gamma(n,m,p,q):
    e = [sum(comb(n,k-i)*comb(m,i)*p**(k-i)*q**i
             for i in range(k+1)) for k in range(7)]
    g = [0]*4
    for (k,j),v in V.items():
        f = e[k]*comb(n+m-k,j-k)
        for d in range(4):
            g[d] += f*v[d]
    assert g[0] == e[6]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

for params in [(6,6,2,3),(6,60,2,300),(60,6,2,300),(6,6,100,10000)]:
    g = gamma(*params)
    print("sample (n,m,p,q), gamma ascending, discriminant:", params,g,disc(g))

# Isolate the sign on the whole slice (6,6,2,q) in y=q-3 >= 0.
y = sp.Symbol("y")
def newton_poly(vals):
    ans = 0
    for i in range(len(vals)):
        ans += vals[0]*prod(y-j for j in range(i))/sp.factorial(i)
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return sp.Poly(ans,y,domain=sp.QQ)
G = [newton_poly(list(v)) for v in zip(*(gamma(6,6,2,3+i) for i in range(7)))]
D = disc(G)
print("slice: degree, constant, leading, min power coefficient, nonnegative root count:",
      D.degree(), D.eval(0), D.LC(), min(D.nth(i) for i in range(D.degree()+1)),
      D.count_roots(0,sp.oo))

# Try to certify the entire integer family, not just the slice.
# The separate total degrees in (n,m) and (p,q) are at most 6.
# Exact multivariate Newton expansion after n=6+u,m=6+v,p=2+w,q=3+w+z.
pairs = [(i,j) for i in range(7) for j in range(7-i)]
tab = {(u,v,w,z): gamma(6+u,6+v,2+w,3+w+z)
       for u,v in pairs for w,z in pairs}
for axis in range(4):
    old = tab
    tab = {}
    for key in old:
        h = key[axis]
        row = [old[key[:axis]+(i,)+key[axis+1:]] for i in range(h+1)]
        tab[key] = tuple(sum((-1)**(h-i)*comb(h,i)*row[i][d] for i in range(h+1))
                         for d in range(4))
rows = list(tab.values())
print("Newton coefficients:",len(rows),"nonzero vectors:",sum(any(v) for v in rows))
def at_minus(g,r):
    a,b = r.numerator,r.denominator
    return b**3*g[0]-a*b*b*g[1]+a*a*b*g[2]-a**3*g[3]
def stats(v):
    return min(v),max(v),sum(x<0 for x in v),sum(x==0 for x in v),sum(x>0 for x in v)
print("gamma0 and gamma3 Newton stats (min,max,#neg,#zero,#pos):",
      stats([g[0] for g in rows]),stats([g[3] for g in rows]))
ratios = sorted({Fraction(a,b) for a in range(1,17) for b in range(1,65)})
neg, pos = [], []
for r in ratios:
    s = stats([at_minus(g,r) for g in rows])
    base = at_minus(rows[0],r)
    if s[1] <= 0 and base < 0:
        neg.append(r)
    if s[0] >= 0 and base > 0:
        pos.append(r)
separators = [(r,s) for r in neg for s in pos if s>r]
if separators:
    r,s = min(separators,key=lambda rs:sum(t.numerator+t.denominator for t in rs))
    print("UNIVERSAL separators -r,-s:",r,s)
    for t in (r,s):
        print(t,"scaled Newton stats:",stats([at_minus(g,t) for g in rows]),
              "scaled origin:",at_minus(rows[0],t))
else:
    print("No common certified separators on this rational grid.")
    print("nonpositive range:", (neg[0],neg[-1]) if neg else None)
    print("nonnegative range:", (pos[0],pos[-1]) if pos else None)
print("Grouped flag weights (k,j):gamma vector:",V)
```
