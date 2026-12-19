```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, permutations
from math import comb, factorial, prod

mu = (8, 7, 3)
lam = (3, 3, 3, 3, 3, 2, 1)
n, A, I, R = 18, 52, 31, 17
fac = [factorial(i) for i in range(19)]
B = 65537**6
mod = B**(A+1)
# By (2.5) and the seven-variable Schur alternant, |f_ai| <= 7! * 14^18.
assert 2*fac[7]*14**18 < B
shapes = sorted(((a, n-a-c, c) for a in range(8, 19) for c in range(4)
                 if a >= n-a-c >= c), reverse=True)
assert shapes[-1] == mu

def parts(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for p in parts(n-i, i):
            yield (i,)+p

# Cauchy projection: F = c'_mu [P_mu(Y)] s_lam[(1-t)Y/(1-q)], |Y|=3.
# Expand the Schur function in power sums. Transposition makes its
# character an alternant extraction in only three variables.
alt = [(7+p[0], 5+p[1],
        (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)))
       for p in permutations(range(3))]
qp = [pow(B, r, mod) for r in range(20)]
iq = [None]+[pow(1-qp[r], -1, mod) for r in range(1, 19)]
powerrows = []
for rho in parts(n, n):
    counts = {(0, 0): 1}
    for r in rho:
        nx = defaultdict(int)
        for (x, y), v in counts.items():
            nx[x+r, y] += v
            nx[x, y+r] += v
            nx[x, y] += v
        counts = nx
    chi = (-1)**(n-len(rho))*sum(s*counts.get((x,y),0) for x,y,s in alt)
    if not chi:
        continue
    z = prod(r**m*fac[m] for r,m in Counter(rho).items())
    scale = chi*pow(z, -1, mod) % mod
    for r in rho:
        scale = scale*iq[r] % mod
    powerrows.append((rho, scale, [counts.get(sh[:2], 0) for sh in shapes]))

# Macdonald tableau branching, second paper (22)-(24).
@cache
def psi(big, small):
    e = Counter()
    for i, (b, s) in enumerate(zip(big, small)):
        if b == s:
            continue
        for c in range(1, s+1):
            ht = sum(x >= c for x in small)
            if ht != sum(x >= c for x in big):
                continue
            l = ht-i-1
            e[s-c, l+1] += 1
            e[b-c+1, l] += 1
            e[s-c+1, l] -= 1
            e[b-c, l+1] -= 1
    return tuple(sorted((a,l,v) for (a,l),v in e.items() if v))

edges = [[] for _ in shapes]
weights = set()
for i, sh in enumerate(shapes):
    for j in range(i+1, len(shapes)):
        x,y,z = shapes[j]
        terms = []
        for b in range(sh[2], sh[1]+1):
            a = x+y-b
            if sh[0] >= a >= sh[1] and a >= x >= b:
                mid = (a,b,0)
                pair = (psi(sh,mid), psi(mid,(x,0,0)))
                weights.update(pair)
                terms.append(pair)
        if terms:
            edges[i].append((j, terms))
cells = [(s-c, sum(v >= c for v in mu[i+1:]))
         for i,s in enumerate(mu) for c in range(1,s+1)]
assert sum(a for a,l in cells) == A and sum(l+1 for a,l in cells) == I

def project(t):
    vals = [0]*len(shapes)
    for rho, scale, cs in powerrows:
        v = scale*prod(1-t**r for r in rho) % mod
        for j,c in enumerate(cs):
            vals[j] += c*v
    vals = [v % mod for v in vals]
    @cache
    def factor(a,l,e):
        return pow((1-qp[a]*t**l) % mod, e, mod)
    wt = {}
    for w in weights:
        v = 1
        for a,l,e in w:
            v = v*factor(a,l,e) % mod
        wt[w] = v
    for i,targets in enumerate(edges):
        for j,pairs in targets:
            kij = sum(wt[p]*wt[q] for p,q in pairs) % mod
            vals[j] = (vals[j]-vals[i]*kij) % mod
    v = vals[-1]
    for a,l in cells:
        v = v*(1-qp[a+1]*t**l) % mod
    return v

# Interpolate t over the prime-power ring, then decode centered q digits.
vs = [project(t) for t in range(2, 34)]
coeff, basis = [0]*(I+1), [1]
for r in range(I+1):
    w = vs[0]*pow(fac[r] if r < len(fac) else factorial(r), -1, mod) % mod
    for i,c in enumerate(basis):
        coeff[i] = (coeff[i]+w*c) % mod
    vs = [(b-a) % mod for a,b in zip(vs,vs[1:])]
    basis = [a-(r+2)*b for a,b in zip([0]+basis,basis+[0])]
F = []
for v in coeff:
    row = []
    for _ in range(A+1):
        c = v % B
        if 2*c > B:
            c -= B
        row.append(c)
        v = (v-c)//B
    F.append(row)
assert F == [row[::-1] for row in F[::-1]]
assert sum(pow(34,i,mod)*c for i,c in enumerate(coeff)) % mod == project(34)
M = sum(F[0])
f1 = [M]
for a,l in cells:
    step = l+1
    f1 = [x-y for x,y in zip(f1+[0]*step, [0]*step+f1)]
assert M > 0 and list(map(sum,F)) == f1
print("F nonzeros, max abs, M:", sum(c!=0 for row in F for c in row),
      max(abs(c) for row in F for c in row), M)
print("F(q,0) sparse:", [(a,c) for a,c in enumerate(F[0]) if c])

N = {}
finite = Counter()
patterns = defaultdict(list)
bad = []
for k in range(1,71):
    v = [0]*(A+I*k+1)
    for i,row in enumerate(F):
        for a,c in enumerate(row):
            v[k*i+a] += c
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop() == 0
    assert v == v[::-1]
    N[k] = v
    if k <= 52:
        half = v[:(len(v)+1)//2]
        finite.update("negative" if c<0 else "positive" if c>0 else "zero" for c in half)
        if min(half)<0:
            d = next(d for d,c in enumerate(half) if c<0)
            bad.append((k,d,half[d]))
        supp = [d for d,c in enumerate(v) if c]
        pattern = None if not supp else (supp[0],supp[-1]-31*k,v[supp[0]],
                                         len(supp)==supp[-1]-supp[0]+1)
        patterns[pattern].append(k)
        finite["nonunimodal k"] += any(b<a for a,b in zip(half,half[1:]))
print("finite half:", dict(finite), "first negatives:", bad[:3])
print("support patterns (low, high-31k, endpoint, gapless):",
      [(p,ks[0],ks[-1],len(ks)) for p,ks in patterns.items()])

# At k=53+s these are polynomials of total degree at most 17, by
# expansion of (1-q)^(-18) on each fixed active set. Exact differences
# determine them; convert to ordinary powers and degree-17 Bernstein.
def diffs(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

st = [[1]]
for i in range(R):
    st.append([a-i*b for a,b in zip([0]+st[-1], st[-1]+[0])])
def ordinary(ds):
    out = defaultdict(int)
    for (i,j),v in ds.items():
        w = v*(fac[R]//(fac[i]*fac[j]))
        for a,x in enumerate(st[i]):
            for b,y in enumerate(st[j]):
                out[a,b] += w*x*y
    return out

signs = Counter()
lowest_const = None
fail = []
newton_min = None
def record(nums, denom, label):
    global lowest_const
    assert nums[0] % denom == 0
    c = nums[0]//denom
    lowest_const = c if lowest_const is None else min(lowest_const,c)
    for r,v in enumerate(nums):
        signs[(v>0)-(v<0)] += 1
        if v<=0 and len(fail)<6:
            fail.append((label,r,v,denom))

for j in range(1,16):
    for h in range(52):
        ds = diffs([N[k][j*k+h] for k in range(53,71)])
        om = ordinary({(r,0):c for r,c in enumerate(ds)})
        record([om[r,0] for r in range(R+1)], fac[R], (j,h))
        newton_min = min(ds) if newton_min is None else min(newton_min,min(ds))
    # u=h-52, w=k-1-h: sample the triangular grid u+w<=17.
    ud = [diffs([N[53+u+w][j*(53+u+w)+52+u] for u in range(R+1-w)])
          for w in range(R+1)]
    ds = {(a,b):c for a in range(R+1)
          for b,c in enumerate(diffs([ud[w][a] for w in range(R+1-a)]))}
    newton_min = min(newton_min,min(ds.values()))
    om = ordinary(ds)
    # Substitute u=s*v, w=s*(1-v), then elevate Bernstein degree to 17.
    for m in range(R+1):
        nums = [sum(om[a,r-a]*comb(R-r,m-a)
                    for a in range(r+1) if 0 <= m-a <= R-r) for r in range(R+1)]
        record(nums, fac[R]*comb(R,m), (j,"Bernstein",m))
print("large-k Bernstein/power signs:", dict(signs), "min constant:", lowest_const,
      "nonpositive examples:", fail, "min orthant Newton coefficient:", newton_min)
print("stable low band: first nonzero, minimum numerator coefficient:",
      next(a for a,c in enumerate(F[0]) if c), min(F[0]))
if fail or min(F[0]) < 0:
    import base64, json, zlib
    print("F rows:", base64.b85encode(zlib.compress(json.dumps(F).encode(),9)).decode())
```
