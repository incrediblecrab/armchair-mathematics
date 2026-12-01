```python
from math import comb, factorial, gcd
from fractions import Fraction as Q
from functools import cache
from collections import Counter, defaultdict
from sympy.polys.rings import ring
from sympy import ZZ

R, u = ring("u", ZZ)
L = factorial(9)
pairs = [(d,k) for d in range(4,8) for k in (1,2,3) if d+k >= 7]
cuts = {7:[Q(1,9),Q(1,4)], 8:[Q(1,9),Q(1,7)],
        9:[Q(1,19),Q(1,13),Q(4,9)], 10:[Q(1,39),Q(1,23),Q(1,4)]}

@cache
def boolean_flags(b, mask):
    if not mask:
        return 1
    s = mask.bit_length()
    return comb(b,s)*boolean_flags(s, mask ^ (1<<(s-1)))

# Independent polynomial calculation: flag f -> flag h -> Gamma (Thm 4.9).
# Work directly in Z[u], storing L times every count of spanning subsets
# and every projective flag count. No interpolation or degree bound needed.
def flag_gamma(k, fixed=None):
    q = u+(k+1) if fixed is None else R(fixed)
    G, T, V, ranks, flags, gam = [], [], [], [], [], {}
    for j in range(8):
        v = q*V[-1]+1 if j else R.zero
        V.append(v)
        G.append([R.one if i in (0,j) else G[j-1][i-1]+q**i*G[j-1][i]
                  for i in range(j+1)])
        falling = R.one
        layer = []
        for s in range(10):
            layer.append(falling*(L//factorial(s))
                         - sum(G[j][i]*T[i][s] for i in range(j)))
            falling *= v-s
        T.append(layer)
        size = ((fixed**j-1)//(fixed-1) if fixed is not None
                else (j if j<2 else j+k+1))
        r = min(size,j+k)
        ranks.append(r)
        boolean = [R.zero for _ in range(r+1)]
        for i in range(2,j+1):
            vi = (fixed**i-1)//(fixed-1) if fixed is not None else i+k+1
            for s in range(i,min(i+k,vi)):
                boolean[s] += G[j][i]*T[i][s]
        f = [R(L)]
        for mask in range(1,1<<max(0,r-1)):
            b = mask.bit_length()
            rest = mask ^ (1<<(b-1))
            f.append(boolean[b]*boolean_flags(b,rest)
                     + sum(G[j][i]*flags[i][rest] for i in range(j) if ranks[i]==b))
        flags.append(f)
        if r < 2:
            continue
        h = f[:]
        for a in range(r-1):
            for m in range(1<<(r-1)):
                if m & (1<<a):
                    h[m] = h[m]-h[m^(1<<a)]
        g = [R.zero for _ in range((r-1)//2+1)]
        for S in range(1<<(r-2)):
            if not (S & (S<<1)):
                g[S.bit_count()] += h[(len(h)-1)^S]
        gam[j] = g
    return gam

def primitive(row):
    c = gcd(*row)
    assert c > 0
    return tuple(a//c for a in row)

groups = defaultdict(set)
small_gamma = {}
for k in (1,2,3):
    polys = flag_gamma(k)
    below = {q:flag_gamma(k,q) for q in range(2,k+1)}
    for d, kk in pairs:
        if kk != k:
            continue
        r = d+k
        P = polys[d]
        n = max(int(p.degree()) for p in P)
        assert n == (d-1)*(r-1)
        for a in range(n+1):
            groups[r].add(primitive(tuple(int(p.get((a,),0)) for p in P)))
        leading = tuple(int(p.get((n,),0)) for p in P)
        assert leading[0]*factorial(r-1) == L
        for q, tab in below.items():
            row = tuple(int(p.get((0,),0)) for p in tab[d])
            assert all(x%L == 0 for x in row)
            small_gamma[d,k,q] = tuple(x//L for x in row)
            groups[r].add(primitive(row))
        if (d,k)==(4,3):
            for q in (2,3,4,5):
                row = (small_gamma[d,k,q] if q < k+1 else
                       tuple(sum(int(c)*(q-k-1)**idx[0] for idx,c in p.items())//L
                             for p in P))
                print("boundary control", (d,k,q), "Gamma ascending", row)

def ev(row,x):
    a,b = x.numerator,x.denominator
    return sum(c*(-a)**i*b**(len(row)-1-i) for i,c in enumerate(row))

# Enclose each zero of EVERY coefficient polynomial and every exceptional
# field. Shared boxes therefore enclose the corresponding positive mixtures.
scale = 10**8
for r, rows in sorted(groups.items()):
    m = (r-1)//2
    lows, highs = [None]*m, [None]*m
    for row in rows:
        assert row[0]>0 and row[-1]>0 and len(row)==m+1
        cap = Q(1)
        while cap <= cuts[r][-1] or (-1)**m*ev(row,cap)<=0:
            cap *= 2
        ends = [Q(0)]+cuts[r]+[cap]
        for i,(l,h) in enumerate(zip(ends,ends[1:])):
            assert (-1)**i*ev(row,l)>0 and (-1)**i*ev(row,h)<0
            for _ in range(52):
                p = (h+l)/2
                z = (-1)**i*ev(row,p)
                if z>0: l=p
                elif z<0: h=p
                else:
                    l=h=p
                    break
            lo,hi = int(l*scale), -(-(h*scale).numerator//(h*scale).denominator)
            lows[i] = lo if lows[i] is None else min(lo,lows[i])
            highs[i] = hi if highs[i] is None else max(hi,highs[i])
    assert all(lows[i+1]>highs[i] for i in range(m-1))
    ratio = min(Q(lows[i+1],highs[i]) for i in range(m-1))
    print("rank",r,"distinct primitive rows",len(rows),
          "uniform magnitude boxes x 10^8",list(zip(lows,highs)),
          "certified adjacent ratio >=",ratio)

# Literal matroid control using all subsets of the 15 binary points,
# with no dimension counts, Gaussian binomials, or flag-vector formula.
N = 1<<15
spans = [(0,)]
rank = [0]*N
for X in range(1,N):
    e = X & -X
    v = e.bit_length()
    S = spans[X^e]
    S = S if v in S else S+tuple(a^v for a in S)
    spans.append(S)
    rank[X] = min(X.bit_count(),len(S).bit_length()-1+3)
aug = {0:(1,)}
for X in range(1,N):
    r = rank[X]
    if any(not (X & (1<<i)) and rank[X|(1<<i)]==r for i in range(15)):
        continue
    lower = Counter()
    sub = (X-1)&X
    while True:
        if sub in aug:
            lower[aug[sub]] += 1
        if not sub:
            break
        sub = (sub-1)&X
    F,H = [0]*(r+1),[0]*r
    for p,n in lower.items():
        delta = r-(len(p)-1)
        assert delta>0
        for j,c in enumerate(p):
            w = n*c*(-1)**(delta+1)
            for a in range(delta):
                H[j+a] += w
                F[j+a] += w
            F[j+delta] += w
    aug[X] = tuple(F)
g = small_gamma[4,3,2]
assert H == [sum(z*comb(6-2*i,b-i) for i,z in enumerate(g) if i<=b<=6-i)
             for b in range(7)]
print("literal PG(3,2), k=3: flat counts by rank",
      sorted(Counter(rank[X] for X in aug).items()),"H ascending",H)
```
