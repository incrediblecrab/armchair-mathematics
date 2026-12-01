```python
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd
import numpy as np

S = (4, 5, 6, 7, 8, 9, 10)
T = (1, 11, 14, 15)
ds = (12, 16, 20, 24)
m = max(ds) - 1
BITS = 448
Y = 1 << BITS
# Each coefficient is bounded by 2^r times the number of ambient complete
# flags, at most 2^(r+r(r+1)/2), with r <= 28.
assert BITS > 28 + 28*29//2

def mask(xs):
    return sum(1 << x for x in xs)

def points(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def subsets(a):
    b = a
    while True:
        yield b
        if not b:
            break
        b = (b-1) & a

# GL(4,2) preserving both color sets, and all linear shears fixing thin points.
actions = set()
for basis in permutations(range(1,16), 4):
    image = [0]
    for v in basis:
        image += [x ^ v for x in image]
    if len(set(image)) != 16 or {image[s] for s in S} != set(S):
        continue
    if {image[t] for t in T} != set(T):
        continue
    for f in range(16):
        if all((t & f).bit_count()%2 == 0 for t in T):
            actions.add(tuple((S.index(image[s]), (f&s).bit_count()%2) for s in S))

def moved(p, action):
    q = list(p)
    for v, (j, f) in zip(p, action):
        q[j] = v if v == 2 else v ^ f
    return tuple(q)

seen = set()
reps = []
for p in product(range(3), repeat=7):
    if 2 not in p or p == (2,)*7 or p in seen:
        continue
    reps.append(p)
    seen.update(moved(p,a) for a in actions)
assert len(seen) == 3**7 - 2**7 - 1
control = (2,)*7
print("actions, labeled mixed patterns, mixed representatives:",
      len(actions), len(seen), len(reps), flush=True)

# Subspaces of F_2^5, stored as masks of their nonzero points.
spaces = [0]
known = {0}
extend = {}
for W in spaces:
    for s in range(1,32):
        W1 = W
        if not W >> s & 1:
            W1 |= (1 << s) | mask(s^v for v in points(W))
        extend[W,s] = W1
        if W1 not in known:
            known.add(W1)
            spaces.append(W1)
assert len(spaces) == 374
dim = {W: (W.bit_count()+1).bit_length()-1 for W in spaces}
below = {W: [U for U in spaces if U & W == U] for W in spaces}

@cache
def span(a):
    if not a:
        return 0
    b = a & -a
    return extend[span(a^b), b.bit_length()-1]

# In a flat of height h and projected type (A,B), child projection U
# has all thick points A∩U. To retain exactly the thin points C⊆B∩U
# in a child of height i, count its lift maps by inclusion-exclusion.
# A map vanishing on D contributes 2^((h-i)(dim U-rank D)).
@cache
def weights(B, C, u):
    cnt = Counter()
    for e in subsets(B ^ C):
        cnt[u-dim[span(C | e)]] += (-1)**e.bit_count()
    return tuple((k,n) for k,n in cnt.items() if n)

rows, intern = [], {}
@cache
def typ(A,B):
    W = span(A|B)
    w = dim[W]
    row = Counter()
    for U in below[W]:
        a, b = A & U, B & U
        if span(a|b) != U:
            continue
        for c in subsets(b):
            if (a == A and c == B) or span(a|c) != U:
                continue
            j = typ(a,c)
            for k,n in weights(b,c,dim[U]):
                row[j,k] += n
    # The self term has a single exponent; it is proper only for i<h.
    key = (w, bool(A), w-dim[span(B)],
           tuple(sorted((j,k,n) for (j,k),n in row.items() if n)))
    if key not in intern:
        intern[key] = len(rows)
        rows.append(key)
    return intern[key]

def root_type(p):
    A = mask(s + 16*b for s,v in zip(S,p) for b in (0,1) if v in (b,2))
    assert dim[span(A | mask(T))] == 5
    return typ(A,mask(T))

roots = {p:root_type(p) for p in [control]+reps}
print("distinct recurrence types:", len(rows), flush=True)
need = [set() for _ in rows]
last = {}
for parent, (_,_,_,row) in enumerate(rows):
    for j,k,n in row:
        need[j].add(k)
        last[j,k] = parent

G = [[1]]
for h in range(1,m+1):
    g = G[-1]
    G.append([1]+[g[i-1]+(g[i]<<i) for i in range(1,h)]+[1])

# A packed integer is an exact evaluation at x=Y. For K_e=(-1)^e[e+1]_x,
# compute F=K^{-1} from FK=1 and H*=FV with V_e=(-x)^e.
tab = {}
top_ids = set(roots.values())
out = {}
for j,(w,thick,ks,row) in enumerate(rows):
    aa, bb = [0]*(m+1), [0]*(m+1)
    heights = range(m+1) if thick else range(1)
    for c,k,n in row:
        av,bv = tab[c,k]
        delta = w-rows[c][0]
        if delta%2:
            n = -n
        for h in heights:
            aa[h] += n*av[h]
            bb[h] += (n*bv[h]) << (BITS*delta)
        if last[c,k] == j:
            del tab[c,k]
    F = []
    ks_all = need[j] | {ks}
    tables = {k:([],[]) for k in ks_all}
    for h in range(m+1):
        # For a thin-only child F_i exists only at i=0.
        lower = [(h-i, (-1 if (h-i)%2 else 1)*G[h][i]*z)
                 for i,z in enumerate(F) if z]
        trans = {}
        for k in ks_all:
            terms = [(l, z << (k*l)) for l,z in lower]
            trans[k] = (sum(z for l,z in terms),
                        sum(z << (BITS*l) for l,z in terms))
        if not thick and h:
            f = 0
        elif w+h == 0:
            f = H = 1
        else:
            a,b = trans[ks]
            at,bt = aa[h]+a, bb[h]+b
            H,rem = divmod(at-bt, Y-1)
            assert rem == 0 and H > 0
            f = H-bt
            assert f > 0
        F.append(f)
        for k in need[j]:
            a,b = trans[k]
            tables[k][0].append(a+f)
            tables[k][1].append(b+f)
        if j in top_ids and h+1 in ds:
            out[j,h+1] = H
    for k in need[j]:
        tab[j,k] = tables[k]

def gamma(H,r):
    a = [(H >> (BITS*i)) % Y for i in range(r)]
    assert H >> (BITS*r) == 0 and a == a[::-1]
    g = []
    for j in range((r-1)//2+1):
        z = a[j]
        g.append(z)
        for i in range(r-2*j):
            a[i+j] -= z*comb(r-1-2*j,i)
    assert not any(a) and min(g) >= 0
    while g and not g[-1]:
        g.pop()
    return tuple(g)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    c = gcd(*a)
    return [v//c for v in a]

def sign(v):
    return (v>0)-(v<0)

def variations(s):
    s = [i for i in s if i]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(g):
    z = 0
    while g[z] == 0:
        z += 1
    a = primitive(list(g[z:]))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        rem = a[:]
        while len(rem) >= len(b):
            k = len(rem)-len(b)
            lc = rem[-1]*sign(b[-1])
            rem = [v*abs(b[-1]) for v in rem]
            for i,v in enumerate(b):
                rem[i+k] -= lc*v
            rem = primitive(rem)
        a,b = b,[-v for v in rem]
    sm = tuple(sign(p[-1])*(-1)**(len(p)-1) for p in seq)
    s0 = tuple(sign(p[0]) for p in seq)
    sfdeg = len(g)-z-len(seq[-1]) + int(z>0)
    return (len(g)-1,sfdeg,variations(sm),variations(s0),z),sm,s0

# Auxiliary trend only: enclose roots of Gamma(-u) on a dyadic grid.
# Numerical roots only propose separators; all endpoint tests are integral.
N = 1 << 56
def ratio_bounds(g):
    c = [(-1)**i*v for i,v in enumerate(g)]
    def val(n):
        v = c[-1]
        for j,a in enumerate(reversed(c[:-1]),1):
            v = v*n+(a << (56*j))
        return sign(v)
    guesses = sorted(z.real for z in np.roots([v/max(g) for v in c[::-1]]))
    nodes = [0]+[int(N*(a+b)/2) for a,b in zip(guesses,guesses[1:])]+[int(N*(2*guesses[-1]+1))]
    sg = [val(n) for n in nodes]
    if any(a*b != -1 for a,b in zip(sg,sg[1:])):
        return None
    brackets = []
    for lo,hi,s in zip(nodes,nodes[1:],sg):
        while hi-lo>1:
            mid = (hi+lo)//2
            t = val(mid)
            if not t:
                lo=hi=mid
                break
            if t==s:
                lo=mid
            else:
                hi=mid
        brackets.append((lo,hi))
    # Outward rounding to a denominator of 10^12.
    D = 10**12
    return (min(D*b[0]//a[1] for a,b in zip(brackets,brackets[1:])),
            min(-(-D*b[1]//a[0]) for a,b in zip(brackets,brackets[1:])))

# Independent flag-h computation, invoked for any deficit and one control.
# For a skipped flag rank the ab-index letter is a-b. The two states
# record whether the preceding letter was a; consecutive a's are forbidden.
# A selected flag rank is b, which resets the state; the final letter
# must also be b. Giving each a weight Y evaluates Theorem 4.9 at t=Y.
def flag_gamma(jtop,d):
    r = d+4
    left,right = 1,0
    p,q = [],[]
    for _ in range(r):
        p.append(left+right)
        q.append(left)
        left,right = -left-right,left*Y
    @cache
    def walk(j,h,final):
        w,thick,ks,row = rows[j]
        if h and not thick:
            return 0
        if w+h == 0:
            return 1
        total = 0
        for c,k,n in (*row,(j,ks,1)):
            u = rows[c][0]
            max_i = h if rows[c][1] else 0
            for i in range(max_i+1):
                gap = h+w-i-u
                if gap == 0:
                    continue
                count = (n*G[h][i]) << (k*(h-i))
                total += count*(q if final else p)[gap-1]*walk(c,i,False)
        return total
    g = walk(jtop,d-1,True)
    return tuple((g >> (BITS*i))%Y for i in range((r-1)//2+1))

for d in ds:
    hist = Counter()
    gaps = []
    missed_gap = 0
    for p in [control]+reps:
        j = roots[p]
        g = gamma(out[j,d],d+4)
        res,sm,s0 = sturm(g)
        deg,sf,vm,v0,z = res
        if p == control:
            if d == ds[0]:
                assert flag_gamma(j,d) == g
            print("control",d,res,"min adjacent magnitude ratio * 10^12:",ratio_bounds(g))
        else:
            hist[res] += 1
        if vm-v0+int(z>0) < sf:
            gf = flag_gamma(j,d)
            print("DEFICIT",d,p,"Gamma ascending",g,"flag Gamma",gf,
                  "Sturm signs at -infinity,0",sm,s0,flush=True)
            assert g == gf
        elif p != control and vm-v0 == deg and deg>1:
            bounds = ratio_bounds(g)
            if bounds is None:
                missed_gap += 1
            else:
                gaps.append((*bounds,p))
    print("mixed",d,"(degree,square-free degree,V(-inf),V(0),zero multiplicity):",
          dict(hist),flush=True)
    if gaps:
        winner = min(gaps,key=lambda v:v[1])
        print("min adjacent magnitude ratio * 10^12:",min(v[0] for v in gaps),
              winner[1],"upper endpoint attained using pattern",winner[2],
              "unbracketed patterns",missed_gap,flush=True)
```
