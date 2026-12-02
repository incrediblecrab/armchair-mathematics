```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb
import sympy as sp

# The failed (4,5,6) tail at rank 7 can be forced by deadlines
# e=(3,0,0): the required descending flat sizes in Q are 9,4,2,0.
r, n, E = 7, 9, 511
patterns = ((3,), (2,1), (1,2), (1,1,1))
x = sp.Symbol("x")

def bits(a):
    while a:
        b = a & -a
        yield b
        a ^= b

def sign(a):
    return int(a > 0) - int(a < 0)

def radical_sign(a,b):
    # sign(a+b*sqrt(126))
    if not b or sign(a) == sign(b):
        return sign(a or b)
    if not a:
        return sign(b)
    return sign(a)*sign(a*a-126*b*b)

def separator_signs(c):
    # Gamma(tilde A_5)(-z)=1-26z+43z^2.
    result = []
    for eps, expected in ((-1,-1),(1,1)):
        a,b,scale = 0,0,1
        for v in reversed(c):
            a,b = v*scale-13*a-eps*126*b, -13*b-eps*a
            scale *= 43
        result.append(expected*radical_sign(a,b))
    return (sign(c[0]), *result, sign(c[3]))

print("failed isolated top tail: signed endpoint/separator signs",
      separator_signs((192,5349,17343,2877)), flush=True)

# For each flat of N=Q*, intern the multiset of its strict lower flats.
type_ids, rank, lower = {}, [], []
def intern(k, counts):
    key = k,tuple(sorted(counts.items()))
    if key not in type_ids:
        type_ids[key] = len(rank)
        rank.append(k)
        lower.append(key[1])
    return type_ids[key]

@cache
def lower_data(a,j):
    # Lower interval of (flat of type a, fixed j-subset of free elements).
    # F=K^{-1} from its convolution inverse; flags by appending an endpoint.
    k = rank[a]+j
    if not k:
        return (1,), {0:1}
    f = [0]*(k+1)
    flags = Counter()
    for b,mult in (*lower[a], (a,1)):
        for i in range(j+1):
            gap = k-rank[b]-i
            if gap == 0:
                continue
            u,v = lower_data(b,i)
            count = mult*comb(j,i)
            c = (-1 if gap%2==0 else 1)*count
            for l,w in enumerate(u):
                for h in range(l,l+gap+1):
                    f[h] += c*w
            for mask,w in v.items():
                flags[mask | (1 << (k-1))] += count*w
    return tuple(f), dict(flags)

def gammas(q):
    nr = [a.bit_count()+q[E^a]-3 for a in range(E+1)]
    flats = {}
    for a in range(E+1):
        if any(nr[a | b]==nr[a] for b in bits(E^a)):
            continue
        cnt = Counter()
        if a:
            b = (a-1)&a
            while True:
                if b in flats:
                    cnt[flats[b]] += 1
                if b==0:
                    break
                b = (b-1)&a
        flats[a] = intern(nr[a],cnt)
    alltypes = Counter(flats.values())
    cols = []
    for j in range(7):
        H, f = [0]*7, [0]*64
        for a,count in alltypes.items():
            gap = r-rank[a]-j
            if gap<=0:
                continue
            F,flags = lower_data(a,j)
            for mask,v in flags.items():
                f[mask] += count*v
            # At the top, H=K^{-1}V contributes F_lower*(V_gap-K_gap).
            c = (-1 if gap%2==0 else 1)*count
            for l,v in enumerate(F):
                for h in range(l,l+gap):
                    H[h] += c*v
        for i in range(6):
            for mask in range(64):
                if mask >> i & 1:
                    f[mask] -= f[mask ^ (1<<i)]
        G = [0]*4
        for S in range(32):
            if not (S & (S<<1)):
                G[S.bit_count()] += f[63 ^ S]
        rebuilt = [sum(G[i]*comb(6-2*i,h-i) for i in range(4)
                       if i<=h<=6-i) for h in range(7)]
        assert H == rebuilt, (j,H,rebuilt)
        cols.append(tuple(G))
    return tuple(cols)

def shifted(cols, m, j=0):
    return tuple(sum(comb(m,k-j)*cols[k][i] for k in range(j,7)) for i in range(4))

def sturm(c):
    P = sp.Poly.from_list(c[::-1],x).sqf_part()
    return int(P.count_roots(-sp.oo,0)), P.degree()

summary = Counter()
shifts = Counter()
misses = []
distinct = set()
def test(q,name,family,example=False):
    if q[E]!=3 or any(q[E^b]!=3 for b in bits(E)):
        return
    qflats = [a for a in range(E+1)
              if all(q[a|b]>q[a] for b in bits(E^a))]
    if not any(A.bit_count()==4 and q[A]==2 and any(
            B&A==B and q[B]==1 and B.bit_count()==2 for B in qflats)
            for A in qflats):
        return
    cols = gammas(q)
    distinct.add(cols)
    summary[family] += 1
    # Vandermonde: coeff of binom(m-a,j) in Gamma_M is shifted(cols,a,j).
    # Nonnegative signed evaluations, and strict ones in column zero,
    # give one certificate for every m>=a.
    for a in range(1,65):
        sg = [separator_signs(shifted(cols,a,j)) for j in range(7)]
        if min(sg[0])>0 and all(min(row)>=0 for row in sg[1:]):
            shifts[a] += 1
            break
        if min(sg[0])<=0:
            c = shifted(cols,a)
            roots = sturm(c)
            misses.append((family,name,a,c,sg[0],roots))
    else:
        print("uncertified infinite tail",family,name,flush=True)
    if example:
        print("explicit Q:",name,"binomial-basis Gamma columns",cols)
        for m in (1,2,8,64):
            c = shifted(cols,m)
            print(" m =",m,"Gamma",c,"Sturm/sqf",sturm(c),flush=True)

# Exhaust rank-three binary multisets on nine nonloops up to GL(3,2).
actions = []
for a in range(1,8):
    for b in range(1,8):
        for c in range(1,8):
            f = (0,a,b,a^b,c,a^c,b^c,a^b^c)
            if len(set(f))==8:
                actions.append(f)
support_rank = []
for s in range(256):
    span={0}
    for v in range(1,8):
        if s>>v & 1:
            span |= {w^v for w in span}
    support_rank.append(len(span).bit_length()-1)

def supports(cols):
    masks = [0]*(E+1)
    for a in range(1,E+1):
        b=a&-a
        masks[a]=masks[a^b] | (1<<cols[b.bit_length()-1])
    return masks

seen=set()
for cols in combinations_with_replacement(range(1,8),n):
    if cols in seen:
        continue
    seen.update(tuple(sorted(f[v] for v in cols)) for f in actions)
    test([support_rank[s] for s in supports(cols)],cols,"binary")
print("binary finished",dict(summary),flush=True)

# Rational realizations: distinct marked points on one line, other points
# generic. Allow every partition of the five elements outside the line.
def partitions(t,lo=1):
    if not t:
        yield ()
    for i in range(lo,t+1):
        for rest in partitions(t-i,i):
            yield (i,)+rest

for on in ((2,2),(2,1,1)):
    for off in partitions(5):
        cols = tuple(i for i,w in enumerate(on+off) for _ in range(w))
        L=(1<<len(on))-1
        q = [min(s.bit_count(), 2 if not (s&~L) else 3) for s in supports(cols)]
        test(q,(on,off),"rational marked line",on==(2,2) and off==(5,))
print("selected Q counts",dict(summary),"distinct polynomial families",len(distinct))
print("first successful Newton shifts",dict(sorted(shifts.items())))
print("finite separator misses",len(misses),"first five",misses[:5])
print("actual root failures",[m for m in misses if m[-1][0]<m[-1][1]][:10])
```
