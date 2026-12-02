```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, gcd
from time import monotonic

# Cover every ambient dimension at ranks 9 through 18:
# if a <= b <= c, the minimum ambient dimension is b+c-t = rank-a.
R = 18
def rank(F):
    return sum(F[:3])-F[3]

types = sorted(((a,b,c,t) for a,b,c in combinations_with_replacement(range(R+1),3)
                for t in range(a+1) if a+b+c-t <= R), key=rank)
targets = [F for F in types if rank(F)>=9]
print("restriction types by rank:", sorted(Counter(map(rank,targets)).items()), flush=True)

# Exact Kronecker substitution in u=q-2. Each flag count has nonnegative
# u-coefficients by the subflat formula below. At u=1 any fixed-rank flag
# count is at most the number of maximal flags in the product of the three
# arm lattices: extend a chain in the product, then recover its flats by rank.
# Theorem 4.9 and inclusion-exclusion thus bound the l1 norm of each gamma_i
# by 4^rank times this number. Balanced digits recover signed coefficients.
fac3 = [1]
for n in range(1,R+1):
    fac3.append(fac3[-1]*(3**n-1)//2)
def norm_bound(F):
    a,b,c,t = F
    return (4**rank(F)*factorial(a+b+c)//(factorial(a)*factorial(b)*factorial(c))
            *fac3[a]*fac3[b]*fac3[c])
bits = max(norm_bound(F) for F in types).bit_length()+2
base = 1<<bits
q = base+2
mask = base-1
start = monotonic()

@cache
def Q(i):
    return q**i
gauss = [[1]]
gl = [1]
for n in range(1,R+1):
    gauss.append([1]+[gauss[n-1][k-1]+Q(k)*gauss[n-1][k] for k in range(1,n)]+[1])
    gl.append(gl[-1]*Q(n-1)*(Q(n)-1))

@cache
def core(t):
    out = Counter()
    for s in range(t+1):
        h = t-s
        for i in range(h+1):
            for j in range(h-i+1):
                n = gauss[t][s]*gauss[h][i]*gauss[h-i][j]*Q(i*j)
                for ell in range(min(i,j)+1):
                    z = n*gauss[i][ell]*gauss[j][ell]*gl[ell]
                    for v in range(h-i-j+1):
                        out[i+s,j+s,ell+v+s,s] += z*gauss[h-i-j][v]*Q((i+j-ell)*v)
    return out

@lru_cache(maxsize=160)
def lift(t, arms):
    if not arms:
        return core(t)
    axis, e = len(arms)-1, arms[-1]-t
    prev = lift(t,arms[:-1])
    if not e:
        return prev
    out = Counter()
    for U,n in prev.items():
        b = U[axis]
        for j in range(e+1):
            V = U[:axis]+(b+j,)+U[axis+1:]
            out[V] += n*gauss[e][j]*Q((t-b)*j)
    return out

def decode(v):
    p = []
    while v:
        z = v&mask
        if z>=base//2:
            z -= base
        p.append(z)
        v = (v-z)>>bits
    return tuple(p)

G, polys = {(0,0,0,0):(1,)}, {}
for F in types[1:]:
    r = rank(F)
    counts = Counter()
    for (a,b,c,s),n in lift(F[3],F[:3]).items():
        counts[(*sorted((a,b,c)),s)] += n
    assert counts.pop(F)==1
    rows = {}
    for S,n in counts.items():
        s = rank(S)
        row = rows.setdefault(s,[0]*(s+1))
        for i,v in enumerate(G[S]):
            row[i] += n*v
    g, h = [0]*(r+1), [0]*(r+1)
    for s,row in rows.items():
        d = r-s
        for i,v in enumerate(row):
            z = -v if d%2 else v
            h[i+d] += z
            for j in range(i,i+d+1):
                g[j] -= z
    G[F] = tuple(g)
    h = [u+v for u,v in zip(h,g)]
    assert h.pop()==0 and h==h[::-1]
    if r>=9:
        p = []
        for i in range((r-1)//2+1):
            p.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(p)))
        P = tuple(map(decode,p))
        assert all(z and len(z)-1<=sum(comb(a,2) for a in F[:3])
                   and sum(map(abs,z))<=norm_bound(F) for z in P)
        polys[F] = P
assert tuple(p[0] for p in polys[5,5,5,5]) == (
    392167424,32461837568,330916299040,685224265744,237280705614)
print("gamma coefficient polynomials recovered, packed bits",bits,
      "seconds", round(monotonic()-start,2), flush=True)
G.clear()
lift.cache_clear()
core.cache_clear()

def weights(n,h,d):
    return [(-n)**i*h**(d-i) for i in range(d+1)]

def sign_runs(A,sub):
    d = len(A)-1
    e = [a.bit_length()-b.bit_length() for a,b in zip(A,A[1:])]
    runs = []
    for k in range(min(e)-3,max(e)+3):
        for j in range(sub,2*sub):
            n, h = j<<max(k,0), sub<<max(-k,0)
            z = gcd(n,h)
            n,h = n//z,h//z
            w = weights(n,h,d)
            v = sum(i*j for i,j in zip(w,A))
            if v:
                sg = 1 if v>0 else -1
                if not runs or runs[-1][0]!=sg:
                    runs.append((sg,[]))
                runs[-1][1].append((n,h,w))
    return runs

curves = [(0,1),(1,2),(1,1),(1,4),(1,8),(-1,2),(2,2),(1,3),(1,16),
          (2,1),(2,4),(-1,1),(-1,4),(1,32)]
def certify(P):
    A = [p[0] for p in P]
    d = len(P)-1
    if not all(v>0 for v in A) or min(P[0])<0 or min(P[-1])<0:
        return None
    @cache
    def coeffrows(k,L):
        # t=-(n/h)*(1+u/L)^k. Clear its positive denominator.
        cols = []
        for i,p in enumerate(P):
            b = k*i if k>=0 else (-k)*(d-i)
            c = L**(abs(k)*d-b)
            z = [0]*(len(p)+b)
            for j in range(b+1):
                w = c*comb(b,j)*L**(b-j)
                for v,a in enumerate(p):
                    z[v+j] += w*a
            cols.append(z)
        hi = max(map(len,cols))
        return list(zip(*(z+[0]*(hi-len(z)) for z in cols)))[::-1]
    found = {}
    for sub in (4,16,64):
        runs = sign_runs(A,sub)
        if len(runs)!=d+1:
            continue
        for i,(sg,cs) in enumerate(runs[1:-1],1):
            if i in found:
                continue
            mid = (len(cs)-1)/2
            cs = sorted(enumerate(cs),key=lambda j:abs(j[0]-mid))
            for k,L in curves:
                rows = coeffrows(k,L)
                for _,(n,h,w) in cs:
                    if all(sg*sum(a*b for a,b in zip(row,w))>=0 for row in rows):
                        found[i] = (n,h,k,L)
                        break
                if i in found:
                    break
        if len(found)==d-1:
            break
    coeffrows.cache_clear()
    return tuple(found[i] for i in sorted(found)) if len(found)==d-1 else None

stats, misses = Counter(), []
for F in targets:
    C = certify(polys[F])
    if C is None:
        misses.append(F)
    else:
        stats[rank(F)] += 1
        if F in ((5,5,5,5),(9,9,9,9),(0,0,18,0)):
            print("F",F,"separators (n,h,k,L) from zero towards -infinity:",C,flush=True)
print("certified for ALL q>=2 by rank",sorted(stats.items()),flush=True)
print("unresolved by rank",sorted(Counter(map(rank,misses)).items()),"examples",misses[:16],
      "seconds",round(monotonic()-start,2),flush=True)
```
