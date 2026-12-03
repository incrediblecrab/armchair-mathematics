```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt
from time import monotonic
import sympy as sp

start = monotonic()
N = 33000
phi = list(range(N))
primes = [[] for _ in range(N)]
for p in range(2, N):
    if phi[p] == p:
        for j in range(p, N, p):
            phi[j] -= phi[j] // p
            primes[j].append(p)
fib = defaultdict(list)
for j in range(2, N):
    if phi[j] >= 16 and 2*phi[j] < 194*(1 << len(primes[j])):
        fib[phi[j]].append(j)
pairs = [(d,n,m) for d,js in sorted(fib.items()) for n,m in combinations(js,2)]
ids = sorted({j for d,n,m in pairs for j in (n,m)})
assert len(pairs) == 8753

# Low half of Phi_j via the truncated Mobius product; reciprocity gives the rest.
def lowhalf(j):
    k = phi[j]//2
    a = [1]+[0]*k
    ds = [(j,1)]
    for p in primes[j]:
        ds += [(d//p,-s) for d,s in ds]
    for d,s in sorted(ds, reverse=True):
        if s == 1:
            for i in range(k,d-1,-1):
                a[i] -= a[i-d]
        else:
            for i in range(d,k+1):
                a[i] += a[i-d]
    return a
lo = {j:lowhalf(j) for j in ids}
x,t = sp.symbols("x t")
for j in ids[::60]:
    full = lo[j] + lo[j][-2::-1]
    assert full == sp.cyclotomic_poly(j,x,polys=True).all_coeffs()
at = {j:(2*sum(a[:-1])+a[-1],
         2*sum(a[:-1:2])-2*sum(a[1:-1:2])+(-1)**(len(a)-1)*a[-1])
      for j,a in lo.items()}

# Lane v represents the monic octic whose eight lower coefficients
# are the base-3 digits of v, least significant first.
M = 3**8
ALL = (1 << M)-1
Z = (0,0)
def add(a,b):
    u,v = a
    s,two = b
    az,bz = ~(u|v),~(s|two)
    return ((az&s)|(u&bz)|(v&two), (az&two)|(v&bz)|(u&s))
def neg(a): return (a[1],a[0])
def mul(a,b):
    u,v = a
    s,w = b
    return ((u&s)|(v&w), (u&w)|(v&s))
def mon(i,c):
    a = [Z]*8
    a[i] = (ALL,0) if c==1 else (0,ALL)
    return a
minusg = []
for i in range(8):
    step = 3**i
    b = ((1<<step)-1) * (ALL//((1<<(3*step))-1))
    minusg.append((b<<(2*step),b<<step))

L = [mon(0,2),mon(1,1)]
for k in range(2,max(d for d,_,_ in pairs)//2+1):
    a,b = L[-2:]
    shifted = [Z]+b[:-1]
    L.append([add(add(shifted[i],mul(b[7],minusg[i])),neg(a[i]))
              for i in range(8)])
def traces_mod3(a):
    k = len(a)-1
    r = [Z]*8
    c = a[k]%3
    if c: r[0] = mon(0,c)[0]
    for h,v in enumerate(reversed(a[:-1]),1):
        v %= 3
        if v==1:
            r = [add(u,w) for u,w in zip(r,L[h])]
        elif v==2:
            r = [add(u,neg(w)) for u,w in zip(r,L[h])]
    return r
tr = {j:traces_mod3(lo[j]) for j in ids}
def divisible_mask(n,m):
    b = ALL
    for (u,v),(s,w) in zip(tr[n],tr[m]):
        b &= ~((u^w)|(v^s))
        if not b: break
    return b

# A split lift has the form f*f*, with f monic of constant c=1 or 2.
# For each c and pair of endpoint residues, index all possible monic
# trace reductions of f*f*/c.  This is a second, necessary local test.
cheb = [[2]+[0]*8,[0,1]+[0]*7]
for k in range(2,9):
    cheb.append([a-b for a,b in zip([0]+cheb[-1][:-1],cheb[-2])])
def normtrace(a):
    corr = [sum(u*v for u,v in zip(a,a[i:])) for i in range(9)]
    g = [corr[0]]+[0]*8
    for i in range(1,9):
        for k in range(i+1):
            g[k] += corr[i]*cheb[i][k]
    inv = pow(a[0],-1,3)
    assert g[8]*inv%3 == 1
    return sum((g[i]*inv%3)*3**i for i in range(8))
allowed = defaultdict(int)
for mid in product(range(3), repeat=7):
    for c in (1,2):
        a = (c,)+mid+(1,)
        i = sum(a)%3
        j = (sum(a[::2])-sum(a[1::2]))%3
        allowed[c,i,j] |= 1 << normtrace(a)
@lru_cache(None)
def endpoint_mask(A,B):
    b = 0
    for u in range(1,isqrt(A)+1):
        if A%(u*u): continue
        for v in range(1,isqrt(B)+1):
            if B%(v*v) or (u-v)%2: continue
            for c in (1,2):
                b |= allowed[c,u%3,v%3]
    return b

def trace_Z(a):
    k = len(a)-1
    q0,q1 = [2],[0,1]
    r = [a[k]]+[0]*k
    for i,v in enumerate(reversed(a[:-1]),1):
        for h,b in enumerate(q1): r[h] += v*b
        q0,q1 = q1,[s-b for s,b in zip([0]+q1,q0+[0]*(len(q1)+1-len(q0)))]
    return sp.Poly.from_list(r[::-1],gens=t,domain=sp.ZZ)
def lift(G):
    k = G.degree()
    a = [0]*(2*k+1)
    for (i,),v in G.terms():
        for h in range(i+1):
            a[k-i+2*h] += int(v)*comb(i,h)
    return sp.Poly.from_list(a[::-1],gens=x,domain=sp.ZZ)

stats = Counter()
bybin = defaultdict(Counter)
small = []
hard = []
for d,n,m in pairs:
    b = divisible_mask(n,m)
    row = bybin[next(v for v in (48,96,192,384,768,1536,3072) if d<=v)]
    row["pairs"] += 1
    if not b: continue
    row["trace_survive_3"] += 1
    A,B = (at[n][i]+at[m][i] for i in (0,1))
    h = b & endpoint_mask(A,B)
    if not h: continue
    row["norm_endpoint_survive_3"] += 1
    row["admissible_modular_octics"] += h.bit_count()
    if d<=128:
        small.append((d,n,m))
    else:
        hard.append((d,n,m))
print("p=3 full census (upper ends of disjoint totient bins):",
      [(v,dict(r)) for v,r in sorted(bybin.items())],flush=True)
print("remaining above 128:",len(hard),
      "largest totient:",max((d for d,n,m in hard),default=0),
      "first ten:",hard[:10],"seconds:",round(monotonic()-start,2),flush=True)

@lru_cache(None)
def exacttrace(j): return trace_Z(lo[j])
for d,n,m in small:
    T = exacttrace(n)+exacttrace(m)
    stats["pairs_factored_over_Q"] += 1
    if d<=32:
        # Independent check of all 6561 divisibility lanes on selected pairs
        # through complete modular factorization and degree-eight products.
        import warnings
        from sympy.utilities.exceptions import SymPyDeprecationWarning
        warnings.filterwarnings("ignore",category=SymPyDeprecationWarning)
        F = T.set_modulus(3)
        opts = [sp.Poly(1,t,modulus=3)]
        for fac,e in F.factor_list()[1]:
            old = opts[:]
            for w in old:
                v = w
                for _ in range(e):
                    if v.degree()+fac.degree()>8: break
                    v *= fac
                    opts.append(v)
        chk = sum(1 << sum((int(w.nth(i))%3)*3**i for i in range(8))
                  for w in opts if w.degree()==8)
        assert chk == divisible_mask(n,m)
    for G,e in T.factor_list()[1]:
        if G.degree()!=8: continue
        H = lift(G)
        ff = H.factor_list()[1]
        stats["trace_octics_with_multiplicity"] += e
        if len(ff)==1:
            assert ff[0][0].degree()==16 and ff[0][1]==1
            stats["cyclotomic" if ff[0][0].is_cyclotomic else "irreducible_noncyclotomic"] += e
        else:
            assert sorted((v.degree(),z) for v,z in ff)==[(8,1),(8,1)]
            f,g = (v for v,z in ff)
            assert sp.Poly.from_list(f.all_coeffs()[::-1],gens=x).monic()==g.monic()
            S = sp.cyclotomic_poly(n,x,polys=True)+sp.cyclotomic_poly(m,x,polys=True)
            C = sp.Poly(1,x,domain=sp.ZZ)
            for v,z in S.factor_list()[1]:
                if v.is_cyclotomic: C *= v**z
            print("COUNTEREXAMPLE:",n,m,"G:",G.as_expr(),"f,g:",f.as_expr(),g.as_expr(),
                  "cyclotomic part:",C.as_expr(),"residual:",S.exquo(C).as_expr(),flush=True)
            stats["split"] += e
print("Q audit of all norm-endpoint survivors through D=128:",dict(stats),
      "seconds:",round(monotonic()-start,2))
```
