```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, gcd, frexp
from time import monotonic
import numpy as np

R = 18
start = monotonic()

def rank(F):
    return sum(F[:3])-F[3]

types = sorted(((a,b,c,t) for a,b,c in combinations_with_replacement(range(R+1),3)
                for t in range(a+1) if a+b+c-t <= R), key=rank)
targets = [F for F in types if rank(F)>=9]

# Pack the polynomial in u=q-2 into one integer, using the flag-count norm bound.
fac3 = [1]
for n in range(1,R+1):
    fac3.append(fac3[-1]*((3**n-1)//2))
def bound(F):
    a,b,c,t = F
    return (4**rank(F)*factorial(a+b+c)//(factorial(a)*factorial(b)*factorial(c))
            *fac3[a]*fac3[b]*fac3[c])
bits = max(map(bound,types)).bit_length()+2
base = 1<<bits
q = base+2
@cache
def Q(i):
    return q**i
gauss, gl = [[1]], [1]
for n in range(1,R+1):
    gauss.append([1]+[gauss[n-1][k-1]+Q(k)*gauss[n-1][k]
                      for k in range(1,n)]+[1])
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
        z = v % base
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
        gs = G[S]
        for i in range(s//2+1):
            row[i] += n*gs[i]
    g,h = [0]*(r+1),[0]*(r+1)
    for s,row in rows.items():
        for i in range((s-1)//2+1):
            row[s-i] = row[i]
        d = r-s
        for i,v in enumerate(row):
            z = -v if d%2 else v
            h[i+d] += z
            for j in range(i,i+d+1):
                g[j] -= z
    assert g==g[::-1]
    G[F] = tuple(g)
    h = [u+v for u,v in zip(h,g)]
    assert h.pop()==0 and h==h[::-1]
    if r>=9:
        p = []
        for i in range((r-1)//2+1):
            p.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(p)))
        P = tuple(map(decode,p))
        assert all(z and sum(map(abs,z))<=bound(F) for z in P)
        assert P[0][0]>0 and P[-1][0]>0 and min(P[0])>=0 and min(P[-1])>=0
        polys[F] = P
assert tuple(p[0] for p in polys[5,5,5,5]) == (
    392167424,32461837568,330916299040,685224265744,237280705614)
G.clear()
lift.cache_clear()
core.cache_clear()
print("recovered",len(polys),"integer polynomial vectors in",round(monotonic()-start,2),"s",flush=True)

def value(p,t):
    v = 0
    for a in reversed(p):
        v = v*t+a
    return v

def positive_roots_guess(A):
    scale = max(map(abs,A))
    zs = np.roots([v/scale for v in reversed(A)])
    # Used only to suggest rationals. A failed suggestion is not a hit.
    if any(z.real>=0 for z in zs):
        return []
    return sorted(-float(z.real) for z in zs)

def dyadic(y):
    _,e = frexp(y)
    e -= 10
    n,h = round(y/(2.**e))<<max(e,0), 1<<max(-e,0)
    g = gcd(n,h)
    return n//g,h//g

def weights(n,h,d):
    return tuple((-n)**i*h**(d-i) for i in range(d+1))

def shift(p,s):
    if not s:
        return list(p)
    z = []
    for a in reversed(p):
        z = [a+s*(z[0] if z else 0)]+[i+s*j for i,j in zip(z,z[1:])]+z[-1:]
    return z

def tail(P,b):
    # For q>=b certify separators -n*q^k/h. Adjacent separators
    # cannot cross once they have strict opposite signs for every q.
    d = len(P)-1
    A = [value(p,b-2) for p in P]
    roots = positive_roots_guess(A)
    if len(roots)!=d:
        return None
    cols = [shift(p,b-2) for p in P]
    @cache
    def rows(k):
        rr = []
        for i,p in enumerate(cols):
            e = k*i if k>=0 else -k*(d-i)
            z = p[:]
            for _ in range(e):
                z = [b*z[0]]+[a+b*v for a,v in zip(z,z[1:])]+z[-1:]
            rr.append(z)
        hi = max(map(len,rr))
        return list(zip(*(z+[0]*(hi-len(z)) for z in rr)))[::-1]
    cert = []
    prevn,prevh = 0,1
    for i,(l,r) in enumerate(zip(roots,roots[1:]),1):
        sg = (-1)**i
        found = False
        for k in (0,1,2,-1,3):
            rr = rows(k)
            for w in (.5,.25,.75,.1,.9,.03,.97):
                y = l**(1-w)*r**w
                n,h = dyadic(y/b**k)
                n0,h0 = n*b**max(0,k),h*b**max(0,-k)
                if n0*prevh<=prevn*h0:
                    continue
                W = weights(n,h,d)
                if (sg*sum(a*v for a,v in zip(rr[-1],W))>0 and
                    all(sg*sum(a*v for a,v in zip(row,W))>=0 for row in rr)):
                    cert.append((n,h,k))
                    prevn,prevh = n0,h0
                    found = True
                    break
            if found:
                break
        if not found:
            rows.cache_clear()
            return None
    rows.cache_clear()
    return tuple(cert)

def discrete(P,b,F):
    d = len(P)-1
    for q0 in range(2,b):
        A = [value(p,q0-2) for p in P]
        roots = positive_roots_guess(A)
        prevn,prevh = 0,1
        good = len(roots)==d
        for i,(l,r) in enumerate(zip(roots,roots[1:]),1):
            n,h = dyadic((l*r)**.5)
            if n*prevh<=prevn*h or (-1)**i*sum(a*v for a,v in zip(A,weights(n,h,d)))<=0:
                good = False
                break
            prevn,prevh = n,h
        if not good:
            import sympy as sp
            Z = sp.Poly.from_list(A[::-1],gens=sp.Symbol("t")).sqf_part()
            seq = Z.sturm()
            def changes(vals):
                vals = [v>0 for v in vals if v]
                return sum(a!=b for a,b in zip(vals,vals[1:]))
            vm = changes([p.LC()*(-1)**p.degree() for p in seq])
            vz = changes([p.TC() for p in seq])
            if vm-vz!=Z.degree():
                print("possible HIT; check that q is a prime power:",F,q0,A,Z.degree(),vm,vz,flush=True)
                return False
    return True

stats, cutoffs, misses = Counter(), Counter(), []
for F in targets:
    r = rank(F)
    P = polys[F]
    for b in (2,16,64,256):
        cert = tail(P,b)
        if cert is not None:
            assert discrete(P,b,F)
            stats[r] += 1
            cutoffs[b] += 1
            if F in ((0,0,18,0),(5,5,5,5),(8,8,8,8),(9,9,9,9)):
                print("sample F, tail cutoff, separators (n,h,k):",F,b,cert,flush=True)
            break
    else:
        misses.append(F)
    if F == (r//2,)*4 and r%2==0:
        print("rank",r,"time",round(monotonic()-start,2),flush=True)
    if monotonic()-start>267:
        print("time guard after",F,flush=True)
        break
print("certified for every prime power by rank:",sorted(stats.items()),
      "tail cutoffs:",sorted(cutoffs.items()),flush=True)
print("unresolved by rank:",sorted(Counter(map(rank,misses)).items()),
      "first unresolved:",misses[:24],"elapsed:",round(monotonic()-start,2),flush=True)
```
