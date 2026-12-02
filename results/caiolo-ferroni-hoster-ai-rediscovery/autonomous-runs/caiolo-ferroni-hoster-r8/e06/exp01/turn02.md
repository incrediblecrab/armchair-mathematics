```python
from functools import cache
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from math import comb
from time import monotonic
import sympy as sp

# For q >= 3 all nonempty admissible fibers outside D span their
# trace differences, so the state set no longer depends on q.
# Recover the entire polynomial dependence on q, not just another sample.
t, z = sp.symbols("t z")
T = 4
td = (0, 1, 1, 1, 2)
def le(L, M):
    return L == 0 or M == T or L == M

@cache
def gauss(q, n, j):
    if not 0 <= j <= n:
        return 0
    if j in (0, n):
        return 1
    return gauss(q, n-1, j-1) + q**j*gauss(q, n-1, j)

@cache
def side(q, n, k, D):
    m = k-1
    types = []
    for L in range(5):
        for b in range(m+1):
            for c in range(n-m+1):
                hs = ([0]*(c == 0) + [1]*(c > 0) + [2]*(b > 0)) if le(L,D) else [3]
                types.extend((L,b+c,b,h) for h in hs)
    up = []
    for L,a,b,h in types:
        row = [[] for _ in range(5)]
        for j,(M,A,B,H) in enumerate(types):
            u,v = B-b, A-B-a+b
            if min(u,v) < 0 or not le(L,M):
                continue
            w = gauss(q,m-b,u)*gauss(q,n-m-a+b,v)*q**((m-B)*v)
            if H == 3:
                w *= q**((2-td[M])*(A-a))
            else:
                h0 = int(h == 0)
                hI = q**v if h != 2 else 0
                w *= (h0,hI-h0,q**(A-a)-hI)[H]*q**((1-td[M])*(A-a))
            if w:
                row[M].append((j,A,w))
        up.append(row)
    return types,up

@cache
def pair_structure(p1,p2,cross):
    A,_ = side(3,*p1,1)
    C,_ = side(3,*p2,1+cross)
    # Each nonempty local projection generates its WHOLE trace for q>=3.
    return sorted(((td[L]+a+b,i,j) for i,(L,a,_,_) in enumerate(A)
                   for j,(M,b,_,_) in enumerate(C)
                   if L == M and (not L or a or b)), reverse=True)

def gamma_at(q,p1,p2,cross):
    n,k = p1
    m,l = p2
    r = 2+n+m
    A,U = side(q,n,k,1)
    C,W = side(q,m,l,1+cross)
    N = q**(n+1)+q**(m+1)+(q**k+q**l-2)//(q-1)-2*(q+1)
    bits = 1+r*(2*N).bit_length()
    base = 1 << bits
    R = [(-base)**d for d in range(r+1)]
    B = [(-1)**d*((base**(d+1)-1)//(base-1)) for d in range(r+1)]
    H = [[None]*len(C) for _ in A]
    for rk,i,j in pair_structure(p1,p2,cross):
        sums = [0]*(r-rk+1)
        for M in range(5):
            nm = q-1 if M == 3 and A[i][0] == 0 else 1
            h = td[M]-rk
            for u,a,uN in U[i][M]:
                Hu = H[u]
                w = nm*uN
                for v,b,vN in W[j][M]:
                    val = Hu[v]
                    if val is not None:
                        sums[h+a+b] += w*vN*val
        assert sums[0] == 0
        H[i][j] = R[r-rk]-sum(B[d]*sums[d] for d in range(1,len(sums)))
    assert rk == 0
    val = H[i][j]
    f = [(val >> (bits*d)) % base for d in range(r)]
    assert val >> (bits*r) == 0 and f == f[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(f[j])
        for i in range(r-2*j):
            f[i+j] -= g[-1]*comb(r-1-2*j,i)
    assert not any(f)
    return g

def interpolate(nodes, ys):
    # Newton interpolation, returned in the ordinary power basis at q=3.
    d = list(ys)
    co = [d[0]]
    for j in range(1,len(nodes)):
        nxt = []
        for i in range(len(d)-1):
            v,rem = divmod(d[i+1]-d[i], nodes[i+j]-nodes[i])
            assert rem == 0
            nxt.append(v)
        d = nxt
        co.append(d[0])
    f = [co[-1]]
    for a,c in zip(reversed(nodes[:-1]),reversed(co[:-1])):
        f = [c+(3-a)*f[0]] + [f[i-1]+(3-a)*f[i] for i in range(1,len(f))] + [f[-1]]
    return sp.Poly.from_list(f[::-1],t,domain=sp.ZZ)

def disc(g):
    if len(g) == 3:
        c,b,a = g
        return b*b-4*a*c
    if len(g) == 4:
        d,c,b,a = g
        return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    e,d,c,b,a = g
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return (4*I**3-J**2).exquo_ground(27)

def sturm(g,s):
    p = sp.Poly.from_list([a.eval(s) for a in reversed(g)],z,domain=sp.QQ)
    f = p.sqf_part()
    chain = f.sturm()
    def V(seq):
        signs = [1 if a > 0 else -1 for a in seq if a]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (p.degree(), f.degree(), V((-1)**a.degree()*a.LC() for a in chain),
            V(a.eval(0) for a in chain))

params = [(n,k) for n in range(2,5) for k in range(1,n+1)]
primes = list(sp.primerange(3,200))
stats = defaultdict(list)
small = {}
start = monotonic()
for p1,p2 in combinations_with_replacement(params,2):
    n,m = p1[0],p2[0]
    r = n+m+2
    # In any chain the projections in the two U's lie in complete flags.
    # Their choices cost degree <= C(n,2)+C(m,2); a flag in T costs <=1.
    # Extending the two graph maps costs at most q^2 per new projected
    # dimension. Chain ranks/length have only finitely many choices.
    D = comb(n,2)+comb(m,2)+1+2*(n+m)
    for cross in (0,1):
        nodes = primes[:D+1]
        rows = [gamma_at(q,p1,p2,cross) for q in nodes]
        g = [interpolate(nodes,y) for y in zip(*rows)]
        check = primes[D+1]
        assert [f.eval(check-3) for f in g] == gamma_at(check,p1,p2,cross)
        if p1 == p2 == (2,1):
            small[cross] = g
        discriminant = disc(g)
        tests = (g[0],g[-1],discriminant)
        shift = 0
        while not all(all(v >= 0 for v in (f if not shift else f.shift(shift)).all_coeffs())
                      and f.eval(shift) > 0 for f in tests):
            if any(f.LC() <= 0 for f in tests) or shift >= 128:
                print("TAIL REQUIRES STURM IN q:",p1,p2,cross,"shift",shift,flush=True)
                break
            shift = 1 if shift == 0 else 2*shift
        else:
            # At/above shift, leading and constant gamma coefficients and
            # discriminant never vanish. One Sturm sample fixes root type.
            for s in range(shift+1):
                cert = sturm(g,s)
                if cert != (len(g)-1,len(g)-1,len(g)-1,0):
                    print("EXCEPTION q,params,cross,gamma,Sturm:",s+3,p1,p2,cross,
                          [f.eval(s) for f in g],cert,flush=True)
                    break
            else:
                stats[r].append((shift,int(discriminant.degree()),max(f.degree() for f in g)))
    if p2 == params[-1]:
        print("finished first side",p1,"elapsed seconds",int(monotonic()-start),flush=True)

for r,vals in sorted(stats.items()):
    print("rank",r,"certified models",len(vals),"shift histogram",dict(Counter(v[0] for v in vals)),
          "discriminant degree range",tuple(f(v[1] for v in vals) for f in (min,max)),
          "max gamma coefficient degree",max(v[2] for v in vals))
print("dim=(4,4), k=(1,1), crossed minus aligned gamma coefficients, t=q-3:",
      [sp.factor((a-b).as_expr()) for a,b in zip(small[1],small[0])])
```
