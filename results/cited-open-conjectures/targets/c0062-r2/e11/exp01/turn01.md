```python
from collections import Counter
from functools import cache
from itertools import product, permutations
from math import comb, factorial
import numpy as np
import sympy as sp

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b)+1))

@cache
def cells(a):
    return {(i,j): (v-j-1, sum(w > j for w in a[i+1:]))
            for i,v in enumerate(a) for j in range(v)}

@cache
def edge(a, b):
    # c_a/c_b times Macdonald's monic horizontal-strip branching weight.
    ca, cb = cells(a), cells(b)
    strip = ca.keys() - cb.keys()
    rows, cols = {i for i,j in strip}, {j for i,j in strip}
    f = Counter()
    for diagram, sign in ((ca,1),(cb,-1)):
        for (i,j),(arm,leg) in diagram.items():
            prime = i in rows and j not in cols
            f[arm+int(prime), leg+int(not prime)] += sign
    return tuple((i,j,e) for (i,j),e in f.items() if e)

def bounds(a):
    return sum(v*(v-1)//2 for v in a), sum((i+1)*v for i,v in enumerate(a))

def apply_factors(src, shape, factors):
    v = np.zeros(shape, dtype=object)
    u,w = src.shape
    v[:min(u,shape[0]),:min(w,shape[1])] = src[:shape[0],:shape[1]]
    for i,j,e in factors:
        assert i+j > 0
        for _ in range(abs(e)):
            x,y = i,j
            while x < shape[0] and y < shape[1]:
                part = v[:shape[0]-x,:shape[1]-y]
                if e > 0:
                    v[x:,y:] = v[x:,y:] - part
                    break
                v[x:,y:] = v[x:,y:] + part
                x,y = 2*x,2*y
    return v

@cache
def strips(a, size):
    return tuple(tuple(i for i in b if i) for b in
                 product(*(range(v,a[i]+1) for i,v in enumerate(a[1:]+(0,))))
                 if sum(b)==size)

one = np.array([[1]], dtype=object)

@cache
def mon(a, g):
    # [m_g] J_a, in Z[q,t]; bounds follow from c_a and boundedness
    # of each b_beta/b_alpha branching factor at q=infinity or t=infinity.
    A,B = bounds(a)
    shape = A+1,B+1
    if a == g:
        return apply_factors(one, shape, edge(a, ()))
    v = np.zeros(shape, dtype=object)
    tail = g[1:]
    for b in strips(a,sum(tail)):
        if dominates(b,tail):
            v += apply_factors(mon(b,tail), shape, edge(a,b))
    return v

def delta_weights(lam, mu):
    # Paper (4.2): [P_mu(t)]J_lam = [z^mu] Delta_t(z) J_lam(z).
    N = len(mu)
    cap = tuple(sum(lam[:i])-sum(mu[:i]) for i in range(1,N))
    L = 1+sum(cap)
    init = np.zeros(L,dtype=object)
    init[0] = 1
    tab = {(0,)*(N-1):init}
    for i in range(N):
        for j in range(i+1,N):
            nxt = {u:p.copy() for u,p in tab.items()}
            for u,p in tab.items():
                for h in range(1,1+min(cap[v]-u[v] for v in range(i,j))):
                    z = tuple(a+h if i<=v<j else a for v,a in enumerate(u))
                    if z not in nxt:
                        nxt[z] = np.zeros(L,dtype=object)
                    nxt[z][h:] += p[:L-h]
                    nxt[z][h-1:] -= p[:L-h+1]
            tab = nxt
    weights = {}
    for u,p in tab.items():
        e = (0,)+u+(0,)
        g = tuple(mu[i]+e[i+1]-e[i] for i in range(N))
        if min(g)<0:
            continue
        g = tuple(sorted(filter(None,g),reverse=True))
        if dominates(lam,g):
            if g not in weights:
                weights[g] = np.zeros(L,dtype=object)
            weights[g] += p
    return {g:p for g,p in weights.items() if np.any(p)}

def numerator(lam,mu):
    W = delta_weights(lam,mu)
    A,B = bounds(lam)
    L = len(next(iter(W.values())))
    v = np.zeros((A+1,B+L),dtype=object)
    for g,p in W.items():
        M = mon(lam,g)
        for j,c in enumerate(p):
            if c:
                v[:,j:j+B+1] += c*M
    for _ in mu:
        v = np.cumsum(v,axis=1)
        assert not np.any(v[:,-1]), "inexact target-row normalization"
        v = v[:,:-1]
    aa,bb = np.nonzero(v)
    R = v[:max(aa)+1,:max(bb)+1].copy()
    assert not np.any(R[0]), "q=0 specialization"
    return R, len(W)

def schur_check(lam,mu,R):
    # Independent q=t=2 check by the Weyl alternant and the t-Kostant
    # partition function, not by the monomial branching recursion.
    N = len(mu)
    lam = lam+(0,)*(N-len(lam))
    rho = tuple(range(N-1,-1,-1))
    cap = tuple(sum(lam[:i])-sum(mu[:i]) for i in range(1,N))
    tab = {(0,)*(N-1):1}
    for i in range(N):
        for j in range(i+1,N):
            nxt = {}
            for u,c in tab.items():
                for h in range(1+min(cap[v]-u[v] for v in range(i,j))):
                    z = tuple(a+h if i<=v<j else a for v,a in enumerate(u))
                    nxt[z] = nxt.get(z,0)+(c<<h)
            tab = nxt
    K = 0
    for perm in permutations(range(N)):
        z = [lam[v]+rho[v]-mu[i]-rho[i] for i,v in enumerate(perm)]
        sign = (-1)**sum(v>w for i,v in enumerate(perm) for w in perm[i+1:])
        K += sign*tab.get(tuple(sum(z[:i]) for i in range(1,N)),0)
    hook = 1
    for a,l in cells(lam).values():
        hook *= 1-(1<<(a+l+1))
    assert sum(int(R[i,j])<<(int(i)+int(j)) for i,j in zip(*np.nonzero(R))) * (-1)**N == hook*K
    return K

def ray_test(r):
    lam,mu = (2*r+1,5,3,3),(2*r-2,4,4,2,2,2)
    R, nw = numerator(lam,mu)
    A,B = (i-1 for i in R.shape)
    m = sum(lam)-len(mu)
    K2 = schur_check(lam,mu,R)
    Z,order = R,0
    while not np.any(np.sum(Z,axis=1)):
        Z = np.cumsum(Z,axis=1)[:,:-1]
        order += 1
    assert order >= 2
    D = m-order-1
    print("r, interval weights, q/t degrees, R terms, t=1 order, K(2):",
          r,nw,(A,B),np.count_nonzero(R),order,K2,flush=True)
    rays = [z for z in range(1,4*A) if z%4]
    samples = {z:[] for z in rays}
    h0 = B+1
    for h in range(h0,h0+D+2):
        k = 4*h
        v = np.zeros(A*k+Z.shape[1],dtype=object)
        for a,row in enumerate(Z):
            v[k*a:k*a+len(row)] += row
        for _ in range(D+1):
            v = np.cumsum(v)
            assert v[-1]==0, "inexact specialized division"
            v = v[:-1]
        for z in rays:
            samples[z].append(int(v[h*z]) if h*z<len(v) else 0)
    s = sp.Symbol("s")
    fac = factorial(D)
    degrees, zero, roots, admiss_roots = Counter(), [], 0, 0
    neg, positive_at_start = [], []
    for z,vals in samples.items():
        # Form D! F_{z/4}(4(h0+s)) in the ordinary power basis.
        coeff = [0]*(D+1)
        falling = [1]
        diff = vals[:]
        for j in range(D+1):
            c = diff[0]*(fac//factorial(j))
            for i,f in enumerate(falling):
                coeff[i] += c*f
            falling = [-j*falling[0]] + [falling[i-1]-j*falling[i] for i in range(1,len(falling))] + [falling[-1]]
            diff = [b-a for a,b in zip(diff,diff[1:])]
        assert diff == [0]
        if not any(coeff):
            zero.append(z)
            continue
        poly = sp.Poly.from_list(coeff[::-1],s,domain=sp.ZZ)
        degrees[int(poly.degree())] += 1
        if vals[0]>0:
            positive_at_start.append((vals[0],z))
        intervals = poly.intervals(eps=sp.Rational(1,4))
        roots += len(intervals)
        points = {0}
        for (lo,hi),mult in intervals:
            if lo>=0 or (hi>=0 and poly.count_roots(0,hi)):
                admiss_roots += 1
            for b in (int(sp.floor(lo)),int(sp.floor(hi))):
                points.update(i for i in (b-1,b,b+1,b+2) if i>=0)
        for u in sorted(points):
            val,rem = divmod(int(poly.eval(u)),fac)
            assert rem == 0
            if val < 0:
                k,d = 4*(h0+u),z*(h0+u)
                direct = sum(int(R[a,b])*comb(d-k*int(a)-int(b)+m-1,m-1)
                             for a,b in zip(*np.nonzero(R)) if k*int(a)+int(b)<=d)
                assert direct==val
                neg.append((lam,mu,k,d,val))
                break
    print("r,k_min,rays,zero z (=4x),degree histogram,isolated roots,admissible real roots:",
          r,4*h0,len(rays),zero,dict(degrees),roots,admiss_roots,flush=True)
    print("least positive at k_min (value,z), midpoint example (z,value), negative witnesses:",
          min(positive_at_start,default=None),(2*A+1,samples[2*A+1][0]),neg,flush=True)
    for f in (mon,edge,strips,cells):
        f.cache_clear()

for r in (3,4,5):
    ray_test(r)
```
