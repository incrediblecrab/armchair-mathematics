```python
from itertools import combinations
from functools import lru_cache
from math import comb, factorial, prod
import numpy as np
import networkx as nx
import sympy as sp

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()
X = sp.Symbol("x")
xp = sp.Poly(X, X, domain=sp.ZZ)
primes = list(sp.primerange(1009, 1400))

def det(A):
    n = len(A)
    sign = old = 1
    for k in range(n-1):
        if not A[k][k]:
            i = next((i for i in range(k+1,n) if A[i][k]), None)
            if i is None:
                return 0
            A[k],A[i] = A[i],A[k]
            sign = -sign
        v = A[k][k]
        for i in range(k+1,n):
            u = A[i][k]
            for j in range(k+1,n):
                A[i][j] = (v*A[i][j]-u*A[k][j])//old
        old = v
    return sign*A[-1][-1]

@lru_cache(None)
def basis(r):
    a = sp.Poly(1,X,domain=sp.ZZ)
    out = []
    for k in range(r+1):
        out.append(a*(factorial(r)//factorial(k)))
        a *= xp-k
    return out

def fiber(rows,b,j):
    deg = sorted(rows)
    r = max(deg)
    C = [[0,0] for _ in range(r+1)]
    C[0][0] = 1
    D = [[[0,0] for _ in range(10)] for _ in range(r+1)]
    for k in deg:
        for I,h in rows[k]:
            v = h*prod(b[i] for i in I if i!=j)
            m = int(j in I)
            C[k][m] += v
            for i in I:
                if i==j:
                    D[k][i][0] += v
                else:
                    D[k][i][m] += v//b[i]
    cols = [i for i in range(10) if i!=j]
    s = len(deg)
    vals = [[[D[k][i][0]-D[k][j][0]+a*(D[k][i][1]-D[k][j][1])
              for i in cols] for k in deg] for a in range(s+1)]
    gcd = sp.Poly(0,X,domain=sp.ZZ)
    for K in combinations(range(9),s):
        v = [det([[row[i] for i in K] for row in M]) for M in vals]
        if not any(v):
            continue
        P = sp.Poly(0,X,domain=sp.ZZ)
        for B in basis(s):
            P += B*v[0]
            v = [h-g for g,h in zip(v,v[1:])]
        while P.eval(0)==0:
            P = P.exquo(xp)
        gcd = sp.gcd(gcd,P.primitive()[1])
        if gcd.degree()==0:
            break
    return C,D,gcd

# Given the power sums s_m of r field elements z_i, the exponential
# generating function for k-subset sums is e_k(exp(t*z_1),...,exp(t*z_r)).
# Newton identities first compute its Taylor series, then the constant
# coefficient of the monic polynomial of all k-subset sums.
@lru_cache(None)
def tables(p,n):
    inv = np.array([0]+[pow(i,-1,p) for i in range(1,n+1)],dtype=np.int64)
    fact = np.ones(n+1,dtype=np.int64)
    fi = fact.copy()
    for i in range(1,n+1):
        fact[i] = fact[i-1]*i%p
        fi[i] = fi[i-1]*inv[i]%p
    return inv,fact,fi

def subset_product(s,r,k,p):
    N = comb(r,k)
    inv,fact,fi = tables(p,N)
    power = [None]
    for j in range(1,k+1):
        jp = np.array([pow(j,l,p) for l in range(N+1)],dtype=np.int64)
        power.append(np.array(s,dtype=np.int64)*fi%p*jp%p)
    init = np.zeros(N+1,dtype=np.int64)
    init[0] = 1
    E = [init]
    for l in range(1,k+1):
        v = np.zeros_like(init)
        for j in range(1,l+1):
            v += (1 if j%2 else -1)*np.convolve(E[l-j],power[j])[:N+1]
        E.append(v%p*inv[l]%p)
    S = E[k]*fact%p
    c = np.ones(N+1,dtype=np.int64)
    for l in range(1,N+1):
        c[l] = -(c[:l]@S[l:0:-1])*inv[l]%p
    return int(c[-1])

test = (2,4,8,11,19)
for k0 in (1,2,3,4):
    N = comb(5,k0)
    assert subset_product([sum(pow(a,l,1009) for a in test)%1009 for l in range(N+1)],
                          5,k0,1009) == prod(-sum(I) for I in combinations(test,k0))%1009

def field_trace_powers(F,Z,k,p):
    r = len(F)-1
    N = comb(r,k)
    f = np.array(F[:0:-1],dtype=np.int64)  # low-order first; omit monic term
    tr = np.ones(r,dtype=np.int64)
    tr[0] = r
    for l in range(1,r):
        tr[l] = -(sum(F[i]*int(tr[l-i]) for i in range(1,l))+l*F[l])%p
    z = np.zeros(r,dtype=np.int64)
    for (i,),a in Z.terms():
        z[i] = int(a)%p
    y = np.zeros(r,dtype=np.int64)
    y[0] = 1
    out = [r]
    for l in range(1,N+1):
        u = np.convolve(y,z)%p
        for i in reversed(range(r,len(u))):
            u[i-r:i] = (u[i-r:i]-u[i]*f)%p
        y = u[:r].copy()
        out.append(int(y@tr)%p)
    return out

# If h(x)=0 at a stationary weight, the positive sign-factor must give a
# k-subset with sum lambda*(partial_i F-partial_j F)(lambda)/F'(lambda)=0
# in EVERY tangent direction. Test linear combinations of all nine equations.
# One nonzero subset product after a valid mod-p specialization disproves
# this algebraic identity for every conjugate of x, without root rounding.
def exclude(h,C,D,k,j):
    r = len(C)-1
    hc = list(map(int,h.all_coeffs()))
    for p in primes:
        if hc[0]%p==0:
            continue
        xx = np.arange(p,dtype=np.int64)
        y = np.zeros(p,dtype=np.int64)
        for a in hc:
            y = (y*xx+a%p)%p
        for t0 in np.flatnonzero(y==0):
            a = int(t0)
            F = [(u+a*v)%p for u,v in C]
            f = sp.Poly.from_list(F,X,modulus=p)
            if not F[-1] or sp.gcd(f,f.diff()).degree():
                continue
            inv = sp.invert(f.diff(),f)
            for direction in (list(range(1,11)),[2**i for i in range(10)],
                              [int(i==(j+1)%10) for i in range(10)]):
                v = direction[:]
                v[j] -= sum(v)
                coeff = [sum(v[i]*(d[i][0]+a*d[i][1]) for i in range(10))%p for d in D]
                dF = sp.Poly.from_list(coeff+[0],X,modulus=p)
                z = (dF*inv).rem(f)
                val = subset_product(field_trace_powers(F,z,k,p),r,k,p)
                if val:
                    return (p,a,val,tuple(v))
    return None

tot = np.zeros(5,dtype=int)
for idx,name in enumerate(names):
    G = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(G,nodelist=list(range(10)),dtype=int).tolist()
    rows = {}
    for d in range(2,11):
        for I in combinations(range(10),d):
            v = (-1)**d*det([[A[i][j] for j in I] for i in I])
            if v:
                rows.setdefault(d,[]).append((I,v))
    cs = [1]+[sum(v for I,v in rows.get(d,[])) for d in range(1,max(rows)+1)]
    signs = [v>0 for v in cs if v]
    k = sum(a!=b for a,b in zip(signs,signs[1:]))
    rng = np.random.default_rng(515721+idx)
    tests = []
    for l in range(5):
        T = sorted(c for c in nx.enumerate_all_cliques(G) if len(c)==3)
        T = T[int(rng.integers(len(T)))]
        b = list(map(int,rng.permutation(np.arange(2,12))))
        for i in T:
            b[i] += 150+int(rng.integers(16))
        tests.append((b,(2*l+idx)%10))
    if idx==1:
        b0 = [184,8,8,184,184,184,184,13,13,552]
        b1 = [1840,81,79,1841,1839,1842,1838,131,129,5520]
        tests = [(b1,j) for j in range(10)] + [(b0,9)] + tests
    counts = [0]*5
    first = None
    survivors = []
    for b,j in tests:
        C,D,g = fiber(rows,b,j)
        counts[0] += 1
        if g.is_zero:
            counts[4] += 1
            survivors.append(("identically deficient",b,j))
            continue
        many = 0
        for h,_ in sp.factor_list(g)[1]:
            nr = len(h.intervals(inf=0))
            if not nr:
                continue
            many += nr
            cert = exclude(h,C,D,k,j)
            if cert is None:
                survivors.append((b,j,str(h.as_expr()),nr))
            else:
                counts[3] += nr
                if first is None:
                    first = (b,j,list(map(int,h.all_coeffs())),cert)
        counts[1] += (many==0)
        counts[2] += many
    tot += counts
    print(name,"positive degree",k,
          "[fibers, entirely rank-pruned, positive rank candidates, factor-gradient exclusions, deficient fibers]",
          counts,"remaining",survivors[:2],flush=True)
    if idx in (0,1,3) and first:
        print("first exact modular witness (b,j,h descending,(prime,x mod prime,product,direction))",first,flush=True)
print("totals",tot.tolist())
```
