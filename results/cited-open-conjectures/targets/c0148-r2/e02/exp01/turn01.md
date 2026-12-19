```python
from itertools import permutations, accumulate
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
import numpy as np
import sympy as sp

def parts(n, cap=8):
    if not n:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in parts(n-k, k):
            yield (k,) + rest

L = list(parts(8))
T = len(L)
D = factorial(8)
x = sp.Symbol("x")

@cache
def pm(alpha, rho):
    # Coefficient of x^alpha in p_rho.
    if not rho:
        return int(not alpha)
    k = rho[0]
    return sum(pm(tuple(sorted((z for z in alpha[:i]+(a-k,)+alpha[i+1:] if z),
                               reverse=True)), rho[1:])
               for i, a in enumerate(alpha) if a >= k)

@cache
def chi(beta, rho):
    # Alternant extraction of the Schur coefficient of p_rho.
    if not rho:
        return int(beta == tuple(range(7, -1, -1)))
    total = 0
    for i, a in enumerate(beta):
        z = a-rho[0]
        if z < 0 or z in beta:
            continue
        sign = (-1)**sum(t > z for t in beta[i+1:])
        total += sign*chi(tuple(sorted(beta[:i]+(z,)+beta[i+1:], reverse=True)), rho[1:])
    return total

B = sp.Matrix([[pm(alpha, rho) for rho in L] for alpha in L])
BI = D*B.inv()
assert all(z.is_Integer for z in BI)
BI = np.array([[int(z) for z in row] for row in BI.tolist()], dtype=object)
C = np.array([[chi(tuple((lam+(0,)*8)[i]+7-i for i in range(8)), rho)
               for rho in L] for lam in L], dtype=object)

def prod_u_minus_one(weights):
    p = [1]
    for w in weights:
        t = [0]*(len(p)+w)
        for i, c in enumerate(p):
            t[i] -= c
            t[i+w] += c
        p = t
    return p

def numerators(mu):
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    ix = {c:k for k,c in enumerate(cells)}
    A = sum(comb(z,2) for z in mu)
    M = sum(i*z for i,z in enumerate(mu))
    W = 8+M
    triples, desc, armslegs = [], [], []
    for k,(i,j) in enumerate(cells):
        w = ix.get((i-1,j),8)
        leg = sum(z>j for z in mu[i+1:])
        armslegs.append((mu[i]-1-j,leg+1))
        if w != 8:
            desc.append((k,w,leg+1))
        triples.extend((k,ix[i,jj],w) for jj in range(j+1,mu[i]))

    hist = np.zeros((128,A+1,M+1), dtype=np.int64)
    for pi in permutations(range(8)):
        p = pi+(8,)
        inv = sum((p[k]>p[l])+(p[l]>p[w])-(p[k]>p[w]) for k,l,w in triples)
        maj = sum(t for k,w,t in desc if p[k]>p[w])
        pos = [0]*8
        for i,z in enumerate(pi):
            pos[z] = i
        mask = sum(1<<i for i in range(7) if pos[i]>pos[i+1])
        hist[mask,inv,maj] += 1
    H = []
    for alpha in L:
        cuts = sum(1<<(i-1) for i in accumulate(alpha[:-1]))
        H.append(hist[[m for m in range(128) if not (m & ~cuts)]].sum(axis=0))
    power = (BI @ np.array(H,dtype=object).reshape(T,-1)).reshape(T,A+1,M+1)
    ext = np.zeros((T,A+1,W+1), dtype=object)
    for i,rho in enumerate(L):
        for z,c in enumerate(prod_u_minus_one(rho)):
            if c:
                ext[i,:,z:z+M+1] += c*power[i]
    nums = (C @ ext.reshape(T,-1)).reshape(T,A+1,W+1)
    assert not (nums % D).any()
    nums //= D
    result = [{(a,b):int(row[a,b]) for a in range(A+1) for b in range(W+1) if row[a,b]}
              for row in nums]

    # Independent diagonal Schur coefficient from (1.1) and monicity.
    diag = {(0,0):1}
    for arm,w in armslegs:
        new = Counter()
        for (a,b),c in diag.items():
            new[a,b+w] += c
            new[a+arm,b] -= c
        diag = {key:c for key,c in new.items() if c}
    assert result[L.index(mu)] == diag
    return A,W,[w for _,w in armslegs],result

def rising(a):
    # Coefficients of 7! binom(X-a+7,7), ascending.
    p = [1]
    for z in range(1,8):
        t = [0]*(len(p)+1)
        for i,c in enumerate(p):
            t[i] += (z-a)*c
            t[i+1] += c
        p = t
    return p

def differences(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return tuple(out)

def poly(co):
    return sp.Poly.from_list(list(reversed(co)), gens=x, domain=sp.ZZ)

@cache
def leading_roots(co):
    p = poly(co)
    stripped = p
    for z in [0,1]:
        while stripped.eval(z) == 0:
            stripped = stripped.exquo(sp.Poly(x-z,x))
    return stripped.intervals(inf=0,sup=1), sp.sign(p.eval(sp.Rational(1,2)))

@cache
def full_roots(co,j0):
    return poly(co).intervals(inf=j0,eps=sp.Rational(1,4))

def primitive(co):
    g = gcd(*co)
    return tuple(z//g for z in co)

for mu in [(4,3,1),(3,3,2)]:
    A,W,weights,nums = numerators(mu)
    at_one = prod_u_minus_one(weights)
    counts, slope_stats = Counter(), {s:Counter() for s in [(1,3),(1,2),(2,3)]}
    least, mixed_bad, leading_seen = {}, [], set()
    for lam,N in zip(L,nums):
        if not N:
            counts["identically zero targets"] += 1
            continue
        counts["nonzero targets"] += 1
        nb = [sum(c for (a,bb),c in N.items() if bb==b) for b in range(W+1)]
        assert nb[0]>0 and nb==[nb[0]*c for c in at_one]

        def exact(v,h,s,certificate=False):
            terms = [(a,b,c,comb((v-b)*h+s-a+7,7)) for (a,b),c in sorted(N.items())
                     if (v-b)*h+s-a>=0]
            val = sum(c*z for a,b,c,z in terms)
            if val<0 or certificate:
                print("BINOMIAL CERTIFICATE",mu,lam,"h,d",h,v*h+s,"value",val,terms,flush=True)
            return val

        moments = [[0]*8 for _ in range(W+1)]
        for (a,b),c in N.items():
            for i,z in enumerate(rising(a)):
                moments[b][i] += c*z

        for v in range(W+1):
            # E[i][k] = [h^i theta^k] 7! P(h,theta*h).
            E = [[comb(i,k)*sum(moments[b][i]*(v-b)**(i-k) for b in range(v+1))
                  for k in range(i+1)] for i in range(8)]
            if v==W:
                assert not any(any(row) for row in E)
                continue
            lead = primitive(E[7])
            leading_seen.add(lead)
            roots,sgn = leading_roots(lead)
            assert not roots and sgn==1,(mu,lam,v,lead,roots,sgn)
            counts["positive leading pieces"] += 1

            for (r,m),st in slope_stats.items():
                j0 = A//r+1
                co = [sum(z*r**k*m**(i-k) for k,z in enumerate(row)) for i,row in enumerate(E)]
                def ray(j):
                    val,rem = divmod(sum(z*j**i for i,z in enumerate(co)),factorial(7))
                    assert rem==0
                    return val
                base = ray(j0)
                assert base==exact(v,m*j0,r*j0)
                roots = full_roots(primitive(co),j0)
                candidates = {j0}
                for (lo,hi),mult in roots:
                    candidates.update(range(max(j0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
                for j in sorted(candidates):
                    if ray(j)<0:
                        exact(v,m*j,r*j,True)
                        raise RuntimeError("negative admissible ray coefficient")
                ds = differences([ray(j0+t) for t in range(8)])
                st["rays"] += 1
                st["real roots at/after start, distinct per ray"] += len(roots)
                st["all forward differences nonnegative"] += int(min(ds)>=0)
                st["zero at start"] += int(base==0)
                if (r,m) not in least or base<least[r,m][0]:
                    least[r,m] = (base,lam,v,j0)
                if lam==(3,2,2,1) and v==2 and (r,m)==(1,2):
                    print("SAMPLE",mu,lam,"h,d",m*j0,(v*m+r)*j0,
                          "Newton coefficients in j-j0",ds,flush=True)

            # Same interior-ray hypothesis, testing all integer gap slopes together.
            # s=A+1+i, h=s+1+j. Total degree <=7 gives 36 mixed differences.
            grid = {(i,j):exact(v,A+2+i+j,A+1+i) for i in range(8) for j in range(8-i)}
            dif = [sum((-1)**(i-k+j-l)*comb(i,k)*comb(j,l)*grid[k,l]
                       for k in range(i+1) for l in range(j+1))
                   for i in range(8) for j in range(8-i)]
            counts["mixed differences"] += len(dif)
            counts["negative mixed differences"] += sum(z<0 for z in dif)
            counts["zero mixed differences"] += dif.count(0)
            if min(dif)<0:
                mixed_bad.append((lam,v,min(dif)))

        # Small j where the gap polynomial is inapplicable: use actual truncation.
        for (r,m),st in slope_stats.items():
            for j in range(1,A//r+1):
                h,s = m*j,r*j
                for v in range((W*h+A-8-s)//h+1):
                    val = exact(v,h,s)
                    st["pre-gap coefficients through degree bound"] += 1
                    st["pre-gap zeros"] += int(val==0)
                    assert val>=0
    print("SHAPE",mu,"A,W",A,W,dict(counts),"distinct primitive leading pieces",len(leading_seen))
    for slope,st in slope_stats.items():
        print("SLOPE",slope,dict(st),"least start (value,lambda,v,j0)",least[slope])
    print("mixed-difference failures (not necessarily witnesses)",mixed_bad[:6],flush=True)
```
