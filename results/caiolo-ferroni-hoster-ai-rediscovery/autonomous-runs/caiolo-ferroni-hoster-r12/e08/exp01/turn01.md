```python
from math import comb
from functools import lru_cache
from fractions import Fraction
import numpy as np

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def spread(dst, f, length, scale):
    # Add scale * f * (1+x+...+x^(length-1)).
    for i, a in enumerate(f):
        for j in range(i, i + length):
            dst[j] += scale * a

@lru_cache(None)
def boolean(j):
    # Bottom row of A^{-1} on a Boolean interval.
    if j == 0:
        return (1,)
    f = [0] * (j + 1)
    for i in range(j):
        spread(f, boolean(i), j-i+1, (-1)**(j-i+1) * C(j,i))
    return tuple(f)

@lru_cache(None)
def saturated(k, s, b):
    # Bottom row of A^{-1} on L(U_{k,s}) x B_b.
    f = [0] * (k+b+1)
    for j in range(b+1):
        for i in range(k):
            gap = k+b-i-j
            spread(f, boolean(i+j), gap+1, (-1)**(gap+1)*C(b,j)*C(s,i))
        if j < b:
            spread(f, saturated(k,s,j), b-j+1, (-1)**(b-j+1)*C(b,j))
    return tuple(f)

def term(r, j, f):
    # Combining the top-flat term in A^{-1}Z with the lower terms
    # gives multiplier (-1)^(r-j+1) * [r-j]_x at each proper flat.
    h = [0]*r
    spread(h, f, r-j, (-1)**(r-j+1))
    assert h == h[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(a*C(r-1-2*t,i-t) for t,a in enumerate(g)))
    return tuple(g)

@lru_cache(None)
def basic(r,j):
    return term(r,j,boolean(j))

@lru_cache(None)
def correction_rows(r,k,s):
    rows = []
    for b in range(r-k):
        g = list(term(r,k+b,saturated(k,s,b)))
        for i in range(k,min(s,r-1-b)+1):
            for t,a in enumerate(basic(r,i+b)):
                g[t] -= C(s,i)*a
        rows.append(g)
    return rows

def uniform(r,n):
    return tuple(sum(C(n,j)*basic(r,j)[i] for j in range(r))
                 for i in range((r-1)//2+1))

def correction(r,n,k,s):
    rows = correction_rows(r,k,s)
    return tuple(sum(C(n-s,b)*row[i] for b,row in enumerate(rows))
                 for i in range(len(rows[0])))

def ev(g,z):
    a,b = z.numerator,z.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))

def signs(g,sep):
    return [g[0]] + [(-1)**i*ev(g,z) for i,z in enumerate(sep,1)] + [g[-1]]

def separators(polys):
    bad = sum(g[0] <= 0 or g[-1] <= 0 for g in polys)
    if bad:
        return None, ("nonpositive endpoint",bad)
    roots = []
    for g in polys:
        # Floating point only proposes test locations; verdicts use integer signs.
        z = np.roots([c/max(map(abs,g)) for c in g[::-1]])
        if np.max(abs(z.imag)) > 1e-8 or np.max(z.real) >= 0:
            return None, ("no numerical proposal",)
        roots.append(sorted(-z.real))
    sep = []
    for a,b in zip(list(zip(*roots))[:-1], list(zip(*roots))[1:]):
        lo,hi = max(a),min(b)
        if lo >= hi:
            return None, ("no shared numerical gap",len(sep)+1)
        for den in [1,2,4,8,16,32,64,128,256,1024,65536,2**30,2**48]:
            num = int(lo*den)+1
            if num < hi*den:
                sep.append(Fraction(-num,den))
                break
        else:
            return None, ("no rational proposal",)
    if all(min(signs(g,sep)) > 0 for g in polys):
        return sep, ("certified",)
    return None, ("proposal failed exact check",)

assert uniform(3,4) == (3,5)
assert saturated(4,4,3) == boolean(7)
for r in (9,11,13):
    summaries = {}
    pairtotal = pairmiss = 0
    worstpair = None
    for n in sorted(set(range(r+2,3*r+1)) | {48,64}):
        g0 = uniform(r,n)
        types = [(k,s) for k in range(1,r) for s in range(k+1,n-r+k)]
        delta = {v:correction(r,n,*v) for v in types}
        status = []
        sample = []
        for m,shift in ((r,1),(r-1,0),(r+1,1)):
            # An m-set cannot meet two caps in >= k_i+shift elements:
            # 2*shift-m > -r. Thus each of the three budgets is valid.
            pol = [g0]
            for k,s in types:
                v = sum(C(s,j)*C(n-s,m-j) for j in range(k+shift,min(s,m)+1))
                assert v > 0
                pol.append(tuple(v*a+C(n,m)*b for a,b in zip(g0,delta[k,s])))
            sep,why = separators(pol)
            status.append(why[0])
            sample.append((m,why, None if sep is None else list(map(str,sep))))
        summaries.setdefault(tuple(status), []).append(n)
        if n == 2*r:
            print("CONTROL DETAIL r,n",r,n,sample,flush=True)

        # Exhaust distinct-capacity pairs at representative n. Choose the sets
        # at opposite ends of [n], which realizes the minimum intersection.
        if n in (r+2,2*r,3*r,64):
            sep,_ = separators([g0])
            base = signs(g0,sep)
            vals = {v:signs(delta[v],sep) for v in types}
            for ix,(k,s) in enumerate(types):
                for l,t in types[ix+1:]:
                    if k == l or max(0,s+t-n) > k+l-r:
                        continue
                    pairtotal += 1
                    h = [a+b+c for a,b,c in zip(base,vals[k,s],vals[l,t])]
                    if min(h) <= 0:
                        pairmiss += 1
                        if worstpair is None:
                            worstpair = (n,(k,s),(l,t),h)
            if n == 2*r:
                k,l = r//2,r-r//2
                s,t = k+2,l+2
                g = tuple(a+b+c for a,b,c in zip(g0,delta[k,s],delta[l,t]))
                print("DISJOINT PAIR",r,n,(k,s),(l,t),"gamma",g,
                      "separators",list(map(str,sep)),"signed evaluations",signs(g,sep))
    print("RANK",r,"control statuses in order r,r-1,r+1:",summaries,
          "compatible distinct-type pairs",pairtotal,"uniform-separator misses",pairmiss,
          "first miss",worstpair,flush=True)
```
