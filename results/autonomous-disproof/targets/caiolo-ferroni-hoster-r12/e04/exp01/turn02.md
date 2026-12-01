```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb, factorial, sqrt, isfinite
from time import monotonic
import numpy as np

# Extend the same test from four multiplicities to every integer m >= 1.
# Only lower-flat counts depend on m; each is a linear combination of
# binom(m * points(h), k), k <= r-1. Thus every gamma coefficient has
# degree <= r-1 in m, including after the upper-flat recurrence.
@cache
def gb(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k in (0,n):
        return 1
    return gb(q,n-1,k-1) + q**k * gb(q,n-1,k)

def size(s,m,l):
    return m*((s**l-1)//(s-1))

@cache
def spanning(s,m,l,k):
    if k < l or k > size(s,m,l):
        return 0
    return comb(size(s,m,l),k) - sum(
        gb(s,l,h)*spanning(s,m,h,k) for h in range(l))

@cache
def admissible(s,m,l,k,jmin):
    if not jmin:
        return comb(size(s,m,l),k)
    return sum(gb(s,l,j)*spanning(s,m,j,k)
               for j in range(jmin,min(l,k)+1))

def axpy(dst,c,src):
    for i,x in enumerate(src):
        dst[i] += c*x

def finish(n,rows,chow):
    out = [0]*(n+2)
    for h,row in enumerate(rows):
        gap = n-h
        length = gap+1-int(chow)
        sign = 1 if gap%2 else -1
        for t,z in enumerate(row):
            out[t] += sign*z
            out[t+length] -= sign*z
    for i in range(1,n+1):
        out[i] += out[i-1]
    return tuple(out[:n+1-int(chow)])

@cache
def lower(q,i,k):
    n = i+k
    if not n:
        return (1,)
    rows = [[0]*(h+1) for h in range(n)]
    for p in range(i+1):
        for u in range(k+1):
            if p+u<n:
                axpy(rows[p+u],gb(q,i,p)*comb(k,u),lower(q,p,u))
    return finish(n,rows,False)

def gammas(a,q,s,m):
    upper = []
    for l in range(21-a):
        n = a+l
        rows = [[0]*(h+1) for h in range(n)]
        for i in range(a):
            for k in range(min(n-i-1,size(s,m,l))+1):
                c = gb(q,a,i)*admissible(s,m,l,k,max(0,i+k-a+1))
                if c:
                    axpy(rows[i+k],c,lower(q,i,k))
        for j,F in enumerate(upper):
            axpy(rows[a+j],gb(s,l,j),F)
        upper.append(finish(n,rows,False))
        if l>=2 and n>=9:
            H = finish(n,rows,True)
            assert H==H[::-1]
            G = []
            for t in range((n-1)//2+1):
                G.append(H[t]-sum(v*comb(n-1-2*j,t-j) for j,v in enumerate(G)))
            yield l,tuple(G)

def differences(table):
    ds = []
    while table:
        ds.append(table[0])
        table = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(table,table[1:])]
    return ds

def evaluate(ds,m):
    g = [0]*len(ds[0])
    for i,p in enumerate(ds):
        axpy(g,comb(m-1,i),p)
    return tuple(g)

@cache
def control_transform(D):
    # v=m-1, u=v/(1+v). Standard Bernstein controls of
    # (1-u)^D G(1/(1-u)), up to a common positive integer.
    T = [[0]*(D+1) for _ in range(D+1)]
    falling = [1]
    for i in range(D+1):
        for k,z in enumerate(falling):
            T[k][i] = z*(factorial(D)//factorial(i))*factorial(k)*factorial(D-k)
        falling = [x-i*y for x,y in zip([0]+falling,falling+[0])]
    return T

def controls(ds):
    out = []
    for row in control_transform(len(ds)-1):
        g = [0]*len(ds[0])
        for c,p in zip(row,ds):
            if c:
                axpy(g,c,p)
        out.append(tuple(g))
    return out

def bisect(ctrl):
    # Integer de Casteljau subdivision; common scale 2^D on both children.
    D = len(ctrl)-1
    left,right = [],[]
    for k in range(D+1):
        left.append(tuple(z<<(D-k) for z in ctrl[0]))
        right.append(tuple(z<<(D-k) for z in ctrl[-1]))
        ctrl = [tuple(x+y for x,y in zip(a,b)) for a,b in zip(ctrl,ctrl[1:])]
    return left,right[::-1]

def approximate_roots(g):
    scale = max(map(abs,g))
    rr = np.roots([c/scale for c in reversed(g)])
    if any(not isfinite(z.real) or z.real>=0 or abs(z.imag)>1e-8*abs(z.real) for z in rr):
        return None
    return sorted(z.real for z in rr)

def certificate(ctrl):
    # Floats propose separators only. Every acceptance is by strict integer signs.
    d = len(ctrl[0])-1
    if any(g[0]<=0 or g[-1]<=0 for g in ctrl):
        return None
    a = approximate_roots(ctrl[0])
    b = approximate_roots(ctrl[-1]) if len(ctrl)>1 else a
    if a is None or b is None:
        return None
    sep = []
    for i in range(d-1):
        lo,hi = max(a[i],b[i]),min(a[i+1],b[i+1])
        if lo>=hi:
            return None
        z = -sqrt(lo*hi)
        p,q = float(z).as_integer_ratio()
        sign = (-1)**(d-i-1)
        w = [sign*p**j*q**(d-j) for j in range(d+1)]
        if any(sum(x*y for x,y in zip(g,w))<=0 for g in ctrl):
            return None
        sep.append((p,q))
    return sep

def exact_sturm(G):
    from sympy import Poly, symbols, oo
    x = symbols("x")
    f = Poly.from_list(list(reversed(G)),x).sqf_part()
    return int(f.degree()),int(f.count_roots(-oo,0)),int(f.count_roots(-oo,oo))

def check_family(params,ds):
    stack = [(controls(ds),0,0)]
    nodes = leaves = singletons = skipped = depth = 0
    while stack:
        ctrl,h,j = stack.pop()
        nodes += 1
        depth = max(depth,h)
        if certificate(ctrl) is not None:
            leaves += 1
            continue
        den = 1<<h
        L = (den+(den-j)-1)//(den-j)
        U = den//(den-j-1) if j+1<den else None
        if h>=18 and U is not None and U-L<=1:
            if L>U:
                skipped += 1
            for m in range(L,U+1):
                G = evaluate(ds,m)
                sf,neg,real = exact_sturm(G)
                if real<sf:
                    n = params[0]+params[1]-1
                    H = tuple(sum(z*comb(n-2*i,k-i) for i,z in enumerate(G)
                                  if 0<=k-i<=n-2*i) for k in range(n+1))
                    print("COUNTEREXAMPLE (a,b,q,s,m)",params+(m,),
                          "H ascending",H,"G ascending",G,
                          "square-free degree, negative and real counts",(sf,neg,real),flush=True)
                    raise SystemExit
                assert neg==sf==len(G)-1
                singletons += 1
            continue
        if h>=100 or nodes>1000:
            return None,(h,j,L,U)
        left,right = bisect(ctrl)
        stack.extend([(right,h+1,2*j+1),(left,h+1,2*j)])
    return (nodes,leaves,singletons,skipped,depth),None

def main():
    start = monotonic()
    certified = Counter()
    continuous = Counter()
    leaf_hist = Counter()
    unresolved = []
    maxdepth = maxnodes = singleton_checks = 0
    largest = None
    for a in range(2,19):
        for q,s in product((2,3,8,32),repeat=2):
            samples = [dict(gammas(a,q,s,m)) for m in range(1,21)]
            holdout = dict(gammas(a,q,s,64))
            for b,G64 in holdout.items():
                params = (a,b,q,s)
                r = a+b
                ds = differences([row[b] for row in samples[:r]])
                assert evaluate(ds,64)==G64
                if params==(5,4,2,3):
                    assert ds[0]==(2336591205,512929702227,7433560581963,
                                   15123704626398,2558568114957)
                result,bad = check_family(params,ds)
                if result is None:
                    unresolved.append((params,bad))
                    if len(unresolved)<=5:
                        print("unresolved",params,bad,flush=True)
                    continue
                nodes,leaves,single,skip,h = result
                certified[r] += 1
                continuous[r] += int(not single and not skip)
                singleton_checks += single
                leaf_hist[leaves] += 1
                if nodes>maxnodes:
                    maxnodes,largest = nodes,params
                maxdepth = max(maxdepth,h)
        print("through a",a,"all-m families",sum(certified.values()),
              "continuous",sum(continuous.values()),"unresolved",len(unresolved),
              "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>250:
            break
    print("certified by rank",sorted(certified.items()))
    print("continuous by rank",sorted(continuous.items()))
    print("Bernstein leaf histogram",sorted(leaf_hist.items()),"maxdepth",maxdepth,
          "most nodes",maxnodes,largest,"singleton Sturm checks",singleton_checks)
    print("unresolved",len(unresolved),unresolved[:5])

main()
```
