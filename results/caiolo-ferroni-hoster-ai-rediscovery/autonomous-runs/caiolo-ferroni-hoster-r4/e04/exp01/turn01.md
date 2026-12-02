```python
from math import comb, gcd
from functools import reduce, lru_cache
from fractions import Fraction
from random import Random
import numpy as np
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def add_box(out, p, width, scale):
    for i, a in enumerate(p):
        for j in range(width):
            out[i+j] += scale*a

# Proposition 4.6, grouped by the isomorphism type of the lower interval.
def augmented(rank, terms):
    out = [0]*(rank+1)
    for k, multiplicity, p in terms:
        add_box(out, p, rank-k+1, (-1)**(rank-k+1)*multiplicity)
    return tuple(out)

@lru_cache(None)
def boolean(k):
    if not k:
        return (1,)
    return augmented(k, [(i, C(k,i), boolean(i)) for i in range(k)])

@lru_cache(None)
def circuit(c, j):
    # U_{c-1,c} direct sum j coloops.
    k = c-1+j
    terms = [(i+h, C(c,i)*C(j,h), boolean(i+h))
             for i in range(c-1) for h in range(j+1)]
    terms += [(c-1+h, C(j,h), circuit(c,h)) for h in range(j)]
    return augmented(k, terms)

def model(r):
    d = (r-1)//2
    def contribution(k, p):
        # Combining 4.6 and 4.7 cancels the top power in [r-k+1]_x.
        h = [0]*r
        add_box(h, p, r-k, (-1)**(r-k+1))
        g = []
        for i in range(d+1):
            g.append(h[i]-sum(g[j]*C(r-1-2*j,i-j) for j in range(i)))
        return tuple(g)
    b = [contribution(k,boolean(k)) for k in range(r)] + [(0,)*(d+1)]
    corrections = {}
    for c in range(2,r+1):
        corrections[c] = []
        for j in range(r-c+1):
            k = c-1+j
            a = contribution(k,circuit(c,j))
            corrections[c].append(tuple(a[i]-c*b[k][i]-b[k+1][i]
                                        for i in range(d+1)))
    def data(n):
        base = tuple(sum(C(n,k)*b[k][i] for k in range(r)) for i in range(d+1))
        delta = {c: tuple(sum(C(n-c,j)*v[i] for j,v in enumerate(rows))
                          for i in range(d+1)) for c,rows in corrections.items()}
        return base,delta
    return lru_cache(None)(data)

def vertices(r,n,data):
    # Every (r-1)-set contains C or contains exactly c-1 elements of C
    # for AT MOST one exceptional circuit: otherwise |C union D| <= r+1.
    # The packing inequality gives a simplex containing EVERY valid histogram.
    base,delta = data(n)
    out = [base]
    for c in range(2,r+1):
        w = C(n-c,r-1-c)+c*C(n-c,r-c)
        out.append(tuple(w*a+C(n,r-1)*b for a,b in zip(base,delta[c])))
    return out

def approx_roots(p):
    z = np.roots(np.array(p[::-1],dtype=float)/float(max(map(abs,p))))
    if max((abs(a.imag) for a in z),default=0)>1e-8 or any(a.real>=0 for a in z):
        return None
    return sorted(a.real for a in z)

def eval_num(p, q):
    a,b=q.numerator,q.denominator
    v=0
    for i,k in enumerate(reversed(p)):
        v=v*a+k*b**i
    return v

def separators(polys):
    # Floating point only proposes test locations. All acceptance is integral.
    polys = [p for p in polys if any(p)]
    d=len(polys[0])-1
    if any(p[0]<=0 or p[-1]<=0 for p in polys):
        return None
    bounds=[[-float('inf'),0.] for _ in range(d-1)]
    for p in polys:
        roots=approx_roots(p)
        if roots is None or len(roots)!=d:
            return None
        for j in range(d-1):
            bounds[j][0]=max(bounds[j][0],roots[j])
            bounds[j][1]=min(bounds[j][1],roots[j+1])
            if bounds[j][0]>=bounds[j][1]:
                return None
    qs=[]
    for j,(lo,hi) in enumerate(bounds):
        mid=Fraction((lo+hi)/2)
        for limit in (1,2,4,8,16,32,64,128,256,1024,65536,10**9):
            q=mid.limit_denominator(limit)
            if lo<q<hi and all((-1)**(d-1-j)*eval_num(p,q)>0 for p in polys):
                qs.append(q)
                break
        else:
            return None
    return qs

def tail(r,start,data):
    # W_c G0 + binom(n,r-1) Delta_c has n-degree <= 2r-1-c.
    # Exact Newton expansion at start; every binom(n-start,i) is nonnegative.
    values=[vertices(r,n,data) for n in range(start,start+2*r)]
    coeffs=[]
    for idx in range(r):
        degree=r-1 if idx==0 else 2*r-1-(idx+1)
        rows=[v[idx] for v in values[:degree+2]]
        for order in range(degree+1):
            coeffs.append(rows[0])
            rows=[tuple(b-a for a,b in zip(v,w)) for v,w in zip(rows,rows[1:])]
        assert not any(rows[0])
    return separators(coeffs),sum(any(p) for p in coeffs)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g=reduce(gcd,a,0)
    return [v//g for v in a]

def sturm(p):
    def chain(p):
        a=primitive(list(p))
        b=primitive([i*a[i] for i in range(1,len(a))])
        seq=[a]
        while b:
            seq.append(b)
            while a and len(a)>=len(b):
                k=len(a)-len(b)
                s=a[-1]*(1 if b[-1]>0 else -1)
                a=[abs(b[-1])*x for x in a]
                for i,y in enumerate(b):
                    a[i+k]-=s*y
                a=primitive(a)
            a,b=b,[-v for v in a]
        return seq
    seq=chain(p)
    if len(seq[-1])>1:
        t=sp.Symbol("t")
        sq=sp.Poly.from_list(list(reversed(p)),gens=t).sqf_part()
        seq=chain(list(map(int,reversed(sq.all_coeffs()))))
    def var(s):
        s=[k>0 for k in s if k]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(seq[0])-1,var([q[-1]*(-1)**(len(q)-1) for q in seq]),var([q[0] for q in seq])

def mixed(r,n,rng):
    # Include rank-two paving hyperplanes via partitions and greedy packings
    # at other coranks. Return actual circuits, not only packing-feasible counts.
    ans=[]
    if n==r+2:
        pts=list(range(n))
        rng.shuffle(pts)
        while len(pts)>=2:
            h=rng.randint(2,min(len(pts),max(3,n//2)))
            block=pts[:h]
            del pts[:h]
            ans.append(((1<<n)-1)^sum(1<<i for i in block))
    else:
        for i in range(100):
            c=rng.randint(2,r) if i==0 else rng.randint(max(2,(r+1)//2),r)
            a=sum(1<<v for v in rng.sample(range(n),c))
            if all((a|b).bit_count()>=r+2 for b in ans):
                ans.append(a)
    return ans

assert model(3)(4)[0]==(3,5)
rng=Random(730031)
for r in range(9,17):
    data=model(r)
    for n in (r+2,2*r,5*r):
        base,ds=data(n)
        assert tuple(a+b for a,b in zip(base,ds[2]))==data(n-1)[0]
    seen=set()
    screened=[]
    for n in sorted({r+2,r+3,r+5,2*r,3*r,5*r}):
        base,ds=data(n)
        for it in range(75):
            cs=mixed(r,n,rng)
            sizes=tuple(sorted(c.bit_count() for c in cs))
            if len(set(sizes))<2 or (n,sizes) in seen:
                continue
            seen.add((n,sizes))
            p=tuple(a+sum(ds[c][i] for c in sizes) for i,a in enumerate(base))
            roots=approx_roots(p)
            gap=-1 if roots is None else min(abs(roots[j]/roots[j+1])-1
                                              for j in range(len(roots)-1))
            screened.append((gap,n,sizes,tuple(cs),p))
    screened.sort()
    exact=sorted(screened[:30]+screened[30::20])
    tally={}
    for gap,n,sizes,cs,p in exact:
        sig=sturm(p)
        tally[sig]=tally.get(sig,0)+1
        if sig[1]-sig[2]!=sig[0]:
            print("REBUILD",r,n,[hex(c) for c in cs],p,sig,flush=True)
    print("MIXED",r,len(seen),tally,"closest:",
          (screened[0][1],{c:screened[0][2].count(c) for c in sorted(set(screened[0][2]))}),
          "G:",screened[0][-1],flush=True)

    for start in (r+2,2*r,4*r,8*r,16*r):
        qs,count=tail(r,start,data)
        if qs is not None:
            prefix_bad=[]
            prefix_cert={}
            for n in range(r+2,start):
                sep=separators(vertices(r,n,data))
                if sep is None:
                    prefix_bad.append(n)
                else:
                    prefix_cert.setdefault(tuple(map(str,sep)),[]).append(n)
            print("ALL-HISTOGRAM TAIL",r,start,count,tuple(map(str,qs)),
                  "prefix gaps",prefix_bad,
                  "prefix certificates",[(min(ns),max(ns),len(ns),q) for q,ns in prefix_cert.items()],
                  flush=True)
            break
    else:
        print("NO TAIL CERTIFICATE",r,"pointwise simplex separators:",
              [(n,None if (q:=separators(vertices(r,n,data))) is None else tuple(map(str,q)))
               for n in (r+2,2*r,4*r,16*r,100*r)],flush=True)
```
