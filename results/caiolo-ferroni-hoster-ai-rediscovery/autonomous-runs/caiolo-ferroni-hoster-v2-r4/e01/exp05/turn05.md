```python
from functools import cache
from fractions import Fraction
from math import comb
from operator import mul
from time import monotonic
import signal
import sys
import sympy as sp

sys.set_int_max_str_digits(0)
z = sp.Symbol("z")

@cache
def geom(j):
    return tuple((-1)**k * comb(j-k,k) for k in range(j//2+1))

def gauss(n,t):
    g = [[1]]
    pw = [t**i for i in range(n)]
    for a in range(1,n+1):
        p = g[-1]
        g.append([1]+[p[i-1]+pw[i]*p[i] for i in range(1,a)]+[1])
    return g

def diagonal(n,q,s,cut=2,bound=False):
    # Upper-flat recurrence for (F*)^{-1} H* = (zeta^rev)^sgn.
    # H[a,b] depends only on the two residual dimensions and the truncation.
    G,J = gauss(n,q),gauss(n,s)
    H = {}
    for a in range(n+1):
        for b in range((a if q==s else n)+1):
            d = a+b-cut
            if d <= 0:
                continue
            v = [abs(c) if bound else (-1)**(d+1)*c for c in geom(d-1)]
            for l in range(1,d):
                tail = [0]*((d-l-1)//2+1)
                for i in range(max(0,l-b),min(a,l)+1):
                    j = l-i
                    w = G[a][i]*J[b][j]
                    for k,c in enumerate(H[a-i,b-j]):
                        tail[k] += w*c
                for m,c in enumerate(geom(l)):
                    w = abs(c) if bound else (-1)**(l+1)*c
                    for k,t in enumerate(tail):
                        v[k+m] += w*t
            H[a,b] = v
            if q==s:
                H[b,a] = v
    return {i:H[i,i] for i in range(2,n+1)}

mesh = sorted({Fraction(i,32)*Fraction(2)**e for e in range(-22,25) for i in range(32,64)})

@cache
def weights(k):
    return [(u,tuple((-u.numerator)**(k-h)*u.denominator**h for h in range(k+1)))
            for u in mesh]

def probes(rows):
    # Each row is a coefficient vector in the nonnegative parameter.
    origin = rows[0]
    k = len(origin)-1
    if min(origin[0],origin[-1])<=0 or any(min(g[0],g[-1])<0 for g in rows):
        return None
    bands = []
    for u,w in weights(k):
        val = sum(map(mul,origin,w))
        if val:
            sig = 1 if val>0 else -1
            if not bands or bands[-1][0]!=sig:
                bands.append((sig,[]))
            bands[-1][1].append((u,w))
    if len(bands)!=k+1 or bands[0][0]!=1 or bands[-1][0]!=(-1)**k:
        return None
    chosen = []
    for sig,pts in bands[1:-1]:
        for u,w in sorted(pts,key=lambda p:(p[0].denominator,p[0].numerator)):
            if all(sig*sum(map(mul,g,w))>=0 for g in reversed(rows[1:])):
                chosen.append(str(u))
                break
        else:
            return None
    return chosen

def numeric(g,n,q,s,r):
    if probes([g]) is not None:
        return
    f = sp.Poly.from_list(g,z)
    roots = f.intervals()
    if sum(m for (a,b),m in roots if b<=0)!=f.degree():
        h = sum(c*z**k*(1+z)**(r-1-2*k) for k,c in enumerate(g))
        print("EXCEPTION n,r,q,s",n,r,q,s,"gamma reversed descending",g,
              "H ascending",sp.Poly(h,z).all_coeffs()[::-1],
              "isolated real roots",roots,"gamma discriminant",f.discriminant(),flush=True)
        raise SystemExit

def shifted(rows,h):
    if h==0:
        return rows
    # Polynomial Taylor shift by h; rows are in increasing parameter degree.
    a = [list(g) for g in rows]
    for j in range(len(a)-1):
        for i in range(len(a)-2,j-1,-1):
            a[i] = [v+h*w for v,w in zip(a[i],a[i+1])]
    return a

def evalrows(rows,h):
    a = [0]*len(rows[0])
    for g in reversed(rows):
        a = [h*v+w for v,w in zip(a,g)]
    return a

def slice_test(n,m):
    # m=0: s=2; otherwise s=q^m. Extract coefficients in q-2.
    sfun = (lambda q:2) if m==0 else (lambda q:q**m)
    bounds = diagonal(n,3,sfun(3),bound=True)
    width = ((2*max(bounds[n])+1).bit_length()+7)//8
    B = 1 << (8*width)
    packed = diagonal(n,2+B,sfun(2+B))
    direct = diagonal(n,5,sfun(5))
    for j in range(12,n+1):
        slots = (1+m)*comb(j,2)+1
        cols = []
        for v,lim in zip(packed[j],bounds[j]):
            sg = 1 if v>=0 else -1
            data = abs(v).to_bytes(width*slots,"little")
            a,carry = [],0
            for pos in range(0,len(data),width):
                u = int.from_bytes(data[pos:pos+width],"little")+carry
                carry = int(2*u>B)
                a.append(sg*(u-B*carry))
            assert carry==0 and sum(map(abs,a))<=lim
            cols.append(a)
        rows = list(zip(*cols))
        while not any(rows[-1]):
            rows.pop()
        assert evalrows(rows,3)==direct[j]
        for K in (2,3,4,6,8,12,16,24,32,64):
            pts = probes(shifted(rows,K-2))
            if pts is not None:
                for q in range(2,K):
                    numeric(evalrows(rows,q-2),j,q,sfun(q),2*j-2)
                print("ALL integer q>=2: n,r,slice",j,2*j-2,
                      ("s=2" if m==0 else f"s=q^{m}"),
                      "gamma degree",len(rows[0])-1,"continuous tail q>=",K,
                      "interior probes (-t)" if j==n else "",
                      pts if j==n else "",flush=True)
                break
        else:
            print("slice unresolved",j,m,flush=True)

def timeout(*args):
    raise TimeoutError

signal.signal(signal.SIGALRM,timeout)
signal.alarm(275)
start = monotonic()
try:
    assert diagonal(4,2,2)[4]==[12096,188728,226169]
    assert diagonal(4,2,2,cut=1)[4]==[11264,325648,901448,181606]
    for q,s,N in [(2,2,32),(2,3,30),(2,16,27),(3,81,25),(8,64,24),
                  (2,2**32,18),(16,16,28)]:
        for cut in (2,1):
            gs = diagonal(N,q,s,cut)
            for n in range(4,N+1):
                numeric(gs[n],n,q,s,2*n-cut)
        print("all negative real: q,s",q,s,"both ranks 2n-1 and 2n-2, every n=4..",N,
              flush=True)
    for n,m in [(16,0),(14,1),(14,2),(13,3),(20,0),(17,1),(16,2)]:
        slice_test(n,m)
        print("elapsed seconds",int(monotonic()-start),flush=True)
except TimeoutError:
    print("Time budget reached; use only the completed certifications above.",flush=True)
finally:
    signal.alarm(0)
```
