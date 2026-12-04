```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd
from time import monotonic
import numpy as np
from sympy import integer_nthroot

M = ((3,-2,1), (1,3,-2), (-2,1,3))  # columns
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]
def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0])
def cof(B):
    a,b,c = B
    return cross(b,c),cross(c,a),cross(a,b)
def norm(x):
    return sum(map(abs,x))
def sub(x,k,y):
    return (x[0]-k*y[0],x[1]-k*y[1],x[2]-k*y[2])
def nearest(n,d):
    return (2*n+d)//(2*d)

def reduce3(B):
    a,b,c = B
    while True:
        aa = dot(a,a)
        b = sub(b,nearest(dot(a,b),aa),a)
        if 4*dot(b,b) < 3*aa:
            a,b = b,a
            continue
        t = cross(a,b)
        tt = dot(t,t)
        c = sub(c,nearest(aa*dot(c,b)-dot(a,b)*dot(c,a),tt),b)
        c = sub(c,nearest(dot(c,a),aa),a)
        t2 = cross(a,c)
        if 4*dot(t2,t2) >= 3*tt:
            return a,b,c
        b,c = c,b

def box(B):
    C = cof(B)
    D = abs(dot(B[0],C[0]))
    w = min(B,key=norm)
    U = best = norm(w)
    # The initial witness handles norm U; only strict improvements matter.
    h = tuple((U-1)*max(map(abs,t))//D for t in C)
    (a,b,c),(d,e,f),(g,j,k) = B
    for x in range(h[0]+1):
        for y in range(-h[1] if x else 0,h[1]+1):
            p,q,r = x*a+y*d,x*b+y*e,x*c+y*f
            for z in range(-h[2] if x or y else 1,h[2]+1):
                X,Y,Z = p+z*g,q+z*j,r+z*k
                n = abs(X)+abs(Y)+abs(Z)
                if n < best:
                    best,w = n,(X,Y,Z)
    return best,(B,U,h,w)

def sieve_lines(N,cut):
    # Exclude precisely characters killing any nonzero M(a,b,c) of norm <cut.
    H = (cut-1)*max(max(map(abs,t)) for t in cof(M))//38
    row_ok = np.ones(N,dtype=bool)
    lines = defaultdict(set)
    for c in range(H+1):
        for a,b in product(range(-H,H+1),repeat=2):
            if c==0 and (b,a)<=(0,0):
                continue
            if abs(3*a+b-2*c)+abs(-2*a+3*b+c)+abs(a-2*b+3*c)>=cut:
                continue
            if c==0:
                h = gcd(b,N)
                if a%h==0:
                    t = N//h
                    r = (-a//h*pow(b//h,-1,t))%t if t>1 else 0
                    row_ok[r::t] = False
                continue
            g = gcd(c,N)
            h = gcd(b,g)
            if a%h:
                continue
            # Solvable iff u=r (mod s); then v=m*((u-r)/s)+d (mod L).
            s,L = g//h,N//g
            r = (-(a//h)*pow(b//h,-1,s))%s if s>1 else 0
            inv = pow(c//g,-1,L) if L>1 else 0
            m = (-(b//h)*inv)%L
            d = (-((a+b*r)//g)*inv)%L
            lines[s,r,L].add((m,d))
    period = max((s for s,r,L in lines),default=1)
    groups = [[] for _ in range(period)]
    for (s,r,L),pairs in lines.items():
        m,d = np.asarray(list(pairs),dtype=np.int32).T.copy()
        for i in range(r,period,s):
            groups[i].append((s,L,m,d))
    return row_ok,groups

def scan(N,seed):
    start = monotonic()
    D = 38*N
    bmax = int(integer_nthroot(108*D*D//19,3)[0])
    # All primal norms are even. Below cut, even the packing upper bound
    # on the scaled dual cannot match the requested seed.
    den = 2*seed.denominator*bmax
    cut = 2*((seed.numerator*D+den-1)//den)
    row_ok,groups = sieve_lines(N,cut)
    inv = {i:pow(i,-1,N) for i in range(1,N,2)}
    hist = Counter()
    best = checked = survivors = 0
    record = None
    for u in range(N):
        if u and u%(max(1,N//4))==0:
            print("prefix",N,u,"orbits",checked,"best numerator",best,
                  "seconds",round(monotonic()-start,1),flush=True)
        if not row_ok[u]:
            continue
        live = np.ones(N,dtype=bool)
        for s,L,m,d in groups[u%len(groups)]:
            idx = (m*(u//s)+d)&(L-1)
            if L==N:
                live[idx] = False
            else:
                keep = np.ones(L,dtype=bool)
                keep[idx] = False
                live.reshape(-1,L)[:] &= keep
        vs = np.flatnonzero(live)
        survivors += len(vs)
        for vi in vs:
            v = int(vi)
            if u&1 and (v*inv[u]%N,inv[u]) < (u,v):
                continue
            if v&1 and (inv[v],u*inv[v]%N) < (u,v):
                continue
            A = (tuple(N*x for x in M[0]),sub(M[1],u,M[0]),sub(M[2],v,M[0]))
            R = reduce3(A)
            C = cof(R)
            assert abs(dot(R[0],C[0]))==D
            a,pc = box(R)
            b,dc = box(C)
            assert a>=cut and b<=bmax
            score = a*b
            hist[score] += 1 if (u,v)==(1,1) else 3
            checked += 1
            if score>best:
                best = score
                record = dict(q=(1,u,v),columns=A,F=a,F_cofactor=b,
                              primal_certificate=pc,scaled_dual_certificate=dc)
    print(dict(N=N,kernels=7*N*N//4,seed=str(seed),cut=cut,bmax=bmax,
               first_chart_survivors=survivors,orbits_checked=checked,
               maximum_certified=(best*seed.denominator>=seed.numerator*D),
               best_screened=str(Fraction(best,D)),top=sorted(hist.items(),reverse=True)[:5],
               above_3=sum(n for x,n in hist.items() if x>3*D),at_3=hist[3*D],
               seconds=round(monotonic()-start,1)),flush=True)
    print("best certificate:",record,flush=True)
    return Fraction(best,D)

assert scan(64,Fraction(27,10))==Fraction(11,4)
scan(32768,Fraction(114351,38912))
```
