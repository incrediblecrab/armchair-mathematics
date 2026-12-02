```python
from collections import defaultdict
from functools import cache
from itertools import accumulate, product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

# Direct symbolic computation: q is an indeterminate throughout.
# Generic label counts use the integral basis binom(k,c); no interpolation.
R,Q = ring("q",sp.ZZ)
q = sp.Symbol("q")

@cache
def gb(n,k):
    if not 0 <= k <= n:
        return R.zero
    if k in (0,n):
        return R.one
    return gb(n-1,k-1)+Q**k*gb(n-1,k)

def generic_flags():
    states = [(j,b,c) for j in range(3) for b in range(3)
              for c in range(4-j-b)]
    F = [defaultdict(lambda:R.zero) for _ in range(4)]
    def walk(s,flag,n):
        j,b,c = s
        F[c][flag] += n
        for J,B,C in states:
            if J>=j and B>=b and C>=c and (J,B,C)!=s:
                # Fix the final C labels; the preceding c form a subset.
                walk((J,B,C),flag+((J+B+C,J),),
                     n*gb(2-j,J-j)*gb(2-b,B-b)*comb(C,c))
    walk((0,0,0),(),R.one)
    return F

def graph_flags(d,e):
    generators = [1,2,12 if d else 4,12 if d else 8]
    def masks(atJ):
        M = [R.zero]*16
        for m in reversed(range(16)):
            h = m.bit_count()
            if atJ:
                n = (Q**2+Q+1,Q+1,1)[(m&3).bit_count()]
            elif h==0:
                n = (Q**2+1)*(Q**2+Q+1)
            elif h==1:
                n = 1+Q*(Q+1)**2
            elif h==2:
                n = 2*Q**2+Q+1 if d and m==12 else (Q+1)**2
            elif h==3:
                n = 2*Q+1 if d and m&12==12 else Q+1
            else:
                n = e
            n -= sum((g&m)==m and (not atJ or i>=2) for i,g in enumerate(generators))
            M[m] = R(n)-sum(M[v] for v in range(m+1,16) if v&m==m)
        return M
    total = masks(False)
    at = masks(True) if d else [R.zero]*16
    lines = [(2,Q+1,Q+1,0,1),(0,Q+1,0,0,3)]
    for m in range(16):
        for hit,N in [(0,total[m]-at[m]),(1,at[m])]:
            n = m.bit_count()-hit
            if n>=2 and N:
                lines.append((m&1,n,m&1,(Q-3+d) if m==15 else 0,N))
    F = defaultdict(lambda:R.zero)
    bad = [R.zero]*3
    for j,n,nt,b,N in lines:
        n2 = (0,1,Q+1)[j]
        bad[0] += N*b
        bad[1] += N*b*(n-nt)
        bad[2] += N*b*nt
        for p,a in [((),1),(((1,1),),nt),(((1,0),),n-nt)]:
            for s,c in [((),1),(((3,2),),n2),(((3,1),),Q+1-b-n2)]:
                F[p+((2,j),)+s] += N*a*c
    F[()] = R.one
    F[((3,2),)] = Q+1
    F[((3,1),)] = Q**3+Q**2-bad[0]
    for j,n in enumerate([3*(Q+1)-d,Q+1]):
        k = Q+1 if j else 1
        F[((1,j),)] = n
        F[((1,j),(3,2))] = n*k
        F[((1,j),(3,1))] = n*(Q**2+Q+1-k)-bad[1+j]
    return F

@cache
def weight(i,tail):
    r,j = tail[0]
    D = 9-i-r
    if not D:
        return (R.one,)
    diff = [R.zero]*(D+2)
    for move in range(min(2,len(tail))):
        S,J = tail[move]
        for l in range(6-i):
            h = l+S-r
            if not h:
                continue
            n = gb(5-i,l)*Q**((2-J)*l)*(1 if h%2 else -1)
            width = h if h==D else h+1
            for a,c in enumerate(weight(i+l,tail[move:])):
                v = n*c
                diff[a] = diff[a]+v
                diff[a+width] = diff[a+width]-v
    return tuple(accumulate(diff[:D]))

def gamma(F):
    H = [R.zero]*9
    for flag,n in F.items():
        if n:
            for a,c in enumerate(weight(0,((0,0),)+flag+((4,2),))):
                H[a] = H[a]+n*c
    g = []
    for a in range(5):
        c = H[a]
        g.append(c)
        for i in range(9-2*a):
            H[a+i] = H[a+i]-c*comb(8-2*a,i)
    assert not any(H)
    return g

def binprod(A,B):
    C = [R.zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            for m in range(max(i,j),i+j+1):
                C[m] = C[m]+a*b*(comb(m,i)*comb(i,i+j-m))
    return C

def stats(B,h):
    pol = [sp.Poly.from_dict(dict(R(f)),q,domain=sp.ZZ).shift(h) for f in B]
    coeff = [int(c) for f in pol for c in f.coeffs() if c]
    return (len(coeff),min(coeff),sum(c<0 for c in coeff),int(pol[0].TC()))

graphs = {key:graph_flags(*key) for key in [(0,0),(0,1),(0,2),(1,1)]}
families = {"generic":list(zip(*(gamma(F) for F in generic_flags())))}
families.update({key:[[f] for f in gamma(F)] for key,F in graphs.items()})
for key,P in families.items():
    print(key,"Möbius magnitude in binom(k,c) basis:",
          [sp.factor(R(f).as_expr()) for f in P[0]],flush=True)
    gaps = [[u-s*v for u,v in zip(binprod(P[i],P[i]),binprod(P[i-1],P[i+1]))]
            for i,s in [(1,7),(2,5),(3,9)]]
    for h in (0,1,2):
        gs = [stats(B,h) for B in P]
        ds = [stats(B,h) for B in gaps]
        if h==2 or all(nneg==0 and base>0 for _,_,nneg,base in gs+ds):
            print("q shift",h,"gamma minima",[v[1] for v in gs],
                  "g_i^2-(7,5,9)_i*g_(i-1)*g_(i+1):",
                  "(nonzero count, minimum, negative count, constant at k=0)",ds,flush=True)
            assert all(nneg==0 and base>0 for _,_,nneg,base in gs+ds)
            break

# Check every marked flag count of the graph formulas, not only gamma,
# by independently enumerating the actual patch closure lattice.
def literal(p,u):
    L = [(1,i) for i in range(p)]+[(0,1)]
    T = {(a,b,0,0) for a,b in L}
    E = sorted(T|{(0,0,a,b) for a,b in L}|{(a,b,a,b) for a,b in L}
               |{(a,b,-b%p,(a+u*b)%p) for a,b in L})
    tm = sum(1<<j for j,v in enumerate(E) if v in T)
    top = (1<<len(E))-1
    flats = {top}
    for pivot in range(4):
        for tail in product(range(p),repeat=3-pivot):
            w = (0,)*pivot+(1,)+tail
            cut = sum(1<<i for i,v in enumerate(E) if sum(a*b for a,b in zip(w,v))%p==0)
            flats.update([s&cut for s in flats])
    F = defaultdict(int,{():1})
    prior = []
    for s in sorted(flats-{0,top},key=int.bit_count):
        lower = [(r,paths) for m,r,paths in prior if m&s==m]
        r = 1+max((r for r,_ in lower),default=0)
        j = {0:0,1:1,p+1:2}[(s&tm).bit_count()]
        last = ((r,j),)
        paths = defaultdict(int,{last:1})
        for _,previous in lower:
            for f,n in previous.items():
                paths[f+last] += n
        for f,n in paths.items():
            F[f] += n
        prior.append((s,r,paths))
    key = (int((u-2)%p==0),sum((a*(a+u*b)+b*b)%p==0 for a,b in L))
    expected = {f:sum(int(a)*p**i for (i,),a in R(v).items()) for f,v in graphs[key].items()}
    assert dict(F)=={f:v for f,v in expected.items() if v}
    return key
for p in (2,3,5,7):
    print("literal full marked flag agreement, q=",p,
          "classes for u=0,...,q-1:",[literal(p,u) for u in range(p)],flush=True)
```
