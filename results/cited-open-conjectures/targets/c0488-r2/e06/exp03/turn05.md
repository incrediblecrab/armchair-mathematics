```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
import sympy as sp

# At mixed area exactly 100, a single additional ambient boundary point could
# matter. Test every translate-qualified equality case, not just the example.
p = 101
base = ((0,0),(1,0),(0,1))
extra = sorted(set(product(range(4), repeat=2)) - set(base))
X = sp.symbols("x0:5")
z,t = sp.symbols("z t")
T = sp.Poly(t,t,modulus=p)
mons = [tuple(I.count(i) for i in range(5))
        for I in combinations_with_replacement(range(5),4)]

def rank(rows):
    piv = {}
    for row in rows:
        a = {i:v % p for i,v in row.items() if v % p}
        while a:
            j = min(a)
            if j not in piv:
                inv = pow(a[j],-1,p)
                piv[j] = {i:v*inv % p for i,v in a.items()}
                break
            c = a[j]
            for i,v in piv[j].items():
                n = (a.get(i,0)-c*v) % p
                if n:
                    a[i] = n
                else:
                    a.pop(i,None)
    return len(piv)

@lru_cache(None)
def mixed(P,Q):
    def legs(S):
        for x,y in S:
            w = [a-x for a,b in S if b==y and a!=x]
            h = [b-y for a,b in S if a==x and b!=y]
            if w and h:
                return w[0],h[0]
    w,h = legs(P)
    u,v = legs(Q)
    a,b = abs(w*v),abs(h*u)
    return max(a,b) if w*u>0 and h*v>0 else a+b

def torus_count(P,Q):
    def eq(S,cs):
        w = max(x for x,y in S)
        N = -sum((c*T**y for (x,y),c in zip(S,cs) if x==0),0*T)
        B = sum((c*T**y for (x,y),c in zip(S,cs) if x==w),0*T)
        return w,N,B
    w,N,B = eq(P,(1,1,1))
    u,L,E = eq(Q,(1,2,3))
    k = gcd(w,u)
    H = N**(u//k)*E**(w//k)-L**(w//k)*B**(u//k)
    if H.is_zero:
        return None
    R = T**0
    for f,_ in H.sqf_list()[1]:
        R *= f
    return k*R.exquo(R.gcd(T*N*B*L*E)).degree()

def reduced_count(G,vs):
    # Frobenius^e has rank equal to geometric reduced degree once p^e
    # exceeds the nilpotence index. Count standard monomials for that bound.
    lm = [f.LM(order=G.order).exponents for f in G.polys]
    zero = (0,)*len(vs)
    basis, todo = {zero}, [zero]
    while todo:
        a = todo.pop()
        for i in range(len(vs)):
            b = a[:i]+(a[i]+1,)+a[i+1:]
            if b not in basis and not any(all(u<=v for u,v in zip(m,b)) for m in lm):
                basis.add(b)
                todo.append(b)
    if len(basis)==1:
        return 1
    q = p
    while q < len(basis):
        q *= p
    def red(f):
        return G.reduce(sp.expand(f))[1]
    def power(f,n):
        h = sp.Integer(1)
        while n:
            if n&1:
                h = red(h*f)
            n //= 2
            if n:
                f = red(f*f)
        return h
    coord = [power(v,q) for v in vs]
    images = {zero:sp.Integer(1)}
    for a in sorted(basis-{zero},key=sum):
        i = next(i for i,v in enumerate(a) if v)
        b = a[:i]+(a[i]-1,)+a[i+1:]
        images[a] = red(images[b]*coord[i])
    return rank([dict((m,int(c)) for m,c in sp.Poly(f,*vs,modulus=p).terms())
                 for f in images.values()])

def boundary(W):
    n = 0
    for mask in range(1,31):  # disjoint coordinate strata of P^4, excluding dense torus
        active = [i for i in range(5) if mask>>i&1]
        cut = [[(m,c) for m,c in row if all(not m[i] or i in active for i in range(5))]
               for row in W]
        if any(len(row)==1 for row in cut):
            continue
        free = active[1:]  # first active coordinate normalized to one
        if not free:
            n += 1
            continue
        polys = [sum(c*sp.prod(X[i]**m[i] for i in free) for m,c in row)
                 for row in cut if row]
        vs = tuple(X[i] for i in free)+(z,)
        polys.append(z*sp.prod(vs[:-1])-1)
        G = sp.groebner(polys,*vs,order="grevlex",modulus=p)
        if any(f.is_one for f in G.polys):
            continue
        if not G.is_zero_dimensional:
            return None
        n += reduced_count(G,vs)
    return n

summary, results, unresolved = Counter(), Counter(), []
surface_counts = Counter()
for B in combinations(extra,2):
    A = base+B
    fibers = defaultdict(list)
    for m in mons:
        e = tuple(sum(m[i]*A[i][j] for i in range(5)) for j in (0,1))
        fibers[e].append(m)
    D = sorted(fibers)
    pl = defaultdict(list)
    xs,ys = defaultdict(list),defaultdict(list)
    for x,y in D:
        xs[y].append(x)
        ys[x].append(y)
    for x,y in D:
        for xx in xs[y]:
            for yy in ys[x]:
                if xx==x or yy==y:
                    continue
                vertices = tuple(sorted(((x,y),(xx,y),(x,yy))))
                a,b = min(x,xx),min(y,yy)
                pl[tuple((u-a,v-b) for u,v in vertices)].append(vertices)
    collisions = [[(f[0],1),(m,-1)] for f in fibers.values() for m in f[1:]]
    # With x0=1 and x1,x2 nonzero, last-two-coordinate differences
    # coordinatize the full relation lattice of the parametrization.
    diffs = [(f[0][3]-m[3], f[0][4]-m[4]) for f in fibers.values() for m in f[1:]]
    index = 0
    for (a,b),(c,d) in combinations(diffs,2):
        index = gcd(index,abs(a*d-b*c))
    for P,Q in combinations_with_replacement(sorted(pl),2):
        if 70-len(D)+len(pl[P])+len(pl[Q])<20 or mixed(P,Q)!=100:
            continue
        summary["row-count qualified at equality"] += 1
        rows = [dict(zip(v,cs)) for S,cs in ((P,(1,1,1)),(Q,(1,2,3))) for v in pl[S]]
        dim = 70-len(D)+rank(rows)
        if dim<20:
            continue
        surface_counts[B] += 1
        if index!=1:
            unresolved.append((B,P,Q,"dense lattice index",index))
            continue
        nt = torus_count(P,Q)
        if nt is None:
            summary["torus curve"] += 1
            continue
        W = collisions+[[(fibers[e][0],c) for e,c in row.items()] for row in rows]
        nb = boundary(W)
        if nb is None:
            summary["boundary curve"] += 1
            continue
        results[dim,nt,nb,nt+nb] += 1
        if nt+nb>100:
            print("excess: (extra exponents, P,Q, dim, torus, boundary)",B,P,Q,dim,nt,nb)
print("equality screen:",dict(summary))
print("qualifying pairs by extra exponents:",sorted(surface_counts.items()))
print("(quartic dimension, dense points, boundary points, total):",sorted(results.items()))
print("unresolved:",unresolved)
```
