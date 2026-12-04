```python
from itertools import product
from collections import Counter
import sympy as sp

t, n = sp.symbols("t n")
signs = tuple(product((1, -1), repeat=2))

# Coordinates (x,z ; y,w[,u]), lattice x == y mod 2.
# Orbit seeds: (1,0;1,0), (0,1;0,0), (0,0;2n,1), (0,0;2n,-1).
# In dimension five append 0 to these and add the last unit vector.
# h fixes the first block; k fixes the second.
def symbolic(d):
    S = (1+t)/(1-t)                  # signed integer coordinate by absolute value
    J = (1+t)/(1-t)**2               # sum_l (2l+1)t^l
    B = J + 2*n*t*sp.diff(J,t)        # sum_l (2nl+1)(2l+1)t^l
    L = [
        S**(d-3)*(S*B + t*sp.diff(S,t)*J),
        S*(1+t**2)/((1-t**2)*(1-t)),
        S**(d-4)*B,
        1/(1-t)
    ]
    phi = [sp.Poly(sp.cancel(f*(1-t)**(j+1)*(1+t)**(d-j)),t)
           for f,j in zip(L,(d,2,d-2,0))]
    trace = [tuple(sp.expand(f.nth(i)) for f in phi) for i in range(d+1)]
    mult = [tuple(sp.expand((D+s*X+v*Y+s*v*Z)/4) for s,v in signs)
            for D,X,Y,Z in trace]
    print("dimension",d,"trace rows",trace,"multiplicity rows",mult,flush=True)
    return L

def orbit(v):
    return {tuple(s*x for x in v[:2])+tuple(r*x for x in v[2:]) for s,r in signs}

def vertices(d,N):
    seeds = [(1,0,1,0),(0,1,0,0),(0,0,2*N,1),(0,0,2*N,-1)]
    if d==5:
        seeds = [v+(0,) for v in seeds]+[(0,0,0,0,1)]
    return sorted(set.union(*(orbit(v) for v in seeds)))

def inequalities(d,N):
    # At fixed x,z[,u], put l=m-|x|-|z|[-|u|].
    # The section is l*([-2n,2n] x [-1,1]) + |x|*([-1,1] x 0).
    # Thus |w|<=l and |y|<=2nl+|x|.
    H = set()
    for a,c in [((1,1,0,1),1),((2*N-1,2*N,1,0),2*N)]:
        if d==5:
            a = a+(c,)
        for s in product((1,-1),repeat=d):
            H.add((tuple(b*z for b,z in zip(a,s)),c))
    return sorted(H)

def points(d,N,m):
    H = inequalities(d,N)
    for x,z,w in product(range(-m,m+1),repeat=3):
        for u in (range(-m,m+1) if d==5 else (0,)):
            for y in range(-2*N*m+(x%2),2*N*m+1,2):
                v = (x,z,y,w)+((u,) if d==5 else ())
                if all(sum(a*b for a,b in zip(v,f))<=m*c for f,c in H):
                    yield v

def fixed(points):
    return (len(points),sum(not any(v[2:]) for v in points),
            sum(not any(v[:2]) for v in points),sum(not any(v) for v in points))

def face_audit(d,N,P):
    V,H = vertices(d,N),inequalities(d,N)
    top = (1<<len(V))-1
    masks = [sum(1<<i for i,v in enumerate(V) if sum(a*b for a,b in zip(f,v))==c)
             for f,c in H]
    faces = {top}
    for b in masks:
        faces |= {a&b for a in faces}
    dim = {0:-1}
    hist = Counter()
    for f in sorted(faces-{0},key=int.bit_count):
        dim[f] = 1+max(dim[g] for g in dim if (g&f)==g)
        vs = {v for i,v in enumerate(V) if f>>i&1}
        active = [h for h,b in zip(H,masks) if b&f==f]
        pts = {v for v in P if all(sum(a*b for a,b in zip(norm,v))==c
                                   for norm,c in active)}
        def tr(v,s,r):
            return tuple(s*x for x in v[:2])+tuple(r*x for x in v[2:])
        stab = [(s,r) for s,r in signs if all(tr(v,s,r) in vs for v in vs)]
        if dim[f]>1:
            assert any(all(tr(v,s,r)==v for s,r in stab) for v in pts)
        singleton = any(len(orbit(v)&pts)==1 for v in pts)
        if not singleton:
            assert len(vs)==dim[f]+1 and dim[f] in (1,3)
        hist[(dim[f],singleton)] += 1
    assert dim[top]==d
    return sorted(hist.items())

for d in (4,5):
    L = symbolic(d)
    terms = [sp.series(f,t,0,4).removeO().expand() for f in L]
    for N in (1,2,7):
        counts = []
        for m in (1,2,3):
            P = list(points(d,N,m))
            C = fixed(P)
            assert C==tuple(f.coeff(t,m).subs(n,N) for f in terms)
            counts.append(C)
            if m==1:
                audit = face_audit(d,N,P)
        print("n",N,"fixed counts 1..3",counts,"face (dim,singleton) counts",audit,flush=True)
```
