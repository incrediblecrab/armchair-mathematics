```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as Q
from math import comb

n = 9
E = (1 << n) - 1
bits = [1 << i for i in range(n)]

def flats(r):
    return sorted((s for s in range(E+1)
                   if all(s & e or r[s|e] > r[s] for e in bits)),
                  key=lambda s: (r[s], s))

def direct(r):
    # No type compression: compute mu, the sign-twisted reverse characteristic
    # kernel divided by x-1, and its negative inverse on the dual flat lattice.
    dr = [s.bit_count() - r[E] + r[E ^ s] for s in range(E+1)]
    F = flats(dr)
    up = [[j for j,t in enumerate(F) if t != s and s&t == s] for s in F]
    H = {len(F)-1: (1,)}
    for i in range(len(F)-2,-1,-1):
        s = F[i]
        mu = Counter({i:1})
        C = {j:[0]*(dr[F[j]]-dr[s]+1) for j in up[i]}
        for k in [i]+up[i]:
            m = mu[k]
            z = dr[F[k]]-dr[s]
            if k != i:
                C[k][z] += m
            for j in up[k]:
                mu[j] -= m
                C[j][z] += m
        out = [0]*(dr[E]-dr[s])
        for j,c in C.items():
            assert sum(c)==0
            sign = (-1)**(len(c)-1)
            u = 0
            for a,k in enumerate(c[:-1]):
                u -= sign*k
                for b,v in enumerate(H[j]):
                    out[a+b] += u*v
        H[i] = tuple(out)
    h = H[0]
    deg = len(h)-1
    assert h==h[::-1] and deg==4
    G = (h[0],h[1]-4*h[0],h[2]-2*h[1]+2*h[0])
    return len(F),h,G

def table(r):
    F = flats(r)
    L = [s for s in F if r[s]==2]
    P = [s for s in F if r[s]==3]
    assert sum(comb(s.bit_count(),2) for s in L)==comb(n,2)
    for s in (sum(c) for c in combinations(bits,3)):
        assert sum(s&p==s for p in P)==1 if r[s]==3 else any(s&l==s for l in L)
    assert all((l&p).bit_count()<2 or l&p==l for l in L for p in P)
    return Counter((l.bit_count(),p.bit_count()) for l in L for p in P if l&p==l),L,P

W = {}
for a in range(2,n-1):
    for b in range(a+1,n):
        A,B = (1<<a)-1,(1<<b)-1
        r = [min(s.bit_count(),2+(s&~A).bit_count(),3+(s&~B).bit_count(),4)
             for s in range(E+1)]
        tab,_,_ = table(r)
        nf,h,G = direct(r)
        diag = tab.pop((a,b))
        W[a,b] = tuple(Q(c-sum(m*W[k][j] for k,m in tab.items()),diag)
                       for j,c in enumerate(G))
assert W[2,3]==(Q(5,18),Q(355,84),Q(85,36))
print("Unaggregated kernel calibration: all",len(W),"nested systems.")

def field_rank(vs,q):
    basis = {}
    for u in vs:
        u = list(u)
        for j in range(4):
            if not u[j]: continue
            if j not in basis:
                a = pow(u[j],-1,q)
                basis[j] = [a*v%q for v in u]
                break
            a = u[j]
            u = [(v-a*w)%q for v,w in zip(u,basis[j])]
    return len(basis)

def labels(s):
    return ''.join(str(i) for i in range(n) if s>>i&1)

for q,ids in [(2,(0,1,2,3,4,7,9,11,14)),
              (3,(4,6,9,20,22,27,28,29,35)),
              (3,(11,12,17,25,28,30,33,36,37))]:
    pts = [v for v in product(range(q),repeat=4) if next((x for x in v if x),0)==1]
    vs = [pts[i] for i in ids]
    r = [field_rank((v for i,v in enumerate(vs) if s>>i&1),q) for s in range(E+1)]
    nf,h,G = direct(r)
    I,L,P = table(r)
    assert G==tuple(sum(m*W[k][j] for k,m in I.items()) for j in range(3))
    a,b,c = G
    print("q, columns, #dual flats, H*, G, discriminant:",
          q,vs,nf,h,G,b*b-4*a*c)
    print("long lines, planes of size >=4:",
          [labels(l) for l in L if l.bit_count()>2],
          [labels(p) for p in P if p.bit_count()>3])

def parts(m,start=1):
    if not m:
        yield ()
    for k in range(start,m+1):
        for p in parts(m-k,k):
            yield (k,)+p

# Sharp collision bound in the per-line relaxation. For a generator A+Bt+Ct^2
# normalize to (u,v)=(A/B,C/B). Every table gives a convex combination;
# the minimum of B^2/(4AC) is 1/(4 max uv) over the resulting convex polygon.
pts = {}
for a in range(2,n-1):
    for p in parts(n-a):
        if len(p)<2: continue
        A,B,C = map(sum,zip(*(W[a,a+k] for k in p)))
        assert min(A,B,C)>0
        pts[A/B,C/B] = (a,p)

def cross(o,p,q):
    return (p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0])

def half(seq):
    h = []
    for z in seq:
        while len(h)>1 and cross(h[-2],h[-1],z)<=0:
            h.pop()
        h.append(z)
    return h[:-1]

S = sorted(pts)
hull = half(S)+half(reversed(S))
best = None
for p,q in zip(hull,hull[1:]+hull[:1]):
    u,v = p
    du,dv = q[0]-u,q[1]-v
    xs = [Q(0),Q(1)]
    if du*dv<0:
        t = -(u*dv+v*du)/(2*du*dv)
        if 0<t<1: xs.append(t)
    for t in xs:
        z = (u+t*du,v+t*dv)
        val = z[0]*z[1]
        if best is None or val>best[0]:
            best = (val,z,p,q,t)
val,(u,v),p,q,t = best
# Supporting-line proof independent of the convex-hull algorithm:
# v*A + u*C <= 2uv*B implies AC/B^2 <= uv by AM-GM.
assert all(v*x+u*y<=2*u*v for x,y in pts)
print("Sharp n=9 per-line cone lower bound on B^2/(4AC):",1/(4*val))
print("Supporting point (A/B,C/B), endpoint types, interpolation fraction:",
      (u,v),pts[p],pts[q],t)
print("Equality line types:",sorted(typ for (x,y),typ in pts.items() if v*x+u*y==2*u*v))
```
