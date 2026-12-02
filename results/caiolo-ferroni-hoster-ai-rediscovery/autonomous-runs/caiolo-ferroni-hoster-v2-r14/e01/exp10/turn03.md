```python
from math import comb
from fractions import Fraction

R = 32

def add(out, poly, width, scale):
    # Add scale * poly * (1+x+...+x^(width-1)).
    v = 0
    for i in range(len(poly)+width-1):
        v += (poly[i] if i<len(poly) else 0) - (poly[i-width] if i>=width else 0)
        out[i] += scale*v

def product(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j] += v*w
    return c

def gamma(p):
    p = p[:]
    d = len(p)-1
    ans = []
    for j in range(d//2+1):
        a = p[j]
        ans.append(a)
        for k in range(d-2*j+1):
            p[j+k] -= a*comb(d-2*j,k)
    assert not any(p)
    return ans

# B[k] is the dual augmented polynomial of a Boolean rank-k flat (Prop. 4.6).
B = [[1]]
for k in range(1,R):
    p = [0]*(k+1)
    for i in range(k):
        add(p,B[i],k-i+1,(-1)**(k-i+1)*comb(k,i))
    B.append(p)

# For a flat consisting of p and j full legs, [e_k]F* = B[k]*T[j-k].
# Count the Boolean partial transversals and the smaller p-containing flats
# separately in Prop. 4.6. A fixed k-set lies in C(j-k,h) (k+h)-sets.
T = []
for m in range(R-1):
    p = [(-1)**(m+2)]*(m+2)
    for h in range(m):
        add(p,T[h],m-h+1,(-1)**(m-h+1)*comb(m,h))
    T.append(p)

# Combining Props. 4.6 and 4.7, a strict flat of corank d contributes
# (-1)^(d+1) * (1+...+x^(d-1)) * F*([0,flat]) to H*.
# At baseline [e_k]H* therefore factors as B[k]*S[r-k].
S = [None]
for d in range(1,R+1):
    p = [(-1)**(d+1)]*d
    for a in range(d-1):
        add(p,T[a],d-a-1,(-1)**(d-a)*comb(d,a))
    S.append(p)

def generators(r):
    M = [gamma(product(B[k],S[r-k])) for k in range(r)]
    p = [r*a for a in B[r-1]]
    for k in range(r-1):
        add(p,B[k],r-k,-(-1)**(r-k)*comb(r,k))
    L = gamma(p)  # r Boolean hyperplanes minus one U(r-1,r)
    Q = []
    for j in range(r):
        w = [comb(r-j,k-j)*2**(k-j) for k in range(j,r)]
        Q.append([r*sum(w[k-j]*M[k][i] for k in range(j,r))-w[-1]*ell
                  for i,ell in enumerate(L)])
    # r*gamma = sum e_j(ns-2)*Q[j] + (e_(r-1)(ns)-r*Z)*L.
    return M,L,Q+[L]

def separators(Q,r):
    m = len(Q[0])-1
    if not all(g[0]>0 and g[-1]>0 for g in Q):
        return None
    for sub in (8,32):
        cuts = []
        want = (-1)**(m-1)
        for exp in range(r,-2*r-1,-1):
            for j in range(sub-1,-1,-1):
                a = -((sub+j) << max(0,exp))
                b = sub << max(0,-exp)
                w = [a**k*b**(m-k) for k in range(m+1)]
                if all(want*sum(c*v for c,v in zip(g,w))>0 for g in Q):
                    cuts.append(Fraction(a,b))
                    want = -want
                    if len(cuts)==m-1:
                        return cuts
    return None

def actual(r,M,L,ns):
    import sympy as sp
    e = [1]+[0]*r
    zs = [1]
    for n in ns:
        for i in range(r,0,-1):
            e[i] += n*e[i-1]
        zs = product(zs,[1]*n)
    t = (len(zs)-1)//2
    g = [sum(e[k]*M[k][i] for k in range(r))-zs[t]*l for i,l in enumerate(L)]
    p = sp.Poly.from_list(g[::-1],sp.Symbol('y'),domain=sp.ZZ)
    nneg = sum(mult*int(f.count_roots(-sp.oo,0)) for f,mult in p.sqf_list()[1])
    print("actual: rank,shift,Z,negative roots with multiplicity,degree:",
          (r,t,zs[t],nneg,p.degree()),flush=True)
    if nneg!=p.degree() or r==7:
        print("leg sizes",ns,"gamma",g,flush=True)
    return nneg==p.degree()

passed = []
for r in range(6,R+1):
    M,L,Q = generators(r)
    if r==6:
        assert M==[[0,5,75],[0,4,16],[0,3,3],[0,2,8],[0,0,0],[1,26,43]]
        assert L==[1,52,136]
    cuts = separators(Q,r)
    if cuts is None:
        print("no common sign certificate found at rank",r,flush=True)
    else:
        passed.append(r)
        if r in (7,9,16,32):
            print("rank",r,"common exact cuts:",*[str(x) for x in cuts],flush=True)
    if cuts is None or r in (7,12,20,32):
        if not actual(r,M,L,[2+i%4 for i in range(r)]):
            break
print("ranks certified for EVERY leg-size tuple and shift:",passed)
```
