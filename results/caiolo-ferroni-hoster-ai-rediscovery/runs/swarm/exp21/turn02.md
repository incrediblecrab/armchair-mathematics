```python
from functools import cache
from math import prod
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

R,z = ring("z", ZZ)
q = z+2
O,Z = R.one,R.zero

@cache
def G(n,d):
    if not 0 <= d <= n: return Z
    if d == 0 or d == n: return O
    return G(n-1,d-1) + q**d*G(n-1,d)

@cache
def GL(h):
    return prod((q**h-q**i for i in range(h)), start=O)

# Only coefficients through x^2 are needed in Propositions 4.6-4.7.
def weight(p,gap,top=False):
    return tuple((-1)**(gap+1)*sum(p[max(0,i-gap+int(top)):i+1],Z)
                 for i in range(3))

def add(store,key,p,n):
    if not n: return
    old = store.get(key,(Z,Z,Z))
    store[key] = tuple(a+n*b for a,b in zip(old,p))

# An ordinary d-flat has the whole subspace lattice as its lower interval.
pg = [(O,Z,Z)]
for d in range(1,6):
    v = {}
    for e in range(d):
        add(v,0,weight(pg[e],d-e),G(d,e))
    pg.append(v[0])

# Number of ordinary flats of this type in a split (K,L)-space is
# [K choose u]_q [L choose v]_q times n, by the graph-of-isomorphism count.
types = []
for i in range(2):
    for j in range(4):
        for h in range(6-i-j):
            d,u,v = i+j+h,i+h,j+h
            types.append((d,u,v,G(u,h)*G(v,h)*GL(h)))

# A saturated flat contains a whole block and an s-space in the other.
# Each value below is a linear form in Gaussian binomials of the whole block.
def saturated(first):
    cap,limit = (2,3) if first else (4,1)
    ff = []
    for s in range(limit+1):
        r = cap+s
        f = {}
        for d,u,v,n in types:
            a,b = (u,v) if first else (v,u)
            if d<r and b<=s:
                add(f,a,weight(pg[d],r-d),n*G(s,b))
        for t in range(s):
            for a,p in ff[t].items():
                add(f,a,weight(p,s-t),G(s,t))
        ff.append(f)
    return ff

# H's first three coefficients in the basis [k choose u][l choose v].
W = {}
for d,u,v,n in types:
    add(W,(u,v),weight(pg[d],6-d,True),n)
for first in (True,False):
    cap = 2 if first else 4
    for s,f in enumerate(saturated(first)):
        for a,p in f.items():
            add(W,(a,s) if first else (s,a),weight(p,6-cap-s,True),O)
gamma = {}
for uv,(p0,p1,p2) in W.items():
    b = p1-5*p0
    gamma[uv] = (p0,b,p2-10*p0-3*b)

def at(p,n):
    return int(p.evaluate(z,n-2)) if hasattr(p,'evaluate') else int(p)
@cache
def gn(n,d,b):
    if d>n: return 0
    return prod(b**n-b**i for i in range(d))//prod(b**d-b**i for i in range(d))
def evaluate(k,l,b):
    return tuple(sum(at(v[i],b)*gn(k,u,b)*gn(l,w,b)
                     for (u,w),v in gamma.items()) for i in range(3))
assert evaluate(3,5,2)==(82083840,402374208,223576168)
for k,l,b in [(3,5,2),(4,6,2),(3,12,2),(12,5,2),(8,8,3)]:
    A,B,C=evaluate(k,l,b)
    print("k,l,q",k,l,b,"gamma",A,B,C,"D",B*B-4*A*C)
print("leading joint Gaussian-basis gamma for q=2:",[at(p,2) for p in gamma[5,5]])

# Clear both Gaussian denominators by B5=prod(q^5-q^i, i=0..4).
# Coordinates: q=z+2, q^k=q^3+X, q^l=q^5+Y.
@cache
def shifted(u,s):
    t = [q**(10-u*(u-1)//2)*prod((q**i-1 for i in range(u+1,6)),start=O)]
    for i in range(u):
        a = q**s-q**i
        t = [a*v+w for v,w in zip(t+[Z],[Z]+t)]
    return t

def transform(form):
    tmp,out={},{}
    for (u,v),p in form.items():
        for i,a in enumerate(shifted(u,3)):
            tmp[i,v] = tmp.get((i,v),Z)+a*p
    for (i,v),p in tmp.items():
        for j,b in enumerate(shifted(v,5)):
            out[i,j] = out.get((i,j),Z)+b*p
    return {ij:p for ij,p in out.items() if p}

for n,d in [(1,2),(2,3),(3,5)]:
    # Certify a common negative value of the gamma quadratic at -n*q/d.
    S=transform({ij:n*d*q*b-d*d*a-n*n*q*q*c for ij,(a,b,c) in gamma.items()})
    bad=[(i,j,m[0],int(c)) for (i,j),p in S.items() for m,c in p.items() if c<0]
    const=int(S[0,0].get((0,),0))
    print("separator",Fraction(n,d),"nonzero coefficients",sum(map(len,S.values())),
          "negative coefficients",len(bad),"bad sample",bad[:3],"constant",const,
          "degrees",(max(i for i,j in S),max(j for i,j in S),max(p.degree() for p in S.values())))
    if not bad and const>0:
        print("GLOBAL POSITIVITY CERTIFICATE",
              "smallest nonzero coefficient",min(int(c) for p in S.values() for c in p.values()),
              "leading X^5 Y^5 at z=0",S[5,5].get((0,),0))
        break
```
