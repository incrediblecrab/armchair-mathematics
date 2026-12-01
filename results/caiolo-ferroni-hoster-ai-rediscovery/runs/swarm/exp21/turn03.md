```python
from functools import cache
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

R,z = ring("z", ZZ)
q = z+2
Z,O = R.zero,R.one

@cache
def G(n,d):
    if not 0 <= d <= n: return Z
    if d == 0 or d == n: return O
    return G(n-1,d-1)+q**d*G(n-1,d)

gl=[O]
for h in range(1,6):
    gl.append(gl[-1]*q**(h-1)*(q**h-1))

# Ordinary d-flats in a split space, indexed by projection dimensions u,v.
ordtypes=[[] for _ in range(6)]
for i in range(2):
    for j in range(4):
        for h in range(6-i-j):
            d,u,v=i+j+h,i+h,j+h
            ordtypes[d].append((u,v,G(u,h)*G(v,h)*gl[h]))

def inc(D,key,value):
    D[key]=D.get(key,Z)+value

@cache
def pgflags(n,ranks):
    if not ranks: return O
    d=ranks[-1]
    return G(n,d)*pgflags(d,ranks[:-1])

@cache
def satflags(cap,s,ranks):
    # Coefficient at a multiplies [dimension of whole block choose a].
    if not ranks: return {0:O}
    d=ranks[-1]
    assert d<cap+s
    short=ranks[:-1]
    out={}
    for u,v,n in ordtypes[d]:
        a,b=(u,v) if cap==2 else (v,u)
        if b<=s:
            inc(out,a,n*G(s,b)*pgflags(d,short))
    if d>=cap:
        t=d-cap
        for a,p in satflags(cap,t,short).items():
            inc(out,a,G(s,t)*p)
    return out

@cache
def flags(mask):
    ranks=tuple(i+1 for i in range(5) if mask>>i&1)
    if not ranks: return {(0,0):O}
    d=ranks[-1]
    short=ranks[:-1]
    out={}
    for u,v,n in ordtypes[d]:
        inc(out,(u,v),n*pgflags(d,short))
    for cap in (2,4):
        if d>=cap:
            s=d-cap
            for a,p in satflags(cap,s,short).items():
                inc(out,(a,s) if cap==2 else (s,a),p)
    return out

# Independently compute the gamma vector using flag h and Theorem 4.9.
gamma=[{} for _ in range(3)]
for S in range(16):
    if S & (S<<1): continue
    E=31^S
    f=gamma[S.bit_count()]
    M=E
    while True:
        sign=(-1)**((E^M).bit_count())
        for uv,p in flags(M).items():
            inc(f,uv,sign*p)
        if M==0: break
        M=(M-1)&E

def coeff(f,key):
    return f.get(key,Z)

keys=set().union(*gamma)
sep={ij:2*q*coeff(gamma[1],ij)-4*coeff(gamma[0],ij)-q*q*coeff(gamma[2],ij)
     for ij in keys}
def ev(p):
    return int(p.get((0,),0))

def atbase(f):
    return sum(ev(p*G(3,u)*G(5,v)) for (u,v),p in f.items())
A,B,C=map(atbase,gamma)
print("independent base gamma:",A,B,C,"H coefficients through x^2:",A,5*A+B,10*A+3*B+C)
print("base -4 gamma(-1):",atbase(sep))
a,b,c=[ev(f[5,5]) for f in gamma]
print("binary joint large-dimension limit of D/(4AC):",Fraction(b*b-4*a*c,4*a*c))

@cache
def split(u,s):
    return [(e,q**(e*(s-u+e))*G(s,u-e)) for e in range(max(0,u-s),u+1)]

def shift(f,K,L):
    # [k choose u] = sum_e [k-K choose e] q^{e(K-u+e)} [K choose u-e].
    out={}
    for (u,v),p in f.items():
        for i,m in split(u,K):
            for j,n in split(v,L):
                inc(out,(i,j),m*n*p)
    return {ij:p for ij,p in out.items() if p}

for K,L in [(0,0),(0,5),(3,0),(3,5),(1,1),(2,2)]:
    F=shift(sep,K,L)
    bad=sum(1 for p in F.values() for v in p.values() if v<0)
    print("basis shifts",K,L,"polynomials",len(F),"total coefficients",
          sum(len(p) for p in F.values()),"negatives",bad,"constant at z=0",ev(F.get((0,0),Z)))
    if not bad and ev(F.get((0,0),Z))>0:
        print("CERT degree range, min positive, sum of all coefficients:",
              (min(p.degree() for p in F.values()),max(p.degree() for p in F.values())),
              min(int(v) for p in F.values() for v in p.values()),
              sum(int(v) for p in F.values() for v in p.values()))
        print("constant coefficients by row:",[[ev(F.get((i,j),Z)) for j in range(6)] for i in range(6)])
        if (K,L)==(3,5):
            for h,f in enumerate(gamma):
                H=shift(f,K,L)
                print("gamma",h,"negative coeffs",sum(v<0 for p in H.values() for v in p.values()),
                      "constant at origin",ev(H[0,0]))
```

