```python
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import comb, factorial
import sympy as S

@cache
def C(q,n,j):
    return 1 if j in (0,n) else C(q,n-1,j-1)+q**j*C(q,n-1,j)

def N(q,k,a,b,u,v,w):
    return C(q,k,u)*C(q,a,v)*C(q,b,w)*q**((k-u)*(v+w))

@cache
def H(q,k,a,b,bottom=False):
    n=k+a+b
    if not n:
        return (1,)
    p=[0]*(n+2)
    for u,v,w in product(range(k+1),range(a+1),range(b+1)):
        d=u+v+w
        if not d or (bottom and not v+w):
            continue
        c=(-1)**(d+1)*N(q,k,a,b,u,v,w)
        for i,z in enumerate(H(q,k-u,a-v,b-w)):
            p[i]+=c*z
            p[i+d+1]-=c*z
    p=list(accumulate(p))
    assert p[n:]==[-(-1)**n,0] and p[:n]==p[:n][::-1]
    return tuple(p[:n])

def gamma(h):
    p=list(h)
    n=len(p)-1
    g=[]
    for j in range(n//2+1):
        z=p[j]
        g.append(z)
        for i in range(n-2*j+1):
            p[j+i]-=z*comb(n-2*j,i)
    assert not any(p)
    return g

F={frozenset({0})}
for v in range(4,12):
    F |= {X|frozenset(z^v for z in X) for X in F}
def typ(X):
    return ((len(X & {0,1,2,3})).bit_length()-1,
            int(any(z&4 for z in X)),int(any(z&8 for z in X)))
types=[(s,i,j) for s,i,j in product(range(3),range(2),range(2)) if not s or i+j]
assert set(map(typ,F))==set(types)
for X in F:
    s,i,j=typ(X)
    assert len(X)==2**(s+i+j)
    counts=Counter(typ(Y) for Y in F if X<=Y)
    for t,l,m in types:
        want=N(2,2-s,1-i,1-j,t-s,l-i,m-j) if t>=s and l>=i and m>=j else 0
        assert counts[t,l,m]==want
print("Direct binary check: all rows agree; ranks",
      sorted(Counter(sum(typ(X)) for X in F).items()),"H",H(2,2,1,1,True),flush=True)

# D(k,a,b)=binom(k,2)+binom(a,2)+binom(b,2)+k(a+b) bounds q-degree:
# D(parent)-D(child)-deg N = binom(u,2)+binom(v,2)+binom(w,2)+u(a+b).
# Thus 30 samples determine every seed coefficient exactly (D=29).
q,t=S.symbols("q t")
rows=[gamma(H(v,2,4,4,True)) for v in range(2,32)]
def interpolate(vals):
    f=S.Poly(0,q,domain=S.ZZ)
    basis=S.Poly(1,q,domain=S.ZZ)
    for j in range(len(vals)):
        c,r=divmod(vals[0],factorial(j))
        assert not r
        f+=basis.mul_ground(c)
        basis*=S.Poly(q-2-j,q)
        vals=[b-a for a,b in zip(vals,vals[1:])]
    return f
G=list(map(interpolate,zip(*rows)))
assert [f.eval(32) for f in G]==gamma(H(32,2,4,4,True))
for j,f in enumerate(G):
    v=min(i for (i,) in f.monoms())
    print(j,"valuation",v,"remaining ascending coefficients",
          [int(f.nth(i)) for i in range(v,f.degree()+1)],flush=True)

e,d,c,b,a=G
I=12*a*e-3*b*d+c*c
J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
disc=(4*I**3-J**2).exquo_ground(27)
def variations(vals):
    v=[z>0 for z in vals if z]
    return sum(int(bool(x)!=bool(y)) for x,y in zip(v,v[1:]))
for label,f in [('leading',a),('discriminant',disc),('constant',e)]:
    z=f.shift(2).all_coeffs()
    v=variations(z)
    roots=[] if not v and z[-1] else f.intervals(inf=2,eps=S.Rational(1,10**6))
    print(label,"degree",f.degree(),"minimum shifted coefficient",min(z),
          "variations",v,"value at 2",z[-1],"isolators on [2,infinity)",roots,flush=True)
for label,p in [('G',rows[0]),('H',H(2,2,4,4,True))]:
    f=S.Poly.from_list(p[::-1],t,domain=S.QQ).sqf_part()
    chain=f.sturm()
    print("q=2",label,"ascending",p,"square-free degree",f.degree(),"V(-inf,0,+inf)",
          (variations(g.LC()*(-1)**g.degree() for g in chain),
           variations(g.eval(0) for g in chain),variations(g.LC() for g in chain)),flush=True)
```
