```python
from math import comb
from functools import cache
from itertools import product
from fractions import Fraction
import sympy as sp

@cache
def side(s,A):
    types = [(b,l,k) for b in (0,1) for l in (0,1)
             for k in range(min(s,3-b-l)+1)] + [(2,0,0)]
    def up(f,g):
        b,l,k=f
        h,m,j=g
        if h==2: return 1
        if b>h or l>m or k>j: return 0
        return comb(s-k,j-k) * (2**(j-k)*A**(m-l) if h==0 else 1)
    return [(f, 4 if f[0]==2 else sum(f), [(g,up(f,g)) for g in types if up(f,g)])
            for f in types]

@cache
def gamma(s,t,A,B):
    L,R=side(s,A),side(t,B)
    ranks={(f,g): rf+rg-int(f[0]>0) for f,rf,_ in L for g,rg,_ in R
           if (f[0]>0)==(g[0]>0) and not f==g==(1,0,0)}
    upL={f:ups for f,_,ups in L}
    upR={g:ups for g,_,ups in R}
    future={}
    for f,g in sorted(ranks,key=ranks.get,reverse=True):
        here=ranks[f,g]
        counts={0:1}
        for v,a in upL[f]:
            for w,b in upR[g]:
                rank=ranks.get((v,w),-1)
                if here<rank<7:
                    bit=1<<(rank-1)
                    for mask,n in future[v,w].items():
                        key=bit|mask
                        counts[key]=counts.get(key,0)+a*b*n
        future[f,g]=counts
    h=[future[(0,0,0),(0,0,0)].get(i,0) for i in range(64)]
    for bit in (1,2,4,8,16,32):
        for i in range(64):
            if i&bit: h[i]-=h[i^bit]
    assert min(h)>=0
    return tuple(sum(h[63^m] for m in range(32) if not (m & (m<<1))
                     and m.bit_count()==k) for k in range(4))

A,B,N,z=sp.symbols('A B N z')
p00,p10,p01,p11=[gamma(2,3,a,b) for a,b in [(4,4),(5,4),(4,5),(5,5)]]
g=[sp.expand(i+(A-4)*(j-i)+(B-4)*(k-i)+(A-4)*(B-4)*(l-j-k+i))
   for i,j,k,l in zip(p00,p10,p01,p11)]
print("s=2,t=3 G coefficients in ascending order:",g)
gn=sum(v.subs({A:N,B:N})*z**k for k,v in enumerate(g))
disc=sp.Poly(sp.discriminant(gn,z),N)
print("diagonal discriminant, descending N coefficients:",disc.all_coeffs())
print("diagonal at (4,4):",p00,"discriminant",disc.eval(4))

# Each side of a flag names at most three short spokes before it reaches
# the local top; a singleton on the long spoke can be chosen only once.
# Hence the exact degrees in (s,t,A,B) are bounded by (3,3,1,1).
grid=list(product(range(4),range(4),range(2),range(2)))
def value(i,j,a,b):
    if (i,a)>(j,b): return gamma(2+j,2+i,4+b,4+a)
    return gamma(2+i,2+j,4+a,4+b)
vals={u:value(*u) for u in grid}
cs={}
for u in grid:
    c=[0]*4
    for v in product(*(range(d+1) for d in u)):
        w=(-1)**(sum(u)-sum(v))
        for d,e in zip(u,v): w*=comb(d,e)
        for k,x in enumerate(vals[v]): c[k]+=w*x
    cs[u]=tuple(c)
assert all(vals[i,j,a,b]==vals[j,i,b,a] for i,j,a,b in grid)
for u in [(4,1,6,2),(5,7,3,4),(0,13,7,1)]:
    got=[0]*4
    for v,c in cs.items():
        w=1
        for d,e in zip(u,v): w*=comb(d,e)
        for k,x in enumerate(c): got[k]+=w*x
    assert tuple(got)==value(*u)
C=[c for c in cs.values() if any(c)]
print("Newton-basis cubics:",len(C),"; coefficient ranges:",
      [(min(q),max(q)) for q in zip(*C)])
def at(c,v):
    p,q=v.numerator,v.denominator
    return c[0]*q**3-c[1]*p*q*q+c[2]*p*p*q-c[3]*p**3
vs={Fraction(p,q) for p in range(1,41) for q in range(1,101)}
pos=[v for v in vs if min(at(c,v) for c in C)>=0 and at(cs[0,0,0,0],v)>0]
neg=[v for v in vs if max(at(c,v) for c in C)<=0 and at(cs[0,0,0,0],v)<0]
pairs=[(v,w) for v in neg for w in pos if v<w]
if pairs:
    def size(v): return v.numerator+v.denominator
    v,w=min(pairs,key=lambda p:(size(p[0])+size(p[1]),size(p[0]),p))
    for q in (v,w):
        data=[at(c,q) for c in C]
        print("G(-q)*den^3 Newton coefficient extrema: q=",q,
              "min",min(data),"max",max(data),"base",at(cs[0,0,0,0],q))
else:
    print("no common separators found; neg range",
          (min(neg),max(neg)) if neg else None,"pos range",
          (min(pos),max(pos)) if pos else None)
```
