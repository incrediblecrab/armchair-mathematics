```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from fractions import Fraction
import sympy as sp

# FLF: replace the failed common-interlacer requirement by the actual
# bivariate polynomial in the free load T and optional marks U at that wing.
# Each eligible copy contributes either traversal weight T or a factor 1+U,
# never both. Test stability of this lift, not of arbitrary shape mixtures.
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def edge(i,j):return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wings=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wings))
subs=[s for n in range(3,7) for s in combinations(D,n)
      if not any(cross(e,f) for e,f in combinations(s,2)) and
      {walk[e][0] for e in s if e in walk}=={0,1,2}]
def config(s,p):
    N=[0]*3; L=[0]*3; B=[0]*3; W=[0]*3
    for e,v in zip(s,p):
        if e in wings:W[wings.index(e)]+=v
        else:
            i,l,r=walk[e];N[i]+=v;L[i]+=l*v;B[i]+=r*v
    K=''.join('F' if L[i]==N[i] and B[i-1]==N[i-1] else
              'L' if L[i] else 'R' if B[i-1] else 'N' for i in range(3))
    return N,L,W,K

# Keep all k simultaneous. By choosing length states first, the exponent
# o of the temporarily mandatory mark Z=1+U is the number of eligible
# nontraversals; test the stronger real-rootedness of actual k-sections.
@lru_cache(maxsize=6000)
def layer(a,b,c,ell,h0,h2):
    out=Counter();m=a+c-h0
    for i in range(min(m,a)+1):
        for j in range(min(h2,b)+1):
            w=C(a,i)*C(c,m-i)*C(c-m+i,h2-j)
            if not w:continue
            for v in range(max(0,j-b+ell),min(j,ell)+1):
                w1=w*C(ell,v)*C(b-ell,j-v)
                for e in range(i+v+1):
                    for f in range(j-v+1):
                        q=a-i+e+f
                        o=ell-v+i+v-e
                        out[q,o]+=w1*C(i+v,e)*C(j-v,f)
    return dict(out)

def ray(F,x,y):
    f=fx=fy=fxy=0
    for (i,j),v in F.items():
        f+=v*x**i*y**j
        if i:fx+=v*i*x**(i-1)*y**j
        if j:fy+=v*j*x**i*y**(j-1)
        if i*j:fxy+=v*i*j*x**(i-1)*y**(j-1)
    return fx*fy-f*fxy

X=sp.symbols('a0 a1 a2 x0 x1 x2'); T=sp.Symbol('T')
@lru_cache(None)
def diag(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return X[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return diag(edge(a,b))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))
rad=48;unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(diag(e))
    assert d==sp.prod(v for v,f in zip(X,seed) if cross(e,f))
    return [(sum(x*y for x,y in zip(u,unit)),int(c)) for u,c in sp.Poly(n,*X).terms()]
def direct(s,p):
    assert 2*sum(p)+2<rad
    M={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            P=defaultdict(int)
            for x,y in M.items():
                for v,c in terms(e):P[x+v]+=y*c
            M=P
    return M

def primitive(f):
    a=next(i for i,v in enumerate(f) if v)
    b=max(i for i,v in enumerate(f) if v)
    d=gcd(*f[a:b+1]);return tuple(v//d for v in f[a:b+1])
@lru_cache(None)
def rr(f):
    if len(f)<=2:return True
    if len(f)==3:return f[1]**2>=4*f[0]*f[2]
    P=sp.Poly.from_list(list(reversed(f)),gens=T)
    return sum(m*Q.count_roots(-sp.oo,0) for Q,m in P.sqf_list()[1])==P.degree()
stats=Counter();obs={};best=None
for s in subs:
    if config(s,(1,)*len(s))[3]!='FLF':continue
    for scheme in (0,1):
        p=tuple(1+(2*i+1)%3 if scheme==0 else (3 if e in walk else 1)
                for i,e in enumerate(s))
        if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
        N,L,W,_=config(s,p);P=direct(s,p);den=tuple(
            sum(v for e,v in zip(s,p) if cross(e,f)) for f in seed)
        roots={u-u//unit[4]%rad*unit[4] for u in P}
        used=set();cache={};stats['products']+=1
        for root in sorted(roots):
            A=tuple(root//w%rad for w in unit)
            h0,h2=A[3],A[5]; k=A[1]-N[1]-h0+h2
            F=layer(*N,L[1],h0,h2)
            if (h0,h2) not in used:
                used.add((h0,h2));stats['joint load/mark layers']+=1
                for label,grid in [('nonnegative',(0,1,3)),('signed',(-3,-1,0,1,3))]:
                    fail=next(((x,y,d) for x in grid for y in grid if (d:=ray(F,x,y))<0),None)
                    if fail:
                        stats[label+' joint Rayleigh obstructions']+=1
                        if label not in obs or len(F)<len(obs[label][-1]):
                            obs[label]=(s,p,h0,h2,fail,sorted(F.items()))
            key=h0,h2,k
            if key not in cache:
                stripped=[0]*(N[0]+N[1]+1)
                for (q,o),v in F.items():stripped[q]+=v*C(o,k)
                cache[key]=stripped
                stats['distinct k-sections']+=1
                if not rr(primitive(stripped)):
                    stats['nonreal k-sections']+=1
                    obs.setdefault('nonreal section',(s,p,key,stripped))
            row=[]
            for q,v in enumerate(cache[key]):
                m=C(W[0]+N[2]+N[0]-h0,A[0]-N[0]-h2+q)*C(
                    W[2]+N[1]+N[2]-h2,A[2]-N[2]-q+h0)
                row.append(m*v)
            assert row==[P.get(root+q*unit[4],0) for q in range(len(row))]
            stats['whole Ptolemy rows']+=1
            for i in range(1,len(row)-1):
                l,m,r=row[i-1:i+2]
                if not l*r:continue
                ctr=tuple((root+i*unit[4])//d%rad-z for d,z in zip(unit,den))
                if m*m<l*r:
                    print("PTOLEMY VIOLATION",seed,s,p,seed[4],ctr,(l,m,r),flush=True);raise SystemExit
                stats['Laurent triples']+=1
                if best is None or m*m*best[1]<best[0]*l*r:best=(m*m,l*r,s,p,ctr,(l,m,r))
print("FLF positive mark lift:",dict(stats))
print("Smallest exact obstructions, if any (not Laurent violations):",obs)
print("Minimum actual M^2/LR",Fraction(*best[:2]),"support,powers,35-center,triple",best[2:])
```
