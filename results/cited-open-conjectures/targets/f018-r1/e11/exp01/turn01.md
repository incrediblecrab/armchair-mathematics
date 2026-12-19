```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
from random import Random
import sympy as S

# New-coordinate order: w,u,v,s,t,e. Power order: 13,35,57,17,37,18.
w,u,v,s,t,e = V = S.symbols("w u v s t e")
J=(1+e)*s+t
Y=e*((1+u)*s+v)
X=e*t*v
Z=(1+e)*v+(1+u)*J
assert S.expand(Y*J-X-e*s*Z)==0
F=(1+u+v,w+Y,J*w+X,(1+e)*(1+v)+u*J,Z,1+v+u*(s+t))
edges=((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
diags=((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
seed=dict(zip(edges,(u*w/v,w,w/v,s*e,e,e*t*v/w)))

@cache
def pt(i,j):
    if i>j: return pt(j,i)
    if j==i+1 or (i,j)==(0,8): return S.Integer(1)
    if (i,j) in seed: return seed[i,j]
    for k,l in edges:
        if i<k<j<l or k<i<l<j:
            return S.cancel((pt(i,k)*pt(j,l)+pt(i,l)*pt(j,k))/seed[k,l])
    raise ValueError((i,j))

shifts=[]
for edge,factor in zip(diags,F):
    ratio=S.cancel(pt(*edge)/factor)
    shifts.append(tuple(int(ratio.as_powers_dict().get(x,0)) for x in V))
    assert ratio==S.prod(x**k for x,k in zip(V,shifts[-1]))
print("Ptolemy verified; new-coordinate Laurent shifts:",shifts,flush=True)

def pack(z): return sum(x<<(8*j) for j,x in enumerate(z))
def unpack(k,d): return tuple((k>>(8*j))&255 for j in range(d))
def polynomial(expr):
    return {pack(p):int(c) for p,c in S.Poly(expr,*V).terms()}
bases=list(map(polynomial,F))
def mul(a,b):
    out=defaultdict(int)
    for x,c in a.items():
        for y,d in b.items(): out[x+y]+=c*d
    return out
def expand(factors):
    out={0:1}
    for base,power in factors:
        for _ in range(power): out=mul(out,base)
    return out

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def seed_center(powers,i,load):
    shift=[sum(p*h[j] for p,h in zip(powers,shifts)) for j in range(6)]
    I,U,B,G,T,E=(x+y for x,y in zip((i,*load),shift))
    return (U,I+B,-U-B+T,G,E-G-T,T)

rng=Random(310246)
def test(powers, draws=None):
    A,m,n,B,c,F18=powers
    assert sum(powers)<256
    other=expand((bases[j],powers[j]) for j in (0,3,5))
    bydegree=defaultdict(list)
    for key,hcoef in other.items():
        a,b,g,d,f=unpack(key>>8,5)
        bydegree[b+g+d].append((a,b,g,d,f,hcoef))
    G=A+B+F18

    def terms(i,load):
        a,b,g,d,f=load
        j=i+b+g+d-(c+m+2*n)
        hs=bydegree.get(j,())
        if i<=m:
            k=m-i
            out=[0]*(min(n,i)+1)
            for ah,bh,gh,dh,fh,coef in hs:
                aa,bb,dd,ff=a-ah,b-bh,d-dh,f-fh
                # Extract Y^k Z^(c+r) X^(n-r) (es)^r.
                # Summing the choices of v from Y and Z is Vandermonde.
                h0=c+n-dd
                K=coef*C(k+c+n-bb,aa)*C(h0,ff-k-n)
                if not K: continue
                for r in range(max(0,n-bb,h0-c),len(out)):
                    out[r]+=K*C(c+r,h0)*C(k+h0,bb-n+r)
            return [x*C(n,r)*C(m+n-r,i-r) for r,x in enumerate(out)]
        l=i-m
        out=[0]*(min(m,n-l)+1)
        for ah,bh,gh,dh,fh,coef in hs:
            aa,bb,dd,ff=a-ah,b-bh,d-dh,f-fh
            # Extract J^l Z^(c+r) X^(n-l-r) (es)^r.
            h0=c+n-l-bb
            K=coef*C(h0,aa)*C(c+n-dd,ff-n+l)
            if not K: continue
            for r in range(max(0,h0-c,n-l-dd),len(out)):
                out[r]+=K*C(c+r,h0)*C(c+n-bb,dd-n+l+r)
        return [x*C(m,r)*C(m+n-r,i) for r,x in enumerate(out)]

    if draws is None:
        raw=expand(zip(bases,powers))
        loads=sorted(set(k>>8 for k in raw))
    else:
        raw=None
        choices=[[k>>8 for k,coef in base.items() for _ in range(coef)]
                 for base in bases]
        opts={(j,h):[k>>8 for k,coef in bases[j].items()
                     if (k&255)==h for _ in range(coef)]
              for j in (1,2) for h in (0,1)}
        loads=set()
        for rep in range(draws):
            i=(m if rep%3==0 else rng.randrange(m+1) if rep%3==1
               else rng.randrange(m,m+n+1))
            k=rng.randint(max(0,m-i),min(m,m+n-i))
            l=i-m+k
            groups=[(choices[j],powers[j]) for j in (0,3,4,5)]
            groups += [(opts[1,0],k),(opts[2,0],n-l),(opts[2,1],l)]
            loads.add(sum(rng.choice(vals) for vals,count in groups for _ in range(count)))
        loads=sorted(loads)

    stats=defaultdict(Counter)
    first={}
    best={}
    checked=0
    for key in loads:
        load=unpack(key,5)
        i0=c+m+2*n-sum(load[1:4])
        lo,hi=max(0,i0),min(m+n,i0+G)
        arr={i:terms(i,load) for i in range(lo,hi+1)}
        vals={i:sum(row) for i,row in arr.items()}
        if raw is not None:
            for i in range(m+n+1):
                assert vals.get(i,0)==raw.get((key<<8)+i,0),(powers,load,i)
            checked+=sum(bool(x) for x in vals.values())
        for i in range(lo+1,hi):
            L,M,R=(vals[q] for q in (i-1,i,i+1))
            if not L*R: continue
            side="low" if i<m else "high" if i>m else "cross"
            st=stats[side]
            st["triples"]+=1
            if M*M==L*R: st["equal"]+=1
            if M*M<L*R:
                print("FULL REVERSAL",powers,seed_center(powers,i,load),i,load,(L,M,R),flush=True)
                return False
            ratio=Fraction(M*M,L*R)
            if side not in best or ratio<best[side][0]:
                best[side]=(ratio,i,load,(L,M,R))
            left,mid,right=(arr[q] for q in (i-1,i,i+1))
            def at(k): return mid[k] if k<len(mid) else 0
            diag=Counter()
            for r,x in enumerate(left):
                if not x: continue
                for z,y in enumerate(right):
                    if not y: continue
                    st["pairs"]+=1
                    h=r+z
                    diag[h]+=x*y
                    bound=at(h//2)*at((h+1)//2)
                    if bound<x*y:
                        st["pairFails"]+=1
                        first.setdefault((side,"pair"),(i,load,r,z,bound,x*y,(L,M,R)))
            for h,endpoints in diag.items():
                center=sum(x*at(h-r) for r,x in enumerate(mid) if r<=h)
                st["diagonals"]+=1
                if center<endpoints:
                    st["diagonalFails"]+=1
                    first.setdefault((side,"diagonal"),(i,load,h,center,endpoints,(L,M,R)))
    if raw is not None: assert checked==len(raw)
    print("powers",powers,"loads",len(loads),"direct coefficients checked",checked,flush=True)
    for side in ("low","cross","high"):
        if side in best:
            ratio,i,load,triple=best[side]
            print(side,dict(stats[side]),"min ratio",str(ratio),"at",i,load,
                  "T center",seed_center(powers,i,load),"triple",triple)
    for k,vv in first.items(): print("summand diagnostic",k,vv)
    print(flush=True)
    return True

for powers,draws in [((1,3,4,1,2,1),None),((2,16,19,2,2,1),100),
                     ((1,25,17,1,3,2),100),((2,31,34,2,4,1),100)]:
    if not test(powers,draws): break
```
