```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd,isqrt,prod
from collections import Counter,defaultdict
import sympy as s

# Positive controls for the same rank-one-pair test: use pairs contained in
# actual 12- and 11-hit sets. Their known finite slopes MUST be recovered.
def square(x):return x>=0 and isqrt(x)**2==x
def hits(a,q):
    return tuple(i for i in range(57) if square(a+q*i))
def norm(M):
    g=reduce(gcd,M)
    return tuple(x//g for x in M)
def mm(M,N):
    a,b,c,d=M;e,f,g,h=N
    return norm((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
def inv(M):
    a,b,c,d=M
    return norm((d,-b,-c,a))
def ev(M,x):
    a,b,c,d=M
    p,q=(1,0) if x is None else (x.numerator,x.denominator)
    u,v=a*p+b*q,c*p+d*q
    assert u or v
    return F(u,v) if v else None
def size(M):
    a,b,c,d=M
    return max(abs(a)+abs(b),abs(c)+abs(d),abs(d)+abs(b),abs(c)+abs(a))
def height(x):return 1 if x is None else max(abs(x.numerator),x.denominator)
def coord(P):return P[0] if P is not None else None
def on(x,es):
    if x is None:return True
    y=prod(x-e for e in es)
    return square(y.numerator) and square(y.denominator)
def group(P,Q,es):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if y==-w:return None
        m=sum(prod(x-e for j,e in enumerate(es) if j!=i) for i in range(3))/(2*y)
    else:m=(w-y)/(z-x)
    h=m*m+sum(es)-x-z
    return h,m*(x-h)-y
def torsmat(e,es):
    if e is None:return (1,0,0,1)
    return norm((e,prod(e-i for i in es if i!=e)-e*e,1,-e))
models={(4,6):((F(4),F(-8)),576,81),
        (66,69):((F(-33),F(198)),20738916,39601)}
def four(A):
    h=A[0]; i,j,k=(v-h for v in A[1:])
    a,b=k*(j-i),j*(k-i)
    d=next(x for x in range(isqrt(gcd(a,b)),0,-1) if gcd(a,b)%(x*x)==0)
    u,v=a//d**2,b//d**2
    # z = x-u, on E with roots -u,0,v-u; sends the branch h to infinity.
    w=j*k-u*d*d
    return (u,v),norm((w,-h*w-i*j*k,d*d,-h*d*d))
def mulcoords(G,es,n):
    R=None; pts={}
    for m in range(n+1):
        for j,T in enumerate([None]+[(F(e),F(0)) for e in es]):
            pts[coord(group(R,T,es))]=m,j
        R=group(R,G,es)
    return pts

X=s.symbols('X')
def solve(A,B,uv):
    _,MA=four(A); _,MB=four(B)
    u,v=uv;es=(-u,0,v-u);G,lo,hi=models[uv]
    Ts=[torsmat(e,es) for e in [None,*es]]
    # Translate each elliptic point by rational 2-torsion to reduce the
    # height of the comparison matrix. These matrices do not alter solvability.
    _,MA,MB,M=min((size(M),a,b,M) for T in Ts for U in Ts
                  for a in [mm(T,MA)] for b in [mm(U,MB)] for M in [mm(b,inv(a))])
    assert M[0]*M[3]!=M[1]*M[2]
    R=G
    for _ in range(3):R=group(R,R,es)
    hk=height(coord(R)); K=64; lim=size(M)**3*lo*hi; D=0
    while hk**(3*(D+1))<=lo**(D+1)*lim**K:D+=1
    pts=mulcoords(G,es,(D+1)//2)
    unequal={x for x,(m,_) in pts.items() if ev(M,x) in pts and m!=pts[ev(M,x)][0]}
    equal=set()
    a,b,c,d=M
    for e,f,g,h in Ts:
        p=s.Poly((a*X+b)*(g*X+h)-(e*X+f)*(c*X+d),X)
        assert not p.is_zero
        roots={F(int(z.p),int(z.q)) for z in p.ground_roots()}
        if p.degree()<2:roots.add(None)
        equal.update(x for x in roots if on(x,es) and on(ev(M,x),es))
    ts={ev(inv(MA),x) for x in unequal|equal}
    return D,len(unequal),len(equal),ts

def realizations(I,ts):
    for t in ts:
        if t is None:continue
        for sign in (-1,1):
            w=[sign*(i*t.denominator-t.numerator) for i in I]
            if min(w)>=0 and all(square(max(w)*y) for y in w):
                yield t,sign
def windows(I,ts):
    h=min(I);g=reduce(gcd,(i-h for i in I))
    J=tuple((i-h)//g for i in I)
    for t,sign in realizations(I,ts):
        for d in range(1,56//J[-1]+1):
            for j in range(57-d*J[-1]):
                r=j+d*(t-h)/g
                w=max(sign*((j+d*i)*r.denominator-r.numerator) for i in J)
                a=-sign*w*r.numerator;q=sign*w*r.denominator
                H=hits(a,q)
                assert all(j+d*i in H for i in J)
                yield len(H),a,q,H

# Replace the huge 16G certificate by 8G and one small saturation search.
for (u,v),(G,lo,hi) in models.items():
    es=(-u,0,v-u);R=G
    for _ in range(3):R=group(R,R,es)
    hk=height(coord(R)); h=0
    while (h+1)**768<=lo**256*hk**3*hi:h+=1
    p=mulcoords(G,es,3);small={None}
    for d in range(1,isqrt(h)+1):
        for a in range(-h,h+1):
            if gcd(a,d)==1 and square(prod(a-e*d*d for e in es)):
                small.add(F(a,d*d))
    assert small<=p.keys()
    print("Compact generator certificate: (u,v), H(8G), max H of a putative divisor, #small, |m| represented:",
          (u,v),hk,h,len(small),sorted({p[x][0] for x in small}))

for a,q in [(1,24),(49,120)]:
    H=hits(a,q); bkt=defaultdict(list)
    for A in combinations(H,4):
        uv,_=four(A)
        if uv in models:bkt[uv].append(A)
    out=[];unions=set()
    for uv,ls in bkt.items():
        for A,B in combinations(ls,2):
            D,nu,ne,ts=solve(A,B,uv)
            I=tuple(sorted(set(A+B)))
            good=sorted(realizations(I,ts))
            assert (F(-a,q),1) in good
            best=max(windows(I,ts))
            out.append((A,B,uv,D,nu,ne,sorted(map(str,ts)),good,best))
            if I not in unions and len(out)<=12:
                print("Control pair A,B,(u,v),D,#unequal z,#equal z,all t,realized (t,sign),best over all affine embeddings:",
                      out[-1])
            unions.add(I)
    print("Control a,q,indices,eligible four-subsets per model, #pairs, #unions, exact 57-window maxima:",
          a,q,H,{k:len(v) for k,v in bkt.items()},len(out),len(unions),dict(Counter(r[-1][0] for r in out)))
    for row in out:
        if row[-1][0]>12:print("COUNTEREXAMPLE:",row)
```
