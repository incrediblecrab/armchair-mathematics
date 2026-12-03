```python
from fractions import Fraction as Q
from collections import Counter
import sympy as S

# Independent Euler check: adjoint on P^3, point jets, then jets along
# each disjoint strict transform of a line through k=b+1 blown-up points.
# Its conormal bundle is O(b)^2, and the adjoint restricts in degree s+2b-2.
def C(t,k):
    return S.prod(t-i for i in range(k))/S.factorial(k)
i,t,b,s = S.symbols("i t b s", integer=True)
jet = S.summation((i+1)*(s+2*b-1+i*b),(i,0,t-2))
assert S.expand(jet-((s+b*t-1)*C(t,2)-b*C(t,3)))==0
q,a,h,j,x,y,z,n,m = S.symbols("q a h j x y z n m",integer=True)
g=q*q+q+1
lines=((q**6,g-1,x,a-g*h),(q*q*(q+1)*g,q*q,y,a-q*q*h-j),
       (1,q,z,a-(q+1)*j))
P=C(a-1,3)-q**4*g*C(h,3)-(q+1)*C(j,3)
V=a**3-q**4*g*h**3-(q+1)*j**3
for count,B,T,ss in lines:
    P-=count*jet.subs({b:B,t:T,s:ss})
    V-=count*(3*ss*T**2+2*B*T**3)
print("Adjoint jet correction:",S.factor(jet))

# Complete the transverse strip omitted by the ray certificate.
# With n=a-z, m=j-z, rows give m>=q²y, n>=(q+1)m,
# n>=q²(h-y)+m and h>=qx+y. Thus n<2q² forces x=y=0,h<=1.
strip={a:n+z,j:m+z,x:0,y:0}
C0=C(n-1,3)-(q+1)*C(m,3)
C1=C(n-1,2)-(q+1)*C(m,2)
assert S.expand(P.subs(strip)-C0-z*C1+q**4*g*C(h,3))==0
assert S.expand(V.subs(strip).subs({n:0,m:0,h:0}))==0
print("Small-strip signed Euler: C0 + z*C1; pure pencil volume: 0")

# Check C0,C1>=0 symbolically at every integer n>=1, n>=(q+1)m.
# For m<k the second binomial is zero; otherwise substitute independent
# nonnegative gaps q-2,m-k,n-(q+1)m and check ordinary monomial coefficients.
Q0,M0,N0=S.symbols("Q0 M0 N0")
for k,ck in ((2,C1),(3,C0)):
    poly=S.Poly((S.factorial(k)*ck).subs(n,(q+1)*m+N0)
                .subs({q:Q0+2,m:M0+k}),Q0,M0,N0)
    assert min(poly.coeffs())>=0
    print("k, positive terms, smallest coefficient:",k,len(poly.terms()),min(poly.coeffs()))

# Rebuild the smallest reported q=2 genuinely split endpoint. Directly
# certify its nefness for every flag, without a numerical solver.
E=frozenset(range(32)); U=frozenset(range(8)); O=frozenset({0})
def ext(W,v):
    return W|frozenset(w^v for w in W)
def dim(W):
    return len(W).bit_length()-1
def rk(W):
    return dim(W)-int(U<=W)
spaces={O}
for d in range(5):
    spaces.update({ext(W,v) for W in spaces if dim(W)==d for v in E-W})
flats=sorted((W for W in spaces if all(rk(ext(W,v))>rk(W) for v in E-W)),
             key=lambda W:(len(W),sorted(W)))
vals={(5,3):23,(3,1):5,(4,3):7,(2,0):2,(2,1):1,(3,3):3}
def height(W):
    return vals.get((dim(W),dim(W&U)),0)
above={A:[B for B in flats if A<B] for A in flats}
mass={}
for A in flats:
    AU=frozenset(v^u for v in A for u in U)
    for B in above[A]:
        inside=(B-A)&AU
        outside=(B-A)-inside
        I,J=len(inside),len(outside)
        T=height(B)-height(A)
        mids=[X for X in above[A] if X<B]
        if I and J:
            lo,hi=None,None
            for X in mids:
                f=Q(len(X&inside),I); e=Q(len(X&outside),J)
                d=f-e; rhs=height(X)-height(A)-e*T
                if d>0: lo=rhs/d if lo is None else max(lo,rhs/d)
                elif d<0: hi=rhs/d if hi is None else min(hi,rhs/d)
                else: assert rhs<=0
            assert lo is None or hi is None or lo<=hi
            w=lo if lo is not None else hi if hi is not None else 0
            block={p:Q(w,I) for p in inside}
            block.update({p:Q(T-w,J) for p in outside})
        else:
            block={p:Q(T,I+J) for p in B-A}
        assert sum(block.values())==T
        assert all(sum(block[p] for p in X-A)>=height(X)-height(A) for X in mids)
        mass[A,B]=block
def flags(A):
    if A==E:
        yield (E,)
    else:
        for B in above[A]:
            for tail in flags(B):
                yield (A,)+tail
totals=Counter()
for chain in flags(O):
    weights={}
    for A,B in zip(chain,chain[1:]):
        weights.update(mass[A,B])
    assert sum(weights.values())==23
    for X in flats[1:-1]:
        if all(X<=B or B<=X for B in chain):
            c=sum(weights[p] for p in X-O)-height(X)
            assert c>=0 and (X not in chain or c==0)
    totals[len(chain)-2]+=1
example={q:2,a:23,h:5,j:7,x:2,y:1,z:3}
print("Split endpoint; flags verified by length:",sorted(totals.items()))
print("Split endpoint (D^3, signed Euler):",V.subs(example),P.subs(example))
```
