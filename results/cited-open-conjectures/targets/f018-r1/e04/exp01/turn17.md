```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from fractions import Fraction

# Sum the labeled copies across deficient fibers. This tests an all-powers
# certificate for BOTH remaining A4 directions, including mixed
# decorated/undecorated copies; no bulk multiplicity is fixed in the identity.
T=((0,2),(0,3),(0,5),(3,5))
bd={(0,6)}|{(i,i+1) for i in range(6)}
zero=(0,)*4
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
@cache
def ex(x):
    if x in bd:return {zero:1}
    if x in T:return {tuple(int(x==y) for y in T):1}
    a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
    arc=lambda u,v:tuple(sorted((u,v)))
    P=Counter()
    for u,v in ((arc(a,b),arc(c,d)),(arc(a,d),arc(b,c))):
        for f,l in ex(u).items():
            for g,r in ex(v).items():
                P[tuple(f[i]+g[i]-(i==j) for i in range(4))]+=l*r
    return P

# In numerator coordinates a,b,c,d put t=1+b.
# L0=b+c+ad, L1=(b+c)t+ad; K0=c+a(b+d), K1=ct+a(b+d).
# S=b+c+d and H=t. L1 and K0 cross, so their powers i,v satisfy i*v=0.
arcs=((2,4),(1,4),(2,6),(1,6),(4,6),(1,3))
num=[];den=[]
for x in arcs:
    P=ex(x)
    D=tuple(-min(f[k] for f in P) for k in range(4));den.append(D)
    num.append({tuple(a+b for a,b in zip(f,D)):c for f,c in P.items()})
assert cross(arcs[1],arcs[2])

# x=b/c, y=b/d, z=b, t=1+z, r=ad/c.
# With powers (u,i,v,k,s,h), strip c^N (cd/b)^s, N=u+i+v+k.
# The resulting polynomial Q is
# (x+y+xy)^s t^h (1+x+r)^u ((1+x)t+r)^i
#                       (1+r(1+y))^v (t+r(1+y))^k.
#
# For c-rows, fix r^A y^p and substitute y=w/(1+x), r=(1+x)q.
# Z=1+x+w. The result is (1+x)^(u+i-A+p) t^h times
# [w^p](x+w)^s F, where
# F=[q^A](1+q)^u(t+q)^i(1+Zq)^v(t+Zq)^k.
#
# For d-rows, fix r^A x^p and substitute x=w/(1+y), r=q/(1+y).
# Z=1+y+w. The result is (1+y)^(A-u-i+p) t^h times
# [w^p](y+w)^s G, where
# G=e_(N-A)(Z repeated u, Zt repeated i, 1 repeated v, t repeated k).
#
# Here are the four stability certificates. Brackets indicate repetitions.
# F, v=0: t^(i+k-A) e_A(t[u],1[i],Z[k]).
# F, i=0: t^k Z^A e_A((1/Z)[u],1[v],(1/t)[k]).
# G, i=0: e_(N-A)(Z[u],1[v],t[k]).
# G, v=0: (Zt)^(N-A) e_(N-A)((1/t)[u],1[i],(1/Z)[k]).
#
# Elementary symmetric polynomials are real stable. Reciprocals of
# upper-half-plane arguments are BOTH in the lower half-plane, which
# also gives nonvanishing by conjugation; constants 1 follow by closure.
# Monomial factors and possible stable denominators do not introduce
# upper-half-plane zeros. Coefficient extraction in w preserves stability.
# At fixed b exponent the remaining two exponents (x,z or y,z) have
# fixed sum. A homogeneous component of a nonnegative real stable
# polynomial is real stable (homogenize and extract). Its coefficients
# form a log-concave row. This applies to every admissible power tuple.

@cache
def elementary(counts,r):
    return tuple((a,b,r-a-b,comb(counts[0],a)*comb(counts[1],b)*comb(counts[2],r-a-b))
                 for a in range(min(r,counts[0])+1)
                 for b in range(min(r-a,counts[1])+1)
                 if 0<=r-a-b<=counts[2])

def factor_table(pow,A,j):
    u,i,v,k,s,h=pow; N=u+i+v+k
    assert not i*v
    F=Counter()  # (degree of Z, degree of t)
    if j==2 and not v:
        for a,b,c,m in elementary((u,i,k),A):F[c,i+k-A+a]+=m
    elif j==2:
        for a,b,c,m in elementary((u,v,k),A):F[A-a,k-c]+=m
    elif not i:
        for a,b,c,m in elementary((u,v,k),N-A):F[a,c]+=m
    else:
        for a,b,c,m in elementary((u,i,k),N-A):F[N-A-c,N-A-a]+=m
    assert all(min(f)>=0 for f in F)
    return F

def rebuild(pow,j):
    u,i,v,k,s,h=pow;N=u+i+v+k;L=u+i
    P=Counter()
    for A in range(N+1):
        F=factor_table(pow,A,j)
        for (D,E),multiplicity in F.items():
            for from_s in range(s+1):
                for from_Z in range(D+1):
                    p=from_s+from_Z
                    ext=(L-A+p if j==2 else A-L+p)
                    degree=ext+D-from_Z
                    assert degree>=0
                    scale=multiplicity*comb(s,from_s)*comb(D,from_Z)
                    for q in range(degree+1):
                        ix=s-from_s+q
                        X,Y=(ix,p) if j==2 else (p,ix)
                        for Z in range(h+E+1):
                            f=(A,X+Y+Z-s,N-A+s-X,A+s-Y)
                            assert min(f)>=0
                            P[f]+=scale*comb(degree,q)*comb(h+E,Z)
    return P

@cache
def literal(pow):
    if not any(pow):return {zero:1}
    i=next(i for i,k in enumerate(pow) if k)
    prev=tuple(k-(i==j) for j,k in enumerate(pow))
    P=Counter()
    for f,l in literal(prev).items():
        for g,r in num[i].items():
            P[tuple(a+b for a,b in zip(f,g))]+=l*r
    return P

# These are exactly the ten support/directions left after the previous
# 11 permanent certificates. Check polynomial identities, not only minors.
supports=((1,3,4),(0,3,4),(1,3,4,5),(0,1,3,4),(0,2,3,4))
tested=0;cnt=Counter();worst={}
for S in supports:
    assert not any(cross(arcs[a],arcs[b]) for a,b in combinations(S,2))
    for powers in product(range(1,5),repeat=len(S)):
        if sum(powers)>10:continue
        p=tuple(powers[S.index(i)] if i in S else 0 for i in range(6))
        P=literal(p); tested+=1
        shift=tuple(sum(k*d[i] for k,d in zip(p,den)) for i in range(4))
        for j in (2,3):
            assert rebuild(p,j)==P
            for f,l in P.items():
                m=tuple(a+(i==j) for i,a in enumerate(f))
                e=tuple(a+2*(i==j) for i,a in enumerate(f))
                if e not in P:continue
                mid,r=P.get(m,0),P[e];assert mid*mid>=l*r
                cnt[j]+=1
                if j not in worst or mid*mid*worst[j][1]<worst[j][0]*l*r:
                    worst[j]=(mid*mid,l*r,p,tuple(a-b for a,b in zip(m,shift)),(l,mid,r))
print("A4 previously unresolved exact support/directions covered by the four identities:",2*len(supports))
print("literal Ptolemy products",tested,"whole-dictionary equality checks",2*tested,
      "positive-endpoint triples",dict(cnt))
for j,(a,b,p,center,triple) in sorted(worst.items()):
    print("sample minimum",T[j],Fraction(a,b),"powers",
          [(x,k) for x,k in zip(arcs,p) if k],"Laurent center",center,"triple",triple)
print("A4 exact-support/directions: 1379 by segment splitting, 11 earlier permanent,"
      " 10 by these homogeneous stable slices; total",1379+11+10)
```
