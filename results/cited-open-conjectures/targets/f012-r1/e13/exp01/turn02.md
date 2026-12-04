```python
from collections import Counter
from math import gcd, lcm

D = (1, 2, 3, 4, 6, 12)
F = {1:(1,-1), 2:(1,1), 3:(1,1,1), 4:(1,0,1),
     6:(1,-1,1), 12:(1,0,-1,0,1)}
phi = {i:len(F[i])-1 for i in D}

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)

def restrict(T, power):
    U = []
    for i in T:
        j = i//gcd(i,power)
        U.extend([j]*(phi[i]//phi[j]))
    return tuple(sorted(U))

def det(T):
    p = (1,)
    for i in T:
        p = mul(p,F[i])
    return p

def multisets(T, cap):
    A = [l for l in D if l>1 and lcm(*(i for i in T if l%i==0))==l]
    def visit(j,left,S):
        if j==len(A):
            if all(sum(l%i==0 for l in S)>=v for i,v in Counter(T).items()):
                yield S
        else:
            l=A[j]
            for n in range(left//l+1):
                yield from visit(j+1,left-n*l,S+(l,)*n)
    return list(visit(0,cap,()))

# Keep the exact positive H6 term when g^2 is fixed-free:
# H2+2H6 >= 2H6 in these four rows, not just >= 0.
for T in [(3,4,4,6,6),(3,4,6,6,6)]:
    U = restrict(T,2)
    assert 1 not in U
    Rmin = min(map(sum,multisets(T,sum(T))))
    for k in (3,5):
        h12,h6 = det(T)[k],det(U)[k]
        h4lo = h12%3
        cap = 10-2*h4lo-4*h12
        lower = Rmin-cap+2*h6
        print("T,k,H12,H6,Rmin,Rcap,#orbit-multisets,Blo",
              T,k,h12,h6,Rmin,cap,len(multisets(T,cap)),lower)
        assert lower>0

# Last fixed-free row. E=Fix(g^2)=Fix(g^4) is the four-copy sign space.
T = (2,2,2,2,3,12)
U6,U3 = restrict(T,2),restrict(T,4)
assert U6.count(1)==U3.count(1)==T.count(2)==4
print("g^2 and g^4 types:",U6,U3)
Q = det(tuple(i for i in U3 if i!=1))
print("order-three determinant on V/E, ascending:",Q)
k=5
h12=det(T)[k]
h4lo=h12%3
cap=10-2*h4lo-4*h12
Slist=sorted(multisets(T,cap),key=lambda S:(sum(S),S))
assert len(Slist)==5
for S in Slist:
    # A carrier of a point in E is stable under both powers. On its
    # independent rays an even g^2-cycle would split under g^4,
    # contradicting equality of the two fixed spaces on its span.
    eligible=[l for l in S if (l//gcd(l,2))%2==1]
    # Project onto E. Every g-orbit projects to {v,-v}, and an
    # odd-length g-orbit projects to zero. The projections must span E.
    rankcap=sum(l%2==0 for l in eligible)
    if rankcap<4:
        print("excluded",S,"projected rank <=",rankcap,"< 4")
        continue
    assert all(l==2 for l in eligible)
    # Here every ray in any carrier over E is pointwise g^4-fixed.
    # The fixed monomial series is therefore the ordinary SR series of
    # the complete four-dimensional subfan on E. Its h-vector is
    # (1,a,b,a,1), with a=#slice rays-4 and b>=a by the sphere g-theorem.
    a=sum(eligible)-4
    h3lo=mul(Q,(1,a,a,a,1))[k]
    lower=sum(S)-cap+2*h3lo
    print("excluded",S,"slice h1 =",a,"H3 >=",h3lo,"B >=",lower,
          "; using only slice h0 gives B >=",sum(S)-cap+2*Q[k])
    assert sum(S)-cap+2*Q[k]>0

# For the fixed-direction branch, short carriers lift from dimensions
# <=9. For the six-cycle line recompute all faithful complements.
def types(d,j=0):
    if not d:
        yield ()
    for n in range(j,len(D)):
        i=D[n]
        if phi[i]<=d:
            for tail in types(d-phi[i],n):
                yield (i,)+tail

for e in (9,10):
    for W in types(e-6):
        if 1 in W or lcm(6,*W)!=12:
            continue
        p=mul((1,0,0,0,0,0,1),det(W))
        v=p[3:e//2+1]
        print("six-cycle line",e,W,"target traces",v)
        assert all(x>=0 or 2*(x%3)+4*x>=0 for x in v)
```
