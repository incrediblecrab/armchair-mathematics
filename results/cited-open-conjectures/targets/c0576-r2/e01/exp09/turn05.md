```python
from itertools import product, combinations
from fractions import Fraction
from collections import Counter
from math import isqrt, comb

# Close the finite-field gaps below the previous symbolic cutoff q=48.
# Coordinates in these closed boxes are normalized by u and scaled by S.
# Test the Taylor coefficients at s=1/e; e=2 includes half-integral u.
def quadric_cover(q,e):
    S=q*2**20
    n=q*q+1
    N=(q*q*n//2,(q+1)*n,q*q*n//2)
    a=n*S
    b=(q+1)*S
    stack=[((0,0,0,0),(q*S,S,S,(q+1)*S//q))]
    visited=pruned=accepted=0
    worst=None
    while stack and visited<150000:
        lo,hi=stack.pop()
        visited+=1
        v,w=lo[0],hi[0]
        c,C=lo[1:],hi[1:]
        H=[a-j*b-(q+1-j)*v for j in range(3)]
        h=[a-j*b-(q+1-j)*w for j in range(3)]
        if (min(y+q*z for y,z in zip(H,C))<0 or
            c[1]+q*c[0]>w or c[1]+q*c[2]>b or
            (q%2 and max((q+1)*(c[0]+c[2]),4*c[1]+(q-1)*(c[0]+c[2]))>2*w) or
            (not q%2 and max((q+1)*c[1],c[1]+(q//2)*(c[0]+c[2]))>w)):
            pruned+=1
            continue
        def minquad(l,u,h):
            if 2*l>=-h: return l*(l+h)
            if 2*u<=-h: return u*(u+h)
            return (-h*h)//4
        V=max(0,a**3-n*(b**3+q*w**3)-sum(
            k*max(z*z*(3*y+2*q*z) for z in ends)
            for k,y,ends in zip(N,H,zip(c,C))))
        W=3*S*(-2*a*a+n*(b*b+q*v*v)+sum(
            k*minquad(l,u,y) for k,l,u,y in zip(N,c,C,h)))
        X=S*S*(11*a-2*n*(b+q*w)+(2*q-3)*sum(k*z for k,z in zip(N,c)))
        K=V+e*W+e*e*X-6*(e*S)**3
        if min(K,3*V+2*e*W+e*e*X,3*V+e*W)>=0:
            accepted+=1
            worst=K if worst is None else min(worst,K)
            continue
        i=max(range(4),key=lambda j:(hi[j]-lo[j])*(8,2*q,4,2*q)[j])
        mid=(lo[i]+hi[i])//2
        if mid==lo[i]:
            stack.append((lo,hi))
            break
        L=lo[:i]+(mid,)+lo[i+1:]; U=hi[:i]+(mid,)+hi[i+1:]
        stack.extend(((lo,U),(L,hi)))
    return visited,pruned,accepted,len(stack),Fraction(worst,(e*S)**3) if worst is not None else None

qs=(3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47)
for q in qs:
    e=1+q%2
    res=quadric_cover(q,e)
    print("elliptic q,e,visited,pruned,accepted,pending,Q(1/e) bound",q,e,*res,flush=True)
    if res[3]:
        # Only u=1/2 remains below 1. Then all integral line weights are zero.
        assert e==2
        res=quadric_cover(q,1)
        n=q*q+1; a=n//2; b=(q+1)//2
        half=[]
        for v in range(q//2+1):
            if min(a-j*b-(q+1-j)*v for j in range(3))<0: continue
            V=a**3-n*(b**3+q*v**3)
            if V<=0: continue
            W=-6*a*a+3*n*(b*b+q*v*v)
            X=11*a-2*n*(b+q*v)
            half.append((V+W+X-6)//6)
        print("fallback u>=1",res,"u=1/2 signed chi at t=1",half,flush=True)
        assert not res[3] and min(half,default=0)>=0

# For q>=7 and b_i<=5 every line weight except c_12 vanishes:
# each other type occurs q times in a point-in-plane pencil.
# Certify all remaining field sizes at once, with *no* upper bound on a,t.
# On q>=7 the necessary lower bound for a is affine, so write
# a = p*q+h+w. Use Newton coefficients in q and w on integer rectangles.
pairs=list(combinations(range(4),2))
def differences(xs):
    a=xs[:]; r=[]
    while a:
        r.append(a[0])
        a=[tuple(v-u for u,v in zip(x,y)) for x,y in zip(a,a[1:])]
    return r

def positive_integer_nonnegative(V,W,X,K):
    if (V,W,X)<(0,0,0): return False
    def f(t): return ((V*t+W)*t+X)*t+K
    if f(1)<0: return False
    if V:
        # The sequence can have a second minimum just after the larger
        # root of its forward difference, a quadratic with leading term 3V.
        B=3*V+2*W
        disc=B*B-12*V*(V+W+X)
        if disc<0: return True
        t=max(1,1+(-B+isqrt(disc))//(6*V))
    elif W:
        t=max(1,1+(-(W+X))//(2*W))
    else: return True
    return f(t)>=0

def flag_certificate(b,c,stats,fail):
    slopes=[(0,max(1,*b,c))]+[(b[j]-(c if (i,j)==(0,1) else 0),b[i]) for i,j in pairs]
    p,h=max(slopes)
    def coeff(q,w):
        a=p*q+h+w
        S1,S2,S3=(sum(z**k*q**i for i,z in enumerate(b)) for k in (1,2,3))
        y=a-b[0]-q*b[1]
        return (a**3-S3-c*c*(3*y+2*q*c),
                -6*a*a+3*(S2+c*(c+y)),
                11*a-2*S1+(2*q-3)*c)
    stack=[(7,True,0,True)]
    while stack:
        q,Q,w,U=stack.pop()
        A=[differences([coeff(q+i,w+j) for j in range(4 if U else 1)])
           for i in range(4 if Q else 1)]
        rows=[differences(list(col)) for col in zip(*A)]
        if all(z[0]<=0 for row in rows for z in row):
            stats["V<=0 rectangles"]+=1
            continue
        if all(positive_integer_nonnegative(*z,-6 if i==j==0 else 0)
               for j,row in enumerate(rows) for i,z in enumerate(row)):
            stats["nonnegative rectangles"]+=1
            continue
        if U and w<16 and (not Q or w<=q-7 or q>=60):
            stack.extend(((q,Q,w,False),(q,Q,w+1,True)))
        elif Q and q<60:
            stack.extend(((q,False,w,U),(q+1,True,w,U)))
        else:
            stats["unresolved rectangles"]+=1
            if len(fail)<8: fail.append((b,c,p,h,q,Q,w,U,coeff(q,w)))
stats=Counter(); fail=[]
for b in product(range(6),repeat=4):
    for c in range(min(b[0],b[1])+1):
        stats["(b,c) profiles"]+=1
        flag_certificate(b,c,stats,fail)
print("coordinate flags, every q>=7, max b_i<=5:",dict(stats),"unresolved examples",fail,flush=True)
```
