```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from time import monotonic

# Test an all-nine-powers factorization suggested by the separated-mode
# dilation. It leaves three left and one right off-z exponents free.
L=((1,7),(2,7),(3,7),(4,6),(4,7))
R=((0,6),(1,6),(2,4),(2,6),(4,6))
E=(1,3,5)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def factorization(m,l,r,i0,j0,G,H):
    a,b,c=m
    u,v,w=l
    U,V,W=r
    alpha=(i0+a-b-c,-u,b+u+v-i0-j0,-c-w-j0,G)
    beta=(-c-W,0,-b-U-V,-H,H)
    F={h:C(c,h)*C(a+c-h,a)*C(u,i0-h)*C(v+h,v-j0)*C(c+w+j0,G+v+h)
       for h in range(c+1)}
    J={j:C(a,b-j)*C(c+W,j)*C(a+j,a)*C(b+U+V,H+V+j)
       for j in range(c+W+1)}
    F={h:x for h,x in F.items() if x}
    J={j:x for j,x in J.items() if x}
    out=Counter()
    for h,x in F.items():
        for j,y in J.items(): out[W-a+h-j]+=x*y
    return alpha,beta,F,J,dict(out)

# Each half is expanded separately, directly from Ptolemy, with z
# retained as an independent coordinate. No face formulas in this step.
def explicit(T,m,loc,left):
    rad=256
    U=tuple(rad**i for i in range(6))
    def mul(P,Q):
        H=Counter()
        for x,a in P.items():
            for y,b in Q.items(): H[x+y]+=a*b
        return H
    @cache
    def arc(a,b):
        if b==a+1: return {0:1}
        if (a,b) in T+((0,7),): return {U[(T+((0,7),)).index((a,b))]:1}
        t,i,j=next((t,i,j) for t,(i,j) in enumerate(T) if a<i<b<j or i<a<j<b)
        i,j,h,k=sorted((a,b,i,j))
        H=mul(arc(i,j),arc(h,k))+mul(arc(i,k),arc(j,h))
        return {x-U[t]:y for x,y in H.items()}
    @cache
    def pw(a,b,n): return mul(arc(a,b),pw(a,b,n-1)) if n else {0:1}
    H={0:1}
    for i,n in zip(E,loc): H=mul(H,pw(i,i+2,n))
    opts=[[mul(pw(0,i,h),pw(i,7,n-h)) for h in range(n+1)] for i,n in zip(E,m)]
    ans=defaultdict(dict)
    for k in product(*(range(n+1) for n in m)):
        P=H
        for opt,n,t in zip(opts,m,k): P=mul(P,opt[t if left else n-t])
        for x,v in P.items():
            dec=[]
            for _ in range(5):
                d=(x+rad//2)%rad-rad//2
                x=(x-d)//rad
                dec.append(d)
            ans[tuple(dec)].setdefault(k,{})[x]=v
    return ans

def check(m,l,r):
    a,b,c=m
    u,v,w=l
    U,V,W=r
    LH=explicit(L,m,l,True)
    RH=explicit(R,m,r,False)
    nrows=nterms=mixed=0
    for alpha,P in LH.items():
        A,B,F,D,G=alpha
        if B!=-u: continue
        i0=A-a+b+c
        j0=b+u+v-F-i0
        if D!=-c-w-j0: continue
        for beta,Q in RH.items():
            H=beta[-1]
            if beta!=(-c-W,0,-b-U-V,-H,H): continue
            row=Counter()
            active=0
            for k,p in P.items():
                if k not in Q: continue
                assert sum(k)==b+c
                active+=1
                wt=C(a,k[0])*C(b,k[1])*C(c,k[2])
                for e,x in p.items():
                    for f,y in Q[k].items(): row[e+f-a-b-c]+=wt*x*y
            al,be,fp,jp,pred=factorization(m,l,r,i0,j0,G,H)
            assert (al,be)==(alpha,beta)
            assert row==pred,(m,l,r,alpha,beta,dict(row),pred,fp,jp)
            nrows+=bool(row)
            nterms+=len(row)
            mixed+=active>=2
    print("all Ptolemy rows on specified faces:",m,l,r,
          "nonempty/mixed/nonzero coefficients",nrows,mixed,nterms,flush=True)
    return nrows,mixed,nterms

# Algebraic check of the underlying Vandermonde collapse before applying
# any local row weights. s,t,y are left first-term choices, s+t+y=b+c.
# After extracting the X exponent in the right half, the unresolved
# selections r obey the first expression below.
def kernel(a,b,c,W,h,j):
    total=0
    for y in range(c+1):
        for t in range(b+1):
            s=b+c-y-t
            pref=C(a,s)*C(b,t)*C(c,y)*C(y,h)*C(s,b-j)
            if not pref: continue
            total+=pref*sum(C(c-y,z)*C(y+W,j-z)*C(c+W+z,z)
                            for z in range(min(c-y,j)+1))
    return total

start=monotonic()
nk=0
for a,b,c,W in product(range(7),repeat=4):
    for h in range(c+1):
        for j in range(c+W+1):
            # Two Vandermonde sums reduce the residual kernel to
            # sum_z C(c-h,z) C(j,z) C(a+c-h+j-z,a-z).
            # This is C(a+c-h,a) C(a+j,a): count an x-subset and a
            # y-subset of two separate ordered lists via the standard
            # generating function for C(n+x,x)C(n+y,y).
            closed=C(c,h)*C(a+c-h,a)*C(a,b-j)*C(c+W,j)*C(a+j,a)
            assert kernel(a,b,c,W,h,j)==closed,(a,b,c,W,h,j)
            nk+=1
print("unweighted kernel coefficients checked",nk,flush=True)

tot=[0]*3
for m,l,r in [((1,1,1),(1,1,1),(1,1,1)),((1,2,2),(1,0,2),(0,1,2)),
              ((2,1,1),(2,1,0),(1,2,0)),((2,2,1),(0,1,1),(1,0,1)),
              ((3,2,1),(1,1,1),(0,1,1)),((2,2,2),(1,2,0),(1,1,2)),
              ((1,0,3),(0,1,2),(2,2,1)),((0,2,2),(2,1,0),(1,1,1))]:
    tot=[x+y for x,y in zip(tot,check(m,l,r))]
print("total",tot,flush=True)

# The two factors are real-rooted, not merely log-concave:
# starting from (1+x)^c or (1+x)^(c+W), multiplier C(N,k+h)
# is [t^(d+k)](1+t)^N t^d P(x/t). The homogenized polynomial is
# real stable; derivatives in t and specialization at 0 preserve it.
# C(N,k-h) is the same rule with k replaced by N-k.
# C(v+h,v-j0) comes from differentiating x^v P(x) v-j0 times,
# then adjusting by a monomial (or it is identically zero).
# C(a+c-h,a) is the reversed rising multiplier C(a+h,a).
# Thus z^(c+W) F(z)J(1/z) has only nonpositive real zeros.
for n in (1,2,3,16,160,1000):
    m=l=r=(n,n,n)
    al,be,F,J,row=factorization(m,l,r,n,0,-n,n)
    assert al==tuple(n*x for x in (0,-1,2,-2,-1))
    assert be==tuple(n*x for x in (-2,0,-3,-1,1))
    seq=[row[q] for q in range(-n,n+1)]
    assert min(seq)>0
    assert all(seq[i]**2*i*(2*n-i)>=seq[i-1]*seq[i+1]*(i+1)*(2*n-i+1)
               for i in range(1,2*n))
    print("dilation",n,"factor supports",(min(F),max(F)),(min(J),max(J)),
          "whole row" if n<=3 else "row length",seq if n<=3 else len(seq),flush=True)
print("seconds",round(monotonic()-start,2))
```
