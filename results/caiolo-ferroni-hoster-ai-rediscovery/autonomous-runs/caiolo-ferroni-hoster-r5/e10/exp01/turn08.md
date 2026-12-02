```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb

# Stress the weighted rank-j average with a nonmodular interface:
# truncate PG(a-1,q) square PG(b-1,s) to rank R. The untruncated
# rank on (X,Y) is min(rk(X)+|Y|, a+rk(Y)). Unlike a direct sum,
# a lower interval can contain a large Boolean part even when the
# upper interval meets the entire projective second factor.
@cache
def ga(n,k,q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return ga(n-1,k-1,q) + q**k*ga(n-1,k,q)

def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def pts(h,s):
    return (s**h-1)//(s-1)

@cache
def extension(b,s,h,t,H,T):
    # Number of size-T, rank-H supersets of a fixed size-t, rank-h Y.
    # Invert over the subspaces containing span(Y); no orbit
    # transitivity on dependent sets Y is being assumed.
    if H<h or T<t or T-t<H-h:
        return 0
    z = sum(ga(H-h,k-h,s)*(-1)**(H-k)*s**comb(H-k,2)
            *choose(pts(k,s)-t,T-t) for k in range(h,H+1))
    return ga(b-h,H-h,s)*z

def incidence(a,b,q,s,R):
    types=[]
    for f in range(a):
        for h in range(b+1):
            for t in range(h,min(pts(h,s),R-1-f,h+a-f-1)+1):
                types.append((f+t,f,h,t))
    # f=a, t=-1 denotes the whole first geometry and a flat of rank h.
    types += [(a+h,a,h,-1) for h in range(b+1) if a+h<R]
    types=sorted(types)+[(R,-1,-1,-1)]
    n=len(types)
    below=[[] for _ in types]
    for v,(k,f,h,t) in enumerate(types[:-1]):
        for w in range(v+1,n):
            K,F,H,T=types[w]
            if K==k:
                continue
            if F<0:
                u=1
            elif H<h or F<f:
                continue
            elif F==a:
                u=ga(b-h,H-h,s)
            else:
                u=ga(a-f,F-f,q)*extension(b,s,h,t,H,T)
            assert u>=0
            if u:
                below[w].append((v,u))
    return types,below

def weighted(types,below):
    ranks=[v[0] for v in types]
    R=ranks[-1]
    n=len(types)
    # m_T[v] sums signed flags terminating at ANY flat of this type.
    # Multiplication on the right by the compressed zeta matrix is
    # valid since its entries count upper flats per fixed lower flat.
    # In particular no homogeneity of the lower intervals is needed.
    up=[0]*n
    up[-1]=1
    for v in reversed(range(n)):
        for f,u in below[v]:
            up[f]-=u*up[v]
    down=[1]+[0]*(n-1)
    for v in range(1,n):
        down[v]=-sum(w*down[f] for f,w in below[v])
    assert down[-1]==up[0]
    A=abs(up[0])
    B=[sum(abs(x*y) for k,x,y in zip(ranks,down,up) if k==i) for i in range(R+1)]
    M={}
    details={}
    for i in range(1,R-3):
        row=[0]*n
        for v,k in enumerate(ranks):
            if k<i:
                continue
            row[v]=down[v] if k==i else -sum(w*row[f] for f,w in below[v])
        assert abs(row[-1])==B[i]
        for j in range(i+2,R-1):
            flatids=[v for v,k in enumerate(ranks) if k==j]
            Bij=sum(abs(row[v]*up[v]) for v in flatids)
            m=B[i]*B[j]-A*Bij
            M[i,j]=(m,Bij)
            if m<0:
                vals=[(types[v],abs(up[v])*(B[i]*abs(down[v])-A*abs(row[v])))
                      for v in flatids]
                assert sum(x for t,x in vals)==m
                details[i,j]=vals
    g1=sum(x-A for x in B[1:R-1])
    g2=sum(Bij-B[i]-B[j]+A for (i,j),(m,Bij) in M.items())
    return A,B,M,details,g1,g2

best,errors,badD={},{},{}
counts={}
for R in (5,6,7,8,9,10):
    for a in range(2,min(R+1,8)):
        for b in range(2,min(R+1,8)):
            if not (R<=a+b<=R+3):
                continue
            scales=((2,2),(2,5),(5,2),(2,101),(101,2),(5,101),(101,5),
                    (31,31),(11,121),(121,11),(7,343),(343,7),
                    (3,3**9),(3**9,3),(1009,1009**2),(1009**2,1009))
            for q,s in scales:
                pars=(a,b,q,s,R)
                typ,z=incidence(*pars)
                A,B,M,tr,g1,g2=weighted(typ,z)
                counts[R]=counts.get(R,0)+1
                for (i,j),(m,Bij) in M.items():
                    key=(R,i,j)
                    score=Fraction(m,B[i]*B[j])
                    if key not in best or score<best[key][0]:
                        best[key]=(score,pars,A,B[i],B[j],Bij)
                    if m<0:
                        if key not in errors or score<errors[key][0]:
                            errors[key]=(score,pars,A,B[i],B[j],Bij,tr[i,j],g1,g2)
                if R<=6 and g1*g1<4*A*g2:
                    badD[pars]=(A,g1,g2,g1*g1-4*A*g2)
    key=min((k for k in best if k[0]==R),key=lambda k:best[k][0])
    score,pars,A,bi,bj,bij=best[key]
    print("rank",R,"tested",counts[R],"negative-pair positions",
          sum(k[0]==R for k in errors),"closest position",key[1:],"parameters",pars,
          "relative margin floor times 10^40",score.numerator*10**40//score.denominator,
          flush=True)
    for k in sorted(k for k in errors if k[0]==R)[:2]:
        print("negative aggregate: r,i,j; normalized margin, parameters, A,Bi,Bj,Bij,"
              " rank-j type contributions, g1,g2",k,errors[k],flush=True)
print("negative quadratic discriminants",badD,flush=True)
```
