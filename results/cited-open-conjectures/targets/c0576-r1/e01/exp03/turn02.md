```python
from itertools import combinations_with_replacement
from fractions import Fraction
from functools import reduce
from math import gcd

# Homogeneous outer cone of necessary flag inequalities, in coordinates
# (a,u,v,b0,b1,b2). Compute its rays by exact double description.
def rays_for(q):
    K=q*q+q+1
    rows=[(1,-1,0,0,0,0),(1,0,-1,0,0,0)]
    def lower(i,profiles):
        for p in profiles:
            row=[0]*6
            row[i]=1
            row[3:]=[-x for x in p]
            rows.append(tuple(row))
    lower(1,[(0,q+1,0),(0,q-1,2)])
    lower(2,[(q+1,0,0),(q-2,3,0),(q,0,1),(q-1,1,1)])
    lower(0,[(K,0,0),(q*q,q+1,0),(q*q-q,2*q,1),((q-1)**2,3*q-3,2)])
    for j in range(3):
        row=[1,-j,-(q+1-j),0,0,0]
        row[3+j]=q
        rows.append(tuple(row))
    rays={tuple(int(i==j) for j in range(6)):63^(1<<i) for i in range(6)}
    for ix,row in enumerate(rows,6):
        bit=1<<ix
        vals={r:sum(x*y for x,y in zip(row,r)) for r in rays}
        keep={r:m|(bit if vals[r]==0 else 0) for r,m in rays.items() if vals[r]>=0}
        for r,m in rays.items():
            if vals[r]<=0: continue
            for s,l in rays.items():
                if vals[s]>=0: continue
                common=m&l
                if common.bit_count()<4: continue
                if any(t!=r and t!=s and mt&common==common for t,mt in rays.items()): continue
                v=tuple(vals[r]*y-vals[s]*x for x,y in zip(r,s))
                g=reduce(gcd,v)
                keep[tuple(x//g for x in v)]=common|bit
        rays=keep
    return sorted(rays)

def experiment(q):
    R=rays_for(q)
    K=q*q+q+1
    N=(q+1)*(q*q+1)
    n=( (q*q+1)*K-1-(3*K-6)-2, 3*K-6, 2 )
    S=[tuple(r[0]-j*r[1]-(q+1-j)*r[2] for j in range(3)) for r in R]
    T=[11*r[0]-2*(3*r[1]+(N-3)*r[2])+(2*q-3)*sum(n[j]*r[3+j] for j in range(3)) for r in R]
    # 6P = V + Q + T - 6, with homogeneous parts of degrees 3,2,1.
    # Q2[i,k] is twice the polarization of Q, not a floating-point estimate.
    Q2={}
    for i,k in combinations_with_replacement(range(len(R)),2):
        x,y=R[i],R[k]
        Q2[i,k]=(-12*x[0]*y[0]+6*(3*x[1]*y[1]+(N-3)*x[2]*y[2])
                 +3*sum(n[j]*(S[i][j]*y[3+j]+S[k][j]*x[3+j]+2*x[3+j]*y[3+j]) for j in range(3)))
    threshold=1
    worst=None
    leastV=None
    triples=0
    for i,k,l in combinations_with_replacement(range(len(R)),3):
        triples+=1
        x,y,z=R[i],R[k],R[l]
        abc=x[0]*y[0]*z[0]
        assert abc>0
        V=abc-3*x[1]*y[1]*z[1]-(N-3)*x[2]*y[2]*z[2]
        for j in range(3):
            b,c,d=x[3+j],y[3+j],z[3+j]
            V-=n[j]*(S[i][j]*c*d+S[k][j]*b*d+S[l][j]*b*c+2*q*b*c*d)
        if leastV is None or V*leastV[1]<leastV[0]*abc:
            leastV=(V,abc,(x,y,z))
        # For a slice of height h normalize each ray to have a=1.
        # The following cubic divided by 6abc is its mixed 6P at height h.
        A=6*V
        B=Q2[i,k]*z[0]+Q2[k,l]*x[0]+Q2[i,l]*y[0]
        C=2*(T[i]*y[0]*z[0]+T[k]*x[0]*z[0]+T[l]*x[0]*y[0])
        D=-36*abc
        def good(h):
            return A>=0 and 3*A*h+B>=0 and (3*A*h+2*B)*h+C>=0 and ((A*h+B)*h+C)*h+D>=0
        if threshold is not None and not good(threshold):
            hi=2*threshold
            while hi<10**9 and not good(hi): hi*=2
            if not good(hi):
                threshold=None
            else:
                lo=threshold
                while hi-lo>1:
                    mid=(hi+lo)//2
                    if good(mid): hi=mid
                    else: lo=mid
                threshold=hi
            worst=(x,y,z)
    print("q",q,"rays",len(R),"triples",triples,
          "min mixed V normalized",str(Fraction(*leastV[:2])),
          "certified all a >=",threshold,"threshold witness",worst,flush=True)
    if leastV[0]<=0: print("least V triple",leastV[2],flush=True)

for q in (2,4,8,16,32,64):
    experiment(q)
```
