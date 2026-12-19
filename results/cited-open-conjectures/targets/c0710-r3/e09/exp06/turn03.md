```python
from fractions import Fraction as F
from collections import Counter
from math import prod

# Write s=S/U in primitive projective coordinates. All six seed terms
# are squares only if the six (S-eU)/(5-e) share a local squareclass.
branch = (-15, -10, -7, 7, 10, 15)
E = [(-200,-75,-24), (196,441,900)]

def val(a,p):
    if not a: return 1000000
    v=0
    while a%p==0:
        a//=p
        v+=1
    return v

def compatible(S,U,p,n):
    classes=set()
    for e in branch:
        t=S-e*U
        k=val(t,p)
        # Discard unknown components, never a projective residue disk.
        if k+(3 if p==2 else 1)>n: continue
        d=5-e
        j=val(d,p)
        m=8 if p==2 else p
        unit=(t//p**k)*pow(d//p**j,-1,m)%m
        c=unit if p==2 else pow(unit,(p-1)//2,p)
        classes.add(((k-j)%2,c))
    return len(classes)<=1

def height_const(S,U,p,n):
    # C_p = lambda_1-lambda_2+2*v_p(s), in units of log_13(p).
    # At 2 use the unit twists x -> -x, then x_twisted=r+4z,
    # r=24,-196. The new models have a1=1 and (a2,a4)=
    # (-57,561),(237,10780). Both coordinate changes subtract 2
    # from lambda. Model 1 is good; model 2 has v(Delta)=4.
    if p==2:
        if S%2 and U%2:
            # z1=(s^2-49)/4 integral, v(z2)=1. For model 2,
            # duplication has common valuations 2,4,0 thereafter:
            # delta1=(z^2-10780)^2, delta2=4z^3+949z^2+43120z.
            return F(3,4)
        return F(2)
    # At odd multiplicative primes with root separation p^m, the
    # I_(2m) correction is r(2m-r)/(2m) for
    # r=clamp(v(x-e),0,m), with e in the unique colliding pair.
    h=2*min(val(210,p),val(S,p))
    if n<=val(210,p): return None
    for i,roots in enumerate(E):
        pairs=[(e,val(e-f,p)) for j,e in enumerate(roots) for f in roots[j+1:] if (e-f)%p==0]
        if not pairs: continue
        assert len(pairs)==1
        e,m=pairs[0]
        if i==0: num,den= ((25-e)*U*U-S*S), U
        else: num,den= (44100*U*U-e*S*S), S
        if den%p and n>=m:
            r=min(val(num,p),m)
        elif i==0 and U%p==0:
            r=0
        elif i==1 and S%p==0:
            b=val(210,p)
            if val(S,p)>b and n>b:
                r=0
            elif val(S,p)<n and n>=2*val(S,p)+m:
                r=max(0,min(val(num,p)-2*val(S,p),m))
            else: return None
        else: return None
        h+=(1 if i else -1)*F(r*(2*m-r),2*m)
    return F(h)

CS={}
for p in (2,3,5,7,11,17):
    # First chart S=t, U=1; second chart S=1, U=t with p|t.
    stack=[(t,1,False) for t in range(p)]+[(0,1,True)]
    accepted=Counter()
    sample={}
    rejected=Counter()
    while stack:
        t,n,rev=stack.pop()
        S,U=(1,t) if rev else (t,1)
        if not compatible(S,U,p,n):
            rejected[n]+=1
            continue
        c=height_const(S,U,p,n)
        # Check two extra unit digits at small primes for seed obstructions.
        if c is not None and n>={2:5,3:4,5:4,7:3,11:2,17:2}[p]:
            accepted[c]+=1
            sample.setdefault(c,(S,U,n))
            continue
        assert n<12,(p,t,n,rev)
        stack.extend((t+j*p**n,n+1,rev) for j in range(p))
    CS[p]=sorted(accepted)
    base=height_const(5,1,p,20)
    assert base in accepted
    print("place, base, allowed constants (disk counts), representatives:",
          p,str(base),{str(k):v for k,v in sorted(accepted.items())},
          {str(k):v for k,v in sorted(sample.items())})
print("upper bound on number of height targets:",prod(map(len,CS.values())))

p=13
for roots in E:
    N=1+sum(sum(1 for y in range(p) if (y*y-prod(x-e for e in roots))%p==0) for x in range(p))
    print("roots, #E(F13), trace, ordinary:",roots,N,14-N,(14-N)%13!=0)
    # Rank-one calibrating points; no saturation needed for heights.
    x,y=(0,600) if roots==E[0] else (1764,42336)
    A=-sum(roots)
    B=sum(roots[i]*roots[j] for i in range(3) for j in range(i))
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        u,v=P
        z,w=Q
        if u==z and v==-w:return None
        m=F(3*u*u+2*A*u+B,2*v) if u==z else F(w-v,z-u)
        a=m*m-A-u-z
        return a,m*(u-a)-v
    k=N
    R=None
    Q=(F(x),F(y))
    while k:
        if k&1:R=add(R,Q)
        k//=2
        if k:Q=add(Q,Q)
    assert R is not None
    t=-R[0]/R[1]
    print("v13(t(#E*marked)):",val(t.numerator,13)-val(t.denominator,13))
```
