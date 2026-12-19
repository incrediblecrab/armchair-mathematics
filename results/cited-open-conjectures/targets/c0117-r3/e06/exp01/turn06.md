```python
from fractions import Fraction as Q
from functools import cache
from math import comb, prod

# Seek a uniform two-parameter certificate, not additional finite rows.
# Put a=s-k, b=a+1. Claim: if a+2<=u^4 and k>=64u^3, all three
# adjacent comparisons are strictly positive whenever their entries exist.
# This includes a/k unbounded. Use the branching identities from turn 4:
# U=E[h^2]=b*A(s+1,k)/((s+1)^2*A(s,k)), L=E[h*(s+1+k*H)].

def intervals(k,a,u):
    b = a+1
    assert b <= u**4
    t = a if k >= 64*u**4 else min(a,8*u*u)
    assert k >= max(2,2*t)
    # Good event: width and height of nu are <=t, so |c| and all child
    # contents are <=t. If t<a, ordinary Plancherel's bad probability
    # is <=2*binom(a,t+1)/(t+1)! <=2*4^(-t-1), since t>=8*sqrt(a).
    # In the tilted law the weight R^2<=1, and on good shapes
    # R^2 >= (1-1/(k+1-t))^(2a) >= 2^(-8a/k).
    # Thus tilted bad probability <=2^(-t), since 8a/k<=t.
    p = Q(0) if t==a else Q(1,1 << min(t,8*(2*k+b).bit_length()))
    hlo,hhi = Q(k-t,k+1-t),Q(k+t,k+1+t)
    Hlo = max(0,1-Q(b,(k-t)**2))
    Hhi = min(1,1-Q(b,(k+t)**2)+Q(comb(b,2),(k+t)**4))
    Ulo,Uhi = (1-p)*hlo**2,(1-p)*hhi**2+p
    Llo = (1-p)*hlo*(k+b+k*Hlo)
    Lhi = (1-p)*hhi*(k+b+k*Hhi)+p*(2*k+b)
    return Ulo,Uhi,Llo,Lhi

# Independent hook counts for checking the intervals against the definitions.
@cache
def parts(a):
    if not a:
        return ((),)
    return tuple((j,)+v for j in range(1,a+1) for v in parts(a-j)
                 if not v or v[0]<=j)

@cache
def f(v):
    if not v:
        return 1
    return sum(f(v[:i]+((x-1,) if x>1 else ())+v[i+1:])
               for i,x in enumerate(v) if i+1==len(v) or x>v[i+1])

@cache
def A(k,a):
    total = 0
    for v in parts(a):
        if v and v[0]>k:
            continue
        dim = comb(k+a,a)*f(v)*prod((Q(k+i-x,k+i) for i,x in enumerate(v,1)),
                                    start=Q(1))
        assert dim.denominator==1
        total += dim.numerator**2
    return total

checked = 0
for a in range(15):
    u = next(i for i in range(1,10) if i**4>=a+2)
    for k in (2*a+2,2*a+3,64*u**3,64*u**4+1):
        Ulo,Uhi,Llo,Lhi = intervals(k,a,u)
        U = Q((a+1)*A(k,a+1),(k+a+1)**2*A(k,a))
        L = Q(A(k,a+1)-A(k-1,a+1),A(k,a))
        assert Ulo<=U<=Uhi and Llo<=L<=Lhi
        checked += 1
print("Direct hook checks of both intervals:",checked)

# Universal error arithmetic. Set h0=1-1/k and Phi=2(k-1)+b*h0^2.
# On the good event |h-h0|<=2(t+1)/k^2. Telescoping the product for H
# against (1-1/k^2)^b gives |H-(1-b/k^2)|<=10bt/k^3+b^2/(2k^4).
# Hence |L-Phi| <= 4(t+1)/k +12b(t+1)/k^2 + b^2/(2k^3)+(2k+b)p_bad;
# b|U-h0^2| <= 4b(t+1)/k^2 + b*p_bad.
# In the small-k branch t+1<=min(u^4,9u^2)<=3u^3; in the large-k branch
# t+1=b<=k/64. Thus (t+1)/k<=3/64 and b(t+1)/k^2<=9/64^2 in both.
# A nonzero tail requires u>=3 and k<64u^4; 2^(8u^2)>=2^24*u^4.
eL = Q(12,64)+Q(108,64**2)+Q(1,2*64**3)+Q(129,2**24)
eU = Q(36,64**2)+Q(1,2**24)
assert eL < Q(1,4) and eU < Q(1,100)
# Phi increases by h0^2 in size and by >=1 in column.
# The normalized TP2 margin is b*U(k+1,a-1)-(b-1)*U(k,a).
# Its reference margin is >=h0^2; rescaling the two errors costs <=3eU.
margins = (Q(63,64)**2-2*eL,1-2*eL,Q(63,64)**2-3*eU)
assert min(margins)>0
print("Uniform error bounds (L, b*U):",eL,eU)
print("Uniform lower margins (size L, column L, normalized TP2):",*margins)

print("Boundary family k=64*u^3, a=u^4-2; certified lower margins,"
      " each rounded DOWN to millionths:")
for u in (2,8,64,128,1000,10**6):
    k,a = 64*u**3,u**4-2
    b = a+1
    Ulo,Uhi,Llo,Lhi = intervals(k,a,u)
    _,_,Lsize,_ = intervals(k,a+1,u)
    Ucol,_,Lcol,_ = intervals(k+1,a-1,u)
    gaps = (Lsize-Lhi,Lcol-Lhi,b*Ucol-(b-1)*Uhi)
    assert min(gaps)>0
    print("u =",u,"s =",k+a,"k =",k,"lower margins x 10^6:",
          *(z*10**6//1 for z in gaps))
```
