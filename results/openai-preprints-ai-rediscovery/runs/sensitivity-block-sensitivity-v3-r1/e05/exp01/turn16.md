```python
from collections import Counter
from fractions import Fraction as F

def rank(xs):
    piv = {}
    for a in xs:
        while a:
            j = a.bit_length()
            if j not in piv:
                piv[j] = a
                break
            a ^= piv[j]
    return len(piv)

def span(xs):
    H = {0}
    for a in xs:
        if a not in H:
            H |= {b^a for b in H}
    return H

def profiles(r,u0,Q):
    units = [1<<i for i in range(r)]
    choices = sorted((i for i in range(1,1<<r) if i.bit_count()>1),
                     key=lambda a:(a.bit_count(),a))
    coords = {a:tuple(i for i in range(r) if a>>i&1) for a in choices}
    for W in range(2*Q-u0+1, 3*r+1):
        for H in range(max(0,2*W-4*r), min(r,W//2)+1):
            if W-2*H+2<=Q: continue
            for du in range(H+1):
                for su in range(r-du+1):
                    U = [2]*du+[1]*su+[0]*(r-du-su)
                    left = W-sum(U)
                    if left<2*(H-du) or 2*left>3*r-sum(U): continue
                    cols = [(a,m) for a,m in zip(units,U) if m]
                    deg = U.copy()
                    def extend(start,left,doubles):
                        if left==0:
                            if doubles==0 and rank(a for a,m in cols)==r and \
                               rank(a for a,m in cols if m==2)==H:
                                yield W,H,tuple(cols)
                            return
                        slack=3*r-sum(deg)-2*left
                        for z in range(start,len(choices)):
                            a=choices[z]; J=coords[a]
                            if len(J)-2>slack: break
                            for m in (1,2):
                                if m>left or doubles<(m==2) or left-m<2*(doubles-(m==2)):
                                    continue
                                if m*(len(J)-2)>slack or any(deg[j]+m>3 for j in J):
                                    continue
                                for j in J: deg[j]+=m
                                cols.append((a,m))
                                yield from extend(z+1,left-m,doubles-(m==2))
                                cols.pop()
                                for j in J: deg[j]-=m
                    yield from extend(0,left,H-du)

# For an arbitrary shift a take h = g - T_a g, with g the 0/1
# indicator. Translation commutes with L and T_a is self-adjoint:
# <h,Lh> = 2<h,Lg> <= (u0+u1)||h||^2, by the differing pairs.
# If a annihilates all Fourier modes of cut < K=(u0+u1)/2, this
# forces every coefficient of h at cut > K to vanish. Consequently
# any nonzero Fourier mode of g of cut > K belongs to the span of
# the *strictly* cheap characters. This uses all shifts, not just
# those occurring as columns, and does not assume a balanced table.
#
# In the concrete input cube a character b has ordinary real
# polynomial degree cut(b). For an active coordinate of type a,
# g|_{i=1}-g|_{i=0} is nonzero and has degree at most d_a-1, where
# d_a is the maximum degree of the surviving modes with b.a=1.
# Its support fraction is at least 2^{1-d_a}: condition on coordinates
# outside a maximum-degree monomial; the top coefficient cannot vanish.
# Independently, if there are L surviving odd modes, the support
# fraction is at least 1/L by Cauchy-Schwarz and Parseval.
# Sum these lower bounds and compare against mean sensitivity, at most
# 2*u0*u1/(u0+u1) by counting the two ends of the crossing edges.

for u0,u1,Q in [(2,4,8),(3,3,9)]:
    hist=Counter()
    residual=Counter()
    first=None
    worst=None
    r=7
    for W,H,cols in profiles(r,u0,Q):
        types=[a for a,m in cols]
        mass=[m for a,m in cols]
        odd=lambda b,a: (a&b).bit_count()%2
        cut=[sum(m for a,m in cols if odd(b,a)) for b in range(1<<r)]
        cheap=[b for b,c in enumerate(cut) if 2*c<u0+u1]
        exceptional=span(cheap)
        spec=[b for b,c in enumerate(cut) if 2*c<=u0+u1 or b in exceptional]
        assert rank(spec)==r
        bound=F(0)
        for a,m in cols:
            deg=[cut[b] for b in spec if odd(b,a)]
            assert deg
            bound+=m*max(F(1,1<<(max(deg)-1)),F(1,len(deg)))
        hist[W,H,rank(cheap)]+=1
        if worst is None or bound<worst[0]: worst=(bound,W,H,cols)
        if bound<=F(2*u0*u1,u0+u1):
            residual[W,H,rank(cheap)]+=1
            if first is None: first=(bound,cols)
    print("caps",(u0,u1),"profile counts by W,H,strict rank",sorted(hist.items()),
          "remaining",sorted(residual.items()),"minimum lower bound",worst,
          "first unresolved",first,flush=True)
```
