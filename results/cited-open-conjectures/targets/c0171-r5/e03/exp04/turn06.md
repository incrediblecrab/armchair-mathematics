```python
from math import isqrt
from functools import lru_cache

S = 10**7

@lru_cache(None)
def lo(a):
    return isqrt(S*S//a)

@lru_cache(None)
def hi(a):
    z = lo(a)
    return z + (a*z*z != S*S)

def ceildiv(x,y):
    return -((-x)//y)

# Improve the closed-star contraction screen. Let I=N_G(v), |I|=D,
# H=G/N[v], X=N_H(o), |X|=p, Z=vertices at distance 2 from o.
# A BFS tree of the radius-two ball, extended to a spanning tree,
# gives |B_H(o,2)| <= h(H)+5. Thus |Z|<=M=q+4-p, q=h+2-D.
# If H is an even path then |Z|<=p and X has no internal edges.
@lru_cache(None)
def inside(D,p,L):
    # Guarantee L/S per vertex of I, plus C[b]/S per crossing edge
    # ending at an outside vertex of original degree b. Internal I-I
    # edges give a degree-a end at least 1/(2 sqrt(Da)) in the split.
    # An I vertex with j crossing edges has a-1-j internal I neighbors.
    # For j>0 the tightest per-edge requirement occurs at an endpoint
    # of 1<=j<=min(p,a-1), since the expression is affine in 1/j.
    assert L<=lo(D)
    C = [0]
    for b in range(1,D+1):
        C.append(min(lo(a*b)+((a+1-j)*lo(D*a)-2*L)//(2*j)
                     for a in range(2,D+1) for j in (1,min(p,a-1))))
    return C

def try_price(D,p,E,M,even,L):
    target = 5*S//2-2*lo(2) if even else S
    C = inside(D,p,L)
    # Type (e,b): x in X has degree e in H and b in G.
    # On its k=b-e+1 crossing edges we have already earned k*C[b].
    # Charge P per distinct Z vertex, split across its degree a;
    # doing so costs at most M*P in total. The budget available per
    # non-o edge end at x is J=(T-M*P)/(p*(e-1)), in units of 1/S.
    lower,upper = 0,10**30
    types=[]
    for e in range(1,E+1):
        for b in range(e,D+1):
            k=b-e+1
            T=p*(k*C[b]-hi(p*e))+D*L-target
            if e==1:
                upper=min(upper,T//M)
                if lower>upper: return None
                continue
            d=p*(e-1)
            for a in range(1,E+1):
                # J+P/a must cover loss on an x-z edge.
                rhs=a*(d*(hi(e*a)-lo(b*a))-T)
                slope=d-a*M
                if slope>0: lower=max(lower,ceildiv(rhs,slope))
                elif slope<0: upper=min(upper,rhs//slope)
                elif rhs>0: return None
                if lower>upper: return None
            types.append((e,b,d,T))
    P=lower
    if not even and p>=2:
        for i,(e,b,d,T) in enumerate(types):
            for f,c,d2,T2 in types[:i+1]:
                # J_x+J_y covers the entire loss on an X-X edge.
                if (T-M*P)*d2+(T2-M*P)*d < d*d2*(hi(e*f)-lo(b*c)):
                    return None
    return (L,P)

@lru_cache(None)
def case(D,p,E,M,even):
    for percentage in (100,95,85,75,60,40,20,0):
        L=lo(D)*percentage//100
        cert=try_price(D,p,E,M,even,L)
        if cert is not None: return cert
    return None

def star(D,h):
    q=h+2-D
    for p in range(1,q+3):
        for even in (False,True):
            if even and p>2: continue
            M,E=(p,2) if even else (q+4-p,min(q+2,D))
            if case(D,p,E,M,even) is None:
                return p,E,M,even
    return None

print("old h=15 failures, now:",[(D,star(D,15)) for D in (10,11)])
for h in range(7,41):
    left=[]
    for D in range(9,h+3):
        if D==9 and h>=11: continue  # certified induced-path budget
        failure=star(D,h)
        if failure is not None: left.append((D,failure))
    print("slack",h,"uncertified (D,(p,E,M,even))",left[:6],flush=True)
    if left: break
```
