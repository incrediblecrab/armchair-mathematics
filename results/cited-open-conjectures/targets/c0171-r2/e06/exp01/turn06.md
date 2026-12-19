```python
from math import isqrt
from collections import Counter
import sympy as sp

# Independent closure attempt for the reduced one-core case: avoid the
# convex-hull computation and the earlier unaudited kernel cutoffs entirely.
# Use the uniform ceiling M < 521/100 for both arm types.
A, B = 521, 100
Q = 10**8
N = 294

# If w=max(0,2r-7), then w^2 <= M*(5w+10e) < 10M(n-D)
# when w>0, where e=n-D-2r+2. This also gives w<sqrt(10M(n-D))
# for w=0. Put alpha=D/n. From n^2<2rDM and 2r<=w+7,
# n < 7M + sqrt(10 M^3 alpha^2(1-alpha) n) < 37+15 sqrt(n).
# For n>=295 the latter fails (the difference increases thereafter).
assert 7*A < 37*B
assert 40*A**3 < 225*27*B**3
assert (295-37)**2 > 225*295

def inv_bounds(d):
    a = isqrt(Q*Q//d)
    return a, a+(a*a*d != Q*Q)

# Exact general-purpose certificate from the original definition.
# Write y=n-2r and p=# leaves. A spanning tree has at least p leaves,
# hence p<=y+2. Leaf edges contribute at most (1-1/sqrt(D))^2 to S;
# other edges contribute at most (1/sqrt(2)-1/sqrt(D))^2.
# There are at most floor(nD/2) edges and S=n-2R.
def ruled_out_by_S(n,d,r):
    y=n-2*r
    lo,_=inv_bounds(d)
    _,hi2=inv_bounds(2)
    a=(Q-lo)**2
    b=(hi2-lo)**2
    return (y+2)*(a-b)+(n*d//2)*b <= y*Q*Q

# For global degree bound d, every row of 2R+kM is bounded below
# by g_k(d): orient the row with 1/d_v weights and use the minimum
# of f_k(a,b)=2 sqrt(ab)/(a+b)+k/sqrt(ab) over 1<=a<=b<=d.
# For fixed a, f is decreasing in b>=a. All table entries round down.
ks=(0,1,2,3,4,5,6,8,10,12,16,24,32,48,64)
g={}
for k in ks:
    g[k]=[0]+[
        min(isqrt((Q*(2*a*d+k*(a+d)))**2//(a*d*(a+d)**2))
            for a in range(1,d+1))
        for d in range(1,N+1)
    ]

def global_excludes(n,d,r,k):
    return B*n*g[k][d] >= Q*(2*r*B+k*A)

def bounds_to_label(ts):
    if not ts: return "none"
    return (len(ts),tuple(max(t[i] for t in ts) for i in range(3)),
            ts if len(ts)<=24 else ts[-5:])

stages=Counter()
residual=[]
for n in range(3,N+1):
    for d in range(3,n):  # D<=2 consists only of paths and cycles
        # A max-star spanning tree gives 2r<=n-D+2.
        rlo=max(isqrt(n-1)+1,n*n*B//(2*d*A)+1)
        for r in range(rlo,(n-d+2)//2+1):
            stages["elementary bounds"]+=1
            if ruled_out_by_S(n,d,r): continue
            stages["after leaf/nonleaf S bound"]+=1
            w=max(0,2*r-7)
            e=n-d-2*r+2
            tot=min(w*d,5*w+10*e)
            # M >= (n-w)/d + w^2/tot, omitting 0/0 if w=0.
            if w:
                if B*((n-w)*tot+d*w*w) >= A*d*tot: continue
            elif B*n >= A*d: continue
            residual.append((n,d,r))
print("Stage counts:",dict(stages))
print("After path-window bound on M; (count, maxima, examples):",
      bounds_to_label(residual))

# Can global row bounds alone now close the remaining triples?
all_global=[t for t in residual if not any(global_excludes(*t,k) for k in ks)]
print("After global joint row bounds:",bounds_to_label(all_global))
uncovered=set(residual)
chosen=[]
while uncovered:
    k=max(ks,key=lambda j:sum(global_excludes(*t,j) for t in uncovered))
    hit={t for t in uncovered if global_excludes(*t,k)}
    if not hit: break
    chosen.append((k,len(hit)))
    uncovered-=hit
print("Greedy global multipliers and numbers excluded:",chosen)

# Independent alternative to a convex minorant: if sum U_v<=tot on
# the w selected rows, at least w-floor((tot-w)/h) of them have U_v<=h.
# Use just ONE threshold h at a time; all other rows retain g_k(d).
remaining=[]
hit_mult=Counter()
for n,d,r in all_global:
    w=max(0,2*r-7)
    e=n-d-2*r+2
    tot=min(w*d,5*w+10*e)
    hit=False
    for k in ks:
        for h in range(1,d):
            good=max(0,w-(tot-w)//h)
            lb=n*g[k][d]+good*(g[k][h]-g[k][d])
            if B*lb>=Q*(2*r*B+k*A):
                hit_mult[k]+=1
                hit=True
                break
        if hit: break
    if not hit: remaining.append((n,d,r))
print("After single-threshold row bounds:",bounds_to_label(remaining))
print("Additional certificates by multiplier:",sorted(hit_mult.items()))

# Audit the trimming contribution and the constant used throughout.
s=sp.sqrt(2)
M2=5*(1-1/s+(1-1/s)/sp.sqrt(3))+sp.Rational(9,2)/sp.sqrt(6)+3/(2*s)
assert sp.sign(sp.Rational(A,B)-M2)==1
print("Exact uniform-ceiling slack at core root degree 2:",
      sp.simplify(sp.Rational(A,B)-M2))
```
