```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb

# Replace the missing small-size box witnesses. On each box, use the actual
# axial square sum in Jensen before bounding the transverse budget.
def jensen_umax(n, B, s):
    # B=beta^2, s an upper bound on sum a_i^2. If Jensen fails then
    # (s-B) > u*(s+B-n), since 0<=u<=1 and n/2<B.
    if s <= B:
        return F(0)
    return (s-B)/(s+B-n)

def knots(v):
    cnt = Counter(abs(sum(e*a for e,a in zip(signs,v)))
                  for signs in product((-1,1), repeat=len(v)))
    return sorted((z,F(w,2**len(v))) for z,w in cnt.items())

def optimized(B, D, U, v):
    # E f_tau(sum signs*a_i) is coordinatewise nondecreasing for a_i>=0.
    # v may either dominate a coordinatewise or majorize it via convexity.
    # D is a uniform upper bound on the transverse budget when Jensen fails.
    atoms = knots(v)
    tail = sum(z*p for z,p in atoms)
    assert tail**2 <= B
    assert 0 < D < B and U > 0
    w = C = F(0)
    checks = 0
    for i,(l,p) in enumerate(atoms):
        w += p
        C += p*l*l
        tail -= p*l
        if w*l*l-C > U*D:
            break
        # Here V=w*tau^2-C, L=w*tau+tail, u=V/D.
        # H=B*(D+V)-D*L^2 is a convex quadratic A*tau^2+E*tau+G.
        A, E, G = w*(B-D*w), -2*D*w*tail, B*(D-C)-D*tail**2
        assert A>0
        vertex = -E/(2*A)
        cap2 = (U*D+C)/w
        if i+1<len(atoms):
            cap2 = min(cap2,atoms[i+1][0]**2)
        assert cap2 >= l*l
        if vertex <= l:
            ok = A*l*l+E*l+G >= 0
        elif vertex**2 <= cap2:
            ok = 4*A*G >= E*E
        else:
            # At the active upper endpoint tau=sqrt(cap2), E<=0.
            rational = A*cap2+G
            ok = rational>=0 and rational**2 >= E**2*cap2
        checks += 1
        if not ok:
            return False,checks
    return True,checks

# Every n=6 slab retained in turn 4 satisfies ell <= 4+1/16.
# At this maximum ell the extreme vector dominates in convex order;
# it also maximizes the axial square sum.
n=6
beta=F(15,8)
B=beta**2
v=(1,1,1,1,F(1,16),0)
s=sum(a*a for a in v)
D=n-B  # Any Jensen failure requires sum a_i^2 > B.
U=jensen_umax(n,B,s)
ok,c=optimized(B,D,U,v)
print("n=6 retained slabs: D =",D,"U =",U,"quadratic checks =",c,"passed =",ok,flush=True)

# n=4 retained slabs have 5/2 <= ell <= 3. Sort coordinates; each leaf
# either satisfies Jensen outright or uses exact univariate quadratic signs.
n=4
beta=F(3,2)
B=beta**2
stats=Counter()
unresolved=[]
def cover(lo,hi,depth):
    if sum(lo)>3 or sum(hi)<F(5,2):
        stats["outside ell"]+=1
        return
    lo=[max(a,F(5,2)-sum(hi)+b) for a,b in zip(lo,hi)]
    hi=[min(b,3-sum(lo)+a) for a,b in zip(lo,hi)]
    for i in range(1,n): lo[i]=max(lo[i],lo[i-1])
    for i in range(n-2,-1,-1): hi[i]=min(hi[i],hi[i+1])
    if any(a>b for a,b in zip(lo,hi)):
        stats["empty"]+=1
        return
    U=jensen_umax(n,B,sum(b*b for b in hi))
    if U==0:
        stats["Jensen leaves"]+=1
        return
    D=min(n-B,n-sum(a*a for a in lo))
    passed,c=optimized(B,D,U,hi)
    stats["quadratics tested"]+=c
    stats["max depth"]=max(depth,stats["max depth"])
    if passed:
        stats["optimized leaves"]+=1
        return
    if depth>=24:
        unresolved.append((tuple(lo),tuple(hi)))
        if len(unresolved)>=4:
            raise StopIteration
        return
    i=max(range(n),key=lambda j:hi[j]-lo[j])
    mid=(hi[i]+lo[i])/2
    assert lo[i]<mid<hi[i]
    lhi,rlo=hi.copy(),lo.copy()
    lhi[i]=rlo[i]=mid
    cover(lo,lhi,depth+1)
    cover(rlo,hi,depth+1)

try:
    cover([F(0)]*4,[F(1)]*4,0)
except StopIteration:
    print("Stopped after four unresolved boxes.")
print("n=4 retained slabs:",dict(stats))
print("Unresolved boxes:",[([str(t) for t in a],[str(t) for t in b]) for a,b in unresolved])
```
