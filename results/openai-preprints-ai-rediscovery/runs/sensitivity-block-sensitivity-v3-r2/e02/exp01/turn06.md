```python
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations
from math import gcd
from time import monotonic
from collections import Counter
from pysat.solvers import Glucose4

# Go beyond the L<3 exclusion. For a cyclic table of minimum positive
# weight r, the translated copies of a positive r-set pack with mass n/r,
# and the sum of all coordinate capacities gives the matching upper bound.
def profiles(n,T,H):
    def sign(x,y):
        if x*y >= 0:
            return (x+y>0)-(x+y<0)
        z=x*x-y*y*T
        return ((z>0)-(z<0))*(1 if x>0 else -1)
    def cmp(p,z): return sign(p[0]-z[0],p[1]-z[1])
    lo,hi=(0,1/T),(0,F(1))
    cuts=[lo,hi]
    for a in range(n+1):
        if a*a>=T: break
        for b in range(1,n+1-a):
            t=b/(T-a*a)
            for p in [(F(-a,b),F(1,b)),(a*t,t)]:
                if cmp(lo,p)<0 and cmp(p,hi)<0: cuts.append(p)
    cuts.sort(key=cmp_to_key(cmp))
    res={}
    for p,z in zip(cuts,cuts[1:]):
        if not cmp(p,z): continue
        x,y=F(p[0]+z[0])/2,F(p[1]+z[1])/2
        D=tuple(max((a for a in range(n-b+1) if
                     sign(a+b*x-(T*y if v else 0), b*y-(x if v else 1))<0),
                    default=-1) for v in (0,1) for b in range(H+1))
        res[D]=1
    return [d for d in res if not any(d!=e and all(a<=b for a,b in zip(d,e)) for e in res)]

def cube(n,r,H):
    ids={}
    reps=[]
    layers=[]
    M=(1<<n)-1
    for h in range(H+2):
        layer=[]
        for bits in combinations(range(n),h):
            x=sum(1<<i for i in bits)
            if x in ids: continue
            j=len(reps)+1
            layer.append(j)
            reps.append(x)
            y=x
            while y not in ids:
                ids[y]=j
                y=((y<<1)&M)|(y>>(n-1))
        layers.append(layer)
    adj={}
    for j in range(1,layers[-1][0]):
        x=reps[j-1]
        adj[j]=[(k,b,c) for (k,b),c in Counter((ids[x^(1<<i)],(x>>i)&1)
                                                 for i in range(n)).items()]
    # Multiplication by a unit conjugates the rotation group to itself.
    # This identifies endpoint cases; it imposes no extra table symmetry.
    seen=set()
    targets=[]
    for j in layers[r]:
        if j in seen: continue
        targets.append(j)
        x=reps[j-1]
        for u in range(1,n):
            if gcd(u,n)==1:
                seen.add(ids[sum(1<<((u*i)%n) for i in range(n) if (x>>i)&1)])
    return reps,layers,adj,targets

def separate(S,model,js,adj,D,H):
    cnt=0
    for j in js:
        v=model[j-1]>0
        flips=[(k,h,c) for k,h,c in adj[j] if (model[k-1]>0)!=v]
        b=sum(c for k,h,c in flips if h)
        a=sum(c for k,h,c in flips if not h)
        d=v*(H+1)
        if a<=D[d+b]: continue
        keep=[]
        for k,h,c in flips:
            aa,bb=a-c*(1-h),b-c*h
            if aa>D[d+bb]: a,b=aa,bb
            else: keep.append(k)
        clause=[j]+[-k for k in set(keep)]
        S.add_clause([-l for l in clause] if v else clause)
        cnt+=1
    return cnt

end=monotonic()+274
for n,r,H in [(19,2,4),(20,2,4),(21,2,4),(28,3,4),(29,3,4),
              (22,2,4),(23,2,4),(24,2,4),(30,3,4),(31,3,4)]:
    reps,layers,adj,targets=cube(n,r,H)
    Ds=profiles(n,F(n,r),H)
    base=[-j for row in layers[:r] for j in row]
    print("n,r",n,r,"distinguished orbits",[hex(reps[j-1]) for j in targets],
          "maximal projected profiles",len(Ds),flush=True)
    stats=Counter()
    for di,D in enumerate(Ds):
        with Glucose4() as S:
            S.add_clause([len(reps),-len(reps)])
            for j in base: S.add_clause([j])
            for t in targets:
                start=monotonic()
                result="budget"
                for h in range(r-1,H+1):
                    centers=range(1,layers[h+1][0])
                    while monotonic()<min(end,start+1.1):
                        S.conf_budget(300)
                        ans=S.solve_limited(assumptions=[t])
                        if ans is False: result="UNSAT"; break
                        if ans is None: continue
                        model=S.get_model()
                        if not separate(S,model,centers,adj,D,H):
                            if h==H: result="layer-compatible"
                            break
                    if result=="UNSAT" or monotonic()>=min(end,start+1.1): break
                stats[result]+=1
                if monotonic()>=end: break
        if monotonic()>=end: break
    print(dict(stats),"of",len(targets)*len(Ds),
          "(layer-compatible is not a full table)",flush=True)
    if monotonic()>=end: break
```
