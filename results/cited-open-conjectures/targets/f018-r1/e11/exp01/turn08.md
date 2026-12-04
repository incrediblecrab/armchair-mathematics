```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

# Defect K=gamma+delta-n=2. Keep the two marked slots in EACH copy,
# but do not freeze their states. Expand the three variable binomial
# tops against fixed bases N-g, G-alpha, B+c+g-K. This turns the
# problem into five fixed unary binomial pools and four slot types.
K=2
step=(0,0,1,1,1)
O=(0,)*5
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def C(n,k): return comb(n,k) if 0<=k<=n else 0

# Shifts in the five binomial bottoms, ordered as
# (-h, k, h-xi, j-eta, -zeta) in the preceding band formula.
S=((0,0,0,0,0),(-1,0,0,0,0),(-1,0,1,0,0))
U=((0,0,0,0,0),(0,0,0,1,0),(0,1,0,1,0))
states=(tuple(add(S[-1],x) for x in U), S,
        tuple(add(s,u) for s in S for u in U), S+((0,0,0,0,-1),))
@cache
def flags(types):
    if not types: return {O:1}
    out=Counter()
    for x,w in flags(types[:-1]).items():
        for z in states[types[-1]]: out[add(x,z)]+=w
    return out

def base(P,i,load):
    A,m,n,B,c,F=P
    alpha,beta,g,delta,eps=load
    assert g+delta-n==K
    V=beta-(m+n-i)
    E=eps-(m+n-i)
    return (n,A,m+n-g,A+B+F-alpha,B+c+g-K),(g,alpha-K,i-g,V-c,E)

@cache
def bands(pools):
    out=Counter()
    for chosen in combinations_with_replacement(range(4),K):
        ways=prod(C(sz,chosen.count(j)) for j,sz in enumerate(pools))
        for x,mult in flags(chosen).items(): out[x]+=ways*mult
    return out

def calc(P,i,load):
    A,m,n,B,c,F=P
    top,bottom=base(P,i,load)
    assert min(top)>=0
    return sum(mult*prod(C(N,y+z) for N,y,z in zip(top,bottom,x))
               for x,mult in bands((m,B,c,F)).items())

# Cross-check entire nontrivial K=2 triples by ordinary multiplication
# of the six Ptolemy-verified factors, not another band expansion.
w,u,v,s,t,e=[tuple(int(i==j) for i in range(6)) for j in range(6)]
Z0=(0,)*6
J=(s,add(s,e),t)
Y=(add(s,e),add(add(u,s),e),add(e,v))
factors=((Z0,u,v),(w,*Y),(*(add(w,x) for x in J),add(add(e,t),v)),
         (Z0,e,v,add(e,v),*(add(u,j) for j in J)),
         (v,add(e,v),*J,*(add(u,j) for j in J)),
         (Z0,v,add(u,s),add(u,t)))
P=(1,3,4,1,2,1)
raw={Z0:1}
for power,F in zip(P,factors):
    for _ in range(power):
        out=Counter()
        for x,c in raw.items():
            for y in F: out[add(x,y)]+=c
        raw=out
count=0
for (l,*load),L in raw.items():
    i=l+1
    R=raw.get((i+1,*load),0)
    if not R or load[2]+load[3]!=K+P[2]: continue
    triple=(L,raw.get((i,*load),0),R)
    assert triple==tuple(calc(P,i+o,load) for o in (-1,0,1))
    count+=1
print("fixed-base extraction: all",count,"positive-endpoint K=2 triples matched",flush=True)

# Condition on the intersection and symmetric difference of the two
# marked-slot sets, and on the TOTAL five-component flag shift. In unary
# pool j fix the intersection and union of the chosen subsets as well.
# If their symmetric difference has size d_j=2D_j+parity, the number
# of orientations is C(d_j,(d_j+Delta_j)/2).  The shifts have absolute
# value <=2 at the midpoint and <=4 at the endpoints.  Divide by the
# central binomial and clear a POSITIVE denominator in each coordinate.
# These are the resulting coefficients in the binomial basis C(D,k).
unary={0:(2,4,2),2:(0,3,2),4:(0,0,2),1:(2,1),3:(0,1)}
bits=40
size=3**5
mask=sum(1<<(bits*j+bits-1) for j in range(size))
@cache
def kernel(absdelta):
    return prod(sum(c<<(bits*j*3**i) for j,c in enumerate(unary[d]))
                for i,d in enumerate(absdelta))
@cache
def difference(delta):
    return kernel(tuple(map(abs,delta)))-kernel(tuple(abs(x-2*y) for x,y in zip(delta,step)))
def digit(P,i): return (((P+mask)>>(bits*i))% (1<<bits))-(1<<(bits-1))
def evalpoly(P,D):
    ans=0
    for ix in product(range(3),repeat=5):
        ans+=digit(P,sum(q*3**j for j,q in enumerate(ix)))*prod(C(d,k) for d,k in zip(D,ix))
    return ans

for common_count in range(K+1):
    single_count=2*(K-common_count)
    cnt=Counter()
    first=None
    for common in combinations_with_replacement(range(4),common_count):
        for singles in combinations_with_replacement(range(4),single_count):
            cnt["slot patterns"]+=1
            bytotal=Counter()
            # Duplicate types denote distinct labels. Common labels get
            # independent flags in both copies. Each single label has
            # exactly one owner; enumerate all balanced owner assignments.
            for leftids in combinations(range(single_count),K-common_count):
                left=tuple(sorted(common+tuple(singles[j] for j in leftids)))
                right=tuple(sorted(common+tuple(singles[j] for j in range(single_count) if j not in leftids)))
                for a,mult in flags(left).items():
                    for b,other in flags(right).items():
                        bytotal[add(a,b)]+=mult*other*difference(sub(a,b))
            for total,Pdiff in bytotal.items():
                cnt["flag totals"]+=1
                if not Pdiff: cnt["identically zero"]+=1
                elif ((Pdiff+mask)&mask)==mask: cnt["nonnegative Newton"]+=1
                else:
                    cnt["negative Newton"]+=1
                    if first is None:
                        k=next(i for i in range(size) if digit(Pdiff,i)<0)
                        ix=tuple((k//3**j)%3 for j in range(5))
                        # Negative Newton coefficients alone are not row failures.
                        ev=next(((D,zz) for D in product(range(3),repeat=5)
                                 if (zz:=evalpoly(Pdiff,D))<0),None)
                        first=(common,singles,total,ix,digit(Pdiff,k),ev)
    print("common slots",common_count,dict(cnt),"first obstruction",first,flush=True)
```
