```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import random

# Mark the top Weyl facet and write s=lambda_1+mu_1-nu_1.
# Remove the first row of each partition, denoting tails by A,B,V.
# Every rank-6 Horn inequality lifts to rank 7 by adjoining the first
# index to I,J,K. Its new slack is exactly its old slack plus s.
# Thus on the Horn-strict s=1 layer ALL tail slacks are nonnegative,
# even though |V|=|A|+|B|+1. The five other root deficits are unrestricted.

def lr(a,b,v,cap=None,words=False):
    if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)):
        return [] if words else 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    ix={c:k for k,c in enumerate(cells)}
    nb=[(ix.get((i-1,j),-1),ix.get((i,j+1),-1),i) for i,j in cells]
    u,w,out=[0]*len(b),[0]*len(cells),[]
    num=0
    def visit(k):
        nonlocal num
        if k==len(w):
            num+=1
            if words: out.append(tuple(x+1 for x in w))
            return
        t,r,i=nb[k]
        for j in range(w[t]+1 if t>=0 else 0,
                       1+min(i,len(b)-1,w[r] if r>=0 else len(b)-1)):
            if u[j]>=b[j] or (j and u[j]>=u[j-1]): continue
            u[j]+=1
            w[k]=j
            visit(k+1)
            u[j]-=1
            if cap is not None and num>=cap: return
    visit(0)
    return out if words else num

def horns(n):
    rows=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        p={I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in S}
        by={}
        for K in S: by.setdefault(sum(p[K]),[]).append(K)
        for I,J in product(S,repeat=2):
            for K in by.get(sum(p[I])+sum(p[J]),()):
                if lr(p[I],p[J],p[K],2)==1: rows.add((I,J,K))
    return rows

h6,h7=horns(6),horns(7)
def lift(I): return (0,)+tuple(1+j for j in I)
assert all(tuple(map(lift,row)) in h7 for row in h6)
def hmatrix(h,n):
    return np.array([[sign*int(j in I) for I,sign in zip(row,(1,1,-1))
                      for j in range(n)] for row in sorted(h)],dtype=np.int32)
H6,H7=hmatrix(h6,6),hmatrix(h7,7)
print("exact verified Horn lifts",len(h6),"of",len(h7),"rank-seven inequalities")

def gaps(p): return tuple(a-b for a,b in zip(p,p[1:]))
def part(g): return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(g):
    run=c=0
    for x in g:
        run=0 if x else run+1
        c+=run
    return c

# If mu_1-mu_2>=1, the sole 1 not in the top row may be put at the
# left of any row j+1 with lambda_j>lambda_{j+1}. For each such j,
# the residual LR problem is (A+e_j,B,V). Its trace is correct and
# no tail Horn slack decreases, so saturation supplies a tableau.
# The restored top row already has at least mu_2 ones, hence imposes
# no further ballot constraint. This partitions ALL tableaux by j.
# If both top gaps are positive, the sum is also [s_V] s_A s_B s_(1)
# by Pieri. Each removable box of V supplies a nonzero summand in
# that association, by the same tail Horn test. V_last>=1 follows
# from the strict bottom Weyl inequality after determinant normalization.
def lower(a,b,v):
    ans=0
    if b[0]: ans=max(ans,sum(bool(x) for x in a))
    if a[0]: ans=max(ans,sum(bool(x) for x in b))
    if a[0] and b[0]: ans=max(ans,1+sum(bool(x) for x in v[1:]))
    return ans

arms=list(product((0,1),repeat=6))
ac={a:cost(a) for a in arms}
stats=Counter()
patterns=[]
for ii,a in enumerate(arms):
    for b in arms[ii:]:
        c=ac[a]+ac[b]
        if c>5: continue
        for v in arms:
            d=15-c-ac[v]
            if d<10: continue
            k=lower(a,b,v)
            stats[d,k]+=1
            patterns.append((d,k,a,b,v))
print("Marked s=1 layer: support patterns modulo input exchange ONLY.")
print("Counts are support masks, not claims that every mask meets the layer.")
for d in range(10,16):
    hist={k:stats[d,k] for k in range(8) if stats[d,k]}
    print(d,"rigorous lower bound histogram",hist,
          "patterns with unbounded four-tableau certificate",sum(v for k,v in hist.items() if k>=4))

def inc(a,j,step=1):
    return tuple(x+(step if i==j else 0) for i,x in enumerate(a))

def pieces(a,b,v):
    assert b[0]>b[1] and a[0]+b[0]-v[0]==1
    A,B,V=a[1:],b[1:],v[1:]
    return [(j,inc(A,j),B,V) for j,x in enumerate(gaps(a)) if x]

def reduced_seed(a,b,v):
    # Subtract a Cartan boundary ((i),(j),(i+j)), preserving all tails
    # and preserving positivity of all top INPUT gaps used by the bound.
    # A zero top output gap is allowed at the resulting seed.
    budget=v[0]-v[1]
    i=min(budget,max(0,a[0]-a[1]-1))
    j=min(budget-i,max(0,b[0]-b[1]-1))
    return (inc(a,0,-i),inc(b,0,-j),inc(v,0,-i-j)),(i,j)

rng=random.Random(27488)
checks=Counter()
best=None
for it in range(2400):
    ga,gb=(tuple(rng.choices((0,1,2),weights=(1,3,1),k=6)) for _ in range(2))
    if cost(ga)+cost(gb)>5 or not (ga[0] or gb[0]): continue
    a,b=part(ga),part(gb)
    t=(0,1)+tuple(rng.randint(1,4) for _ in range(5))+(0,)
    v=tuple(a[i]+b[i]+t[i]-t[i+1] for i in range(7))
    gv=gaps(v)
    d=15-cost(ga)-cost(gb)-cost(gv)
    if min(gv)<0 or d<10 or lower(ga,gb,gv)<4: continue
    if (H7@np.array(a+b+v)).min()<1: continue
    checks["strict eligible samples"]+=1
    if not gb[0]: a,b=b,a
    seed,(i,j)=reduced_seed(a,b,v)
    A,B,V=seed
    tail=np.array(A[1:]+B[1:]+V[1:])
    assert (H6@tail).min()>=0 and min(gaps(V))>=0
    assert np.all(H7@np.array(tuple(x-y for p,q in zip((a,b,v),seed) for x,y in zip(p,q)))>=0)
    p=pieces(A,B,V)
    vals=[lr(x,y,z) for _,x,y,z in p]
    assert min(vals)>=1
    m=sum(vals)
    assert lr(A,B,V)==m==lr(a,b,v)
    if A[0]>A[1]:
        outer=[lr(A[1:],B[1:],inc(V[1:],l,-1)) for l,x in enumerate(V[1:])
               if x>(V[l+2] if l<5 else 0)]
        assert min(outer)>=1 and sum(outer)==m
        checks["verified both Pieri associations"]+=1
    assert m>=lower(gaps(A),gaps(B),gaps(V))>=4
    if i+j:
        checks["proper dominated seeds"]+=1
        key=(m,sum(map(sum,seed)),seed)
        if best is None or key<best[0]: best=key,(a,b,v),seed,(i,j),vals,d
    if checks["strict eligible samples"]>=100: break

print("independent direct LR checks:",dict(checks))
if best:
    _,b,seed,sub,vals,d=best
    print("sample boundary",b,"dimension",d,"dominated seed",seed,
          "removed top-row lengths",sub,"disjoint tail counts",vals)
    print("first four seed LR reading words, skew seed_nu/seed_lambda:",
          lr(*seed,4,True))
print("The universal mask certificate uses lifted Horn inequalities, not a bound on partition size.")
```
