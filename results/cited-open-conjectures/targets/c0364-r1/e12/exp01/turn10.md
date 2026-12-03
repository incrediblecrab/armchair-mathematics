```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

# On the exceptional tie D=nu1-lambda8-mu1=1 there is a second
# singleton, independent of the delayed two: exactly one lower row r
# falls one short of its capacity for ones. Resolve BOTH singletons.
# The resulting child has rank six, not seven, and its Horn slacks
# change by at most one, regardless of the sizes of the gaps.

def tabs(A,B,C,visit=None,cap=None):
    if any(x>y for x,y in zip(A,C)) or sum(A)+sum(B)!=sum(C): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells):
            if visit is not None:
                visit(tuple(tuple(grid[i,j] for j in range(A[i],C[i])) for i in range(len(C))))
            return 1
        i,j=cells[k]; z=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t; used[t]+=1
            z+=rec(k+1)
            used[t]-=1; del grid[i,j]
            if cap is not None and z>=cap: return cap
        return z
    return rec(0)

@lru_cache(None)
def lr2(A,B,C): return tabs(A,B,C,cap=2)

def horns(n):
    H=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for K in S: bucket[sum(P[K])].append(K)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if lr2(P[I],P[J],P[K])==1: H.add((I,J,K))
    return H

H6,H8=horns(6),horns(8)
# Every proper facet of the unshifted child (lambda2..7,mu3..8;nu3..8)
# lifts to a rank 2..6 parent facet with parent slack = child slack+W.
for I,J,K in H6:
    P=(0,)+tuple(i+1 for i in I),(1,)+tuple(j+2 for j in J),(1,)+tuple(k+2 for k in K)
    assert P in H8 and 2<=len(P[0])<=6
assert ((0,1),(1,2),(1,2)) in H8
print("Verified",len(H6),"strict rank-six lifts; the two-singleton shift never makes any negative.")

def cost(x): return sum(t*(t-1)//2 for t in Counter(x).values())
def parts(x): return tuple(sum(x[i:]) for i in range(len(x)+1))

# Here p,r=0..5 denote original rows 3..8; k[i] is the one-capacity.
def pairs(k,g,h):
    for r in range(6):
        if not k[r]: continue
        ones=tuple(v-int(i==r) for i,v in enumerate(k))
        for p in range(6):
            if g+h+sum(ones[:p])<1: continue        # ballot 1 vs 2
            if int(r==p)+(g if p==0 else ones[p-1])<1: continue  # column 1 vs 2
            yield r,p,ones

def row_classes(l,u,n):
    g,h,q=l[0]-l[1],n[0]-n[1],u[1]-u[2]
    assert l[0]+u[1]-n[1]==n[0]-l[7]-u[0]==1
    A,B,C=l[1:-1],u[2:],n[2:]
    assert sum(A)+sum(B)==sum(C)
    k=tuple(l[i-1]-l[i] for i in range(2,8))
    out=[0]*7
    if g and h: out[0]=tabs(A,B,C)
    fibers={}
    for r,p,ones in pairs(k,g,h):
        a=tuple(z+int(i==p)-int(i==r) for i,z in enumerate(A))
        assert all(x>=y for x,y in zip(a,a[1:]))
        ct=[0]
        def restrict(T):
            # All original 3's cannot have been read before the delayed
            # 2 in row p. Reading within p is right to left.
            if q or any(0 in t for t in T[p+1:]): ct[0]+=1
        total=tabs(a,B,C,restrict)
        if q or n[2]-a[p]<u[1]: assert ct[0]==total
        fibers[r,p]=ct[0]
        out[p+1]+=ct[0]
    return tuple(out),fibers

# Independent parent enumeration; vary all three potentially binding gaps.
# Also verify that (r,p) really identifies disjoint sets even when p is fixed.
def lower(left,rem,mx):
    if rem==0:
        if not left: yield ()
        return
    for v in range(min(left,mx),-1,-1):
        if left-v>(rem-1)*v: continue
        for rest in lower(left-v,rem-1,v): yield (v,)+rest

aud=Counter()
for g,h,q in product(range(2),repeat=3):
    l=(3+g,3,2,2,1,1,0,0)
    u=(4+g+h,3,3-q,2,1,1,0,0)
    top=l[0]+u[1]-1
    for tail in lower(sum(l)+sum(u)-2*top-h,6,top):
        n=(top+h,top)+tail
        if n[-1]==0 or n[2]>top-g-q: continue
        cnt,cases=row_classes(l,u,n)
        actual=Counter()
        def collect(T):
            p=next((i-2 for i in range(2,8) if 1 in T[i]),None)
            if p is None: actual[-1,-1]+=1; return
            rr=[i-2 for i in range(2,8) if T[i].count(0)<l[i-1]-l[i]]
            assert len(rr)==1
            actual[rr[0],p]+=1
        t=tabs(l,u,n,collect)
        assert t==sum(cnt) and actual[-1,-1]==cnt[0]
        assert {k:v for k,v in actual.items() if k!=(-1,-1)}=={k:v for k,v in cases.items() if v}
        aud[g,h,q]+=1
print("Complete parent/child two-singleton enumeration matches:",sorted(aud.items()))

# Uniform screen on supports. Strict rank-six dimension d gives the
# reported lower bound min(4,max(1,d+1)) even on the exceptional tie.
# For p!=r only positivity is used. Work with the smallest positive
# input gaps to test pair eligibility (monotone). For q=0 the test on
# the last 3 below p uses only an upper bound on nu3, so test *arbitrary*
# positive gaps: A[p]>=lambda2 if and only if there are no earlier
# positive gaps, unless a known unit gap is specified separately.
pats=[parts(z) for z in product((0,1),repeat=7)]
pats=[p for p in pats if cost(p)<=9]
us=Counter((cost(u),cost(u[2:]),u[0]>u[1],u[1]>u[2]) for u in pats)
vs=Counter((cost(v),cost(v[2:]),v[0]>v[1],v[1]>v[2]) for v in pats)
stats=Counter(); uncovered=Counter()
for l in pats:
    g=l[0]-l[1]
    k=tuple(l[i-1]-l[i] for i in range(2,8))
    if sum(k)<1: continue
    for ((uc,bu,mu12,q),nu),((vc,cv,h,nu23),nv) in product(us.items(),vs.items()):
        if cost(l)+uc+vc>13: continue
        if (g or q) and not nu23: continue  # exact rank-two Horn screen
        # D=1 and W=1 imply mu1-mu2=(lambda2-lambda8)+g+h-2.
        if not mu12 and sum(k)+g+h>2: continue
        d=10-cost(l[1:-1])-bu-cv
        base=min(4,max(1,d+1))
        lb=base if g and h else 0
        for r,p,ones in pairs(k,g,h):
            # If no earlier lambda drop, then alpha_p>=lambda2;
            # nu3<=lambda2+mu2-1-q by the rank-two Horn inequality.
            if not q and any(k[:p]): continue
            lb+=base if r==p else 1
        key=(bool(g),bool(h),q)
        stats[key,min(4,lb)]+=nu*nv
        if lb<4:
            uncovered[key,d,lb]+=nu*nv
print("D=1 static lower bound: (g+,h+,q+) -> [#support cells by lb=0,1,2,3,>=4]")
for key in product((False,True),repeat=3):
    print(tuple(map(int,key)),[stats[key,v] for v in range(5)])
print("q>0 survivors by strict rank-six dimension and lb:",
      sorted((k,n) for k,n in uncovered.items() if k[0][2]))
```
