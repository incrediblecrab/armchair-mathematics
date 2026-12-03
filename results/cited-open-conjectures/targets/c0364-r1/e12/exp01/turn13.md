```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb

# Flat lambda and nu top pairs, q=mu2-mu3>0. Put d=delta2.
# The lower six rows contain d-1 ones and one two. The initial ballot
# balances of letters 1 and 2 are equal, and there are already mu2-1
# twos, enough for ALL threes. This gives a positive rank-six sum over
# intermediate partitions gamma, with a genuine LR factor (d-1,1).
def tabs(A,B,C,visit=None,cap=None):
    if any(x>y for x,y in zip(A,C)) or sum(A)+sum(B)!=sum(C): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells):
            if visit is not None:
                visit(tuple(tuple(grid[i,j] for j in range(A[i],C[i])) for i in range(len(C))))
            return 1
        i,j=cells[k]; ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t; used[t]+=1
            ans+=rec(k+1)
            used[t]-=1; del grid[i,j]
            if cap and ans>=cap: return cap
        return ans
    return rec(0)

@lru_cache(None)
def lr(A,B,C,cap=None): return tabs(A,B,C,cap=cap)

def horns(n):
    H=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for K in S: bucket[sum(P[K])].append(K)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if lr(P[I],P[J],P[K],2)==1: H.add((I,J,K))
    return H

H7,H8=horns(7),horns(8)
miss=defaultdict(set)
for I,J,K in H7:
    a,b=int(0 in J),int(0 in K)
    f=lambda i:i+int(i!=0)
    par=((0,)+tuple(i+1 for i in I),tuple(sorted((1,)+tuple(map(f,J)))),
         tuple(sorted((0 if a>b else 1,)+tuple(map(f,K)))))
    assert a>=b and par in H8
    for s in range(6):
        # C_s increases lambda_(s+3) by one in the rank-seven child.
        # Its slack = lifted parent slack - 1 + [s+1 in I] at h=0.
        if len(I)==6 and s+1 not in I:
            triple=tuple(next(i for i in range(8) if i not in z)+1 for z in par)
            assert triple[0]==s+3
            miss[s].add(triple)
print("Possible complementary unit ties affecting each reserved row:",
      [(s+3,sorted(miss[s])) for s in range(6)])

def gamma_iter(A,N,d,cap):
    def go(i,left,old,out):
        if i==6:
            if not left: yield tuple(out)
            return
        for x in range(A[i],min(N[i],old,A[i]+left)+1):
            yield from go(i+1,left+A[i]-x,x,out+[x])
    yield from go(0,d,cap,[])

def audit(l,u,n):
    assert l[0]==l[1] and n[0]==n[1]==l[0]+u[1]-1 and u[1]>u[2]
    d=u[0]-u[1]+2
    A,B,C=l[2:],u[2:],n[2:]
    first=(d-1,1,0,0,0,0)
    actual=Counter()
    def collect(T):
        p,=tuple(i for i in range(2,8) for t in T[i] if t==1)
        actual[p-1]+=1
    total=tabs(l,u,n,collect)
    predicted=Counter()
    pure={}
    for gam in gamma_iter(A,C,d,l[1]):
        c=lr(gam,B,C)
        if not c: continue
        def piece(T):
            p,=tuple(i for i in range(6) for t in T[i] if t==1)
            predicted[p+1]+=c
        tabs(A,first,gam,piece)
        changed=[i for i in range(6) if gam[i]>A[i]]
        if len(changed)==1: pure[changed[0]]=c
    assert actual==predicted and total==sum(predicted.values())

    # If all d low letters are in row s, the horizontal-strip profile
    # cannot itself contribute a parent tableau. But if that PURE
    # profile is absent, EVERY tableau of C_s gives a parent with a low
    # letter in row s. This works for an arbitrary addable row, not just
    # the first drop or a unit drop.
    child_counts={}
    comp_sum=0
    for s in range(6):
        if l[s+1]==l[s+2]: continue
        a=list(l[1:]); a[s+1]+=1
        seen=set(); bad=[0]
        def inject(T):
            lower=[tuple(t+int(t>0) for t in row) for row in T[1:]]
            lower[s]=(0,)+lower[s]
            occ=[i for i,row in enumerate(lower) if 0 in row]
            if len(occ)==1:
                assert occ==[s]
                bad[0]+=1
                return
            # At most one one breaches its unaugmented upper inner end;
            # if so it occurs directly below s and must become the two.
            conflicts=[i for i in range(6) if A[i]+lower[i].count(0)>l[i+1]]
            assert not conflicts or conflicts==[s+1]
            p=conflicts[0] if conflicts else occ[-1]
            assert p>occ[0]
            rr=lower[p]
            lower[p]=tuple(sorted(rr[1:]+(1,)))
            R=((0,)*(u[1]-1),(1,)*(u[1]-1))+tuple(lower)
            assert R in allparent and R not in seen
            seen.add(R)
        if not child_counts:
            allparent=set()
            tabs(l,u,n,allparent.add)
        c=tabs(tuple(a),u[:1]+u[2:],n[1:],inject)
        assert c==len(seen)+bad[0] and bad[0]==pure.get(s,0)
        child_counts[s]=c
        comp_sum+=c
    # Independent Jacobi-Trudi/Pieri cancellation: h_1 h_(d-1)-h_d.
    horizontal=lr(l[1:],(u[0]+1,)+u[2:],n[1:])
    assert total==comp_sum-horizontal
    return tuple(predicted[i] for i in range(7)),pure,child_counts

def partitions(k,m,hi):
    if not m:
        if not k: yield ()
        return
    for i in range(min(hi,k),-1,-1):
        if k-i<=(m-1)*i:
            for t in partitions(k-i,m-1,i): yield (i,)+t

stats=Counter(); ex={}
for l in ((4,4,3,2,1,1,0,0),(5,5,5,3,3,1,0,0),(6,6,3,3,3,0,0,0)):
    for d in (3,4,5):
        u=(d+2,4,3,2,1,1,0,0)
        top=l[0]+3
        checked=0
        for tail in partitions(sum(l)+sum(u)-2*top,6,top):
            if tail[-1]==0 or any(a>b for a,b in zip(l[2:],tail)): continue
            n=(top,top)+tail
            counts,pure,cs=audit(l,u,n)
            stats[d]+=1
            if len(pure)>=2: ex.setdefault(d,(l,u,n,counts,pure,cs))
            checked+=1
            if checked>=100: break
print("Exact positive formula, seven classes, arbitrary-row injections and signed identity matched:",stats)
for d,e in sorted(ex.items()): print("Audited example with multiple pure rows",d,e)

def cost(x): return sum(t*(t-1)//2 for t in Counter(x).values())
def parts(g): return tuple(sum(g[i:]) for i in range(8))
def mixed(k,d):
    # If k distinct pure rank-six boundaries are feasible, every integer
    # composition on those rows is feasible: convexity of Horn followed
    # by LR saturation. All relevant lambda gaps are >=d, so the low
    # skew diagram is a horizontal strip. Every occupied row except the
    # first may host the two. These count DIFFERENT parent tableaux.
    return sum(comb(k,j)*comb(d-1,j-1)*(j-1) for j in range(2,min(k,d)+1))

# Universal lower bound: for ANY choice S of which pure profiles exist,
# count their mixed profiles. A nonpure row w gives a whole child C_w
# by injection, disjoint from all these mixtures because w is occupied.
# Increasing d beyond 5 only increases this bound. A non-unit gap marked
# "large" is allowed to be pure even if its actual value would forbid it.
pats=[(g,parts(g),cost(parts(g))) for g in product((0,1),repeat=7) if cost(parts(g))<=9]
us=Counter((c,cost(p[:1]+p[2:])) for g,p,c in pats if g[0] and g[1])
vs=Counter((c,cost(p[1:])) for g,p,c in pats if not g[0])
hist=Counter(); gaps_left=Counter()
for lg,l0,lc in pats:
    if lg[0]: continue
    for gg in product(*[(1,2) if z else (0,) for z in lg]):
        l=parts(gg)
        ix=[i for i in range(6) if gg[i+1]]
        big=[i for i in ix if gg[i+1]==2]
        sc={}
        for i in ix:
            a=list(l[1:]); a[i+1]+=1
            sc[i]=cost(a)
        for ((uc,cu),nu),((vc,cv),nv) in product(us.items(),vs.items()):
            if lc+uc+vc>13: continue
            strict={i:min(4,max(1,16-sc[i]-cu-cv)) for i in ix}
            # First stratify by number of affected rows, without
            # presuming that ties on multiple rows are incompatible.
            for tied in [()]+[(i,) for i in ix]:
                bd={i:(1 if i in tied else strict[i]) for i in ix}
                for d in (3,4,5):
                    lb=4
                    for sz in range(len(big)+1):
                        for S in combinations(big,sz):
                            z=mixed(sz,d)+max((bd[i] for i in ix if i not in S),default=0)
                            lb=min(lb,z)
                    hist[d,len(tied),lb]+=nu*nv
                    if lb<4 and not tied: gaps_left[d,len(ix),len(big),lb]+=nu*nv
print("Widths unrestricted, split lambda positive gaps into 1 or >=2;",
      "unit complementary ties on zero or one reserved row.")
print("(delta2,number of affected reserved rows,lower bound capped at 4) -> cell count:",sorted(hist.items()))
print("No-tie survivors by (delta2,#drops,#nonunit drops,lower bound):",sorted(gaps_left.items()))
```
