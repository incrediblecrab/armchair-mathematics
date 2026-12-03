```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

# Width-independent test on the harder plateaus. Subtract a single
# column triple R of Weyl slack one. B-R has slack zero, hence *all*
# of its tableaux are obtained from its rank-seven merged child.
# Adding any one tableau of R injects that entire child into a single
# one of the seven original classes. Do not count directions as tableaux.

@lru_cache(None)
def lr2(A,B,C):
    if any(a>c for a,c in zip(A,C)) or sum(A)+sum(B)!=sum(C):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]
        ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t
            used[t]+=1
            ans+=rec(k+1)
            used[t]-=1
            del grid[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)

def horns(n):
    H=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for I in S: bucket[sum(P[I])].append(I)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if lr2(P[I],P[J],P[K])==1: H.append((I,J,K))
    return H

def col(h): return tuple(int(i<h) for i in range(8))
def reduced(B):
    l,u,n=B
    return l[1:],u[:1]+u[2:],n[:1]+n[2:]
def gap(p): return tuple(x-y for x,y in zip(p,p[1:]))
def W(B): return B[0][0]+B[1][1]-B[2][1]
def slack(B,h): return sum(B[0][i] for i in h[0])+sum(B[1][j] for j in h[1])-sum(B[2][k] for k in h[2])
def cost(p): return sum(v*(v-1)//2 for v in Counter(p).values())
def cgap(g): return cost(tuple(sum(g[i:]) for i in range(len(g)+1)))

H=horns(7)
assert len(H)==2042
exception=((0,1,2,3,4,5),(1,2,3,4,5,6),(1,2,3,4,5,6))
# For F=reduced(B) (trace +1) the Turn 3 lift says exactly
# slack(F,h) = parent_slack - 1 + (a-b)*(nu1-nu2).
# Verify this afresh on a basis; the constant -1 is -W(B).
def lift(h):
    I,J,K=h
    a,b=int(0 in J),int(0 in K)
    f=lambda i:i+int(i!=0)
    return (0,)+tuple(i+1 for i in I),tuple(sorted((1,)+tuple(map(f,J)))),tuple(sorted((0 if a>b else 1,)+tuple(map(f,K))))
for z in range(24):
    B=tuple(tuple(int(i+8*t==z) for i in range(8)) for t in range(3))
    F=reduced(B)
    for h in H:
        a,b=int(0 in h[1]),int(0 in h[2])
        assert a>=b and slack(F,h)==slack(B,lift(h))-W(B)+(a-b)*(B[2][0]-B[2][1])

# A column triple has a unique LR tableau by vertical Pieri.
# The i+j>=8 case includes the full determinant column in nu.
seeds=[]
for i,j in product(range(8),repeat=2):
    k=(i+j)%8
    B=(col(i),col(j),tuple(x+(i+j)//8 for x in col(k)))
    if W(B)!=1: continue
    assert lr2(*B)==1
    # Compute its actual branch by constructing its unique tableau.
    cells=[(r,s) for r in range(8) for s in range(B[2][r]-1,B[0][r]-1,-1)]
    assert len(cells)==j
    # Content (1^j) forces reading word 1,2,...,j.
    p=(cells[1][0]+1) if j>=2 and cells[1][0]!=1 else 0
    assert p==0 or p in range(3,9)
    seeds.append(((i,j,k),B,p))
print("one-column seed directions (heights; 0=merged, else delayed row):",[(s,p) for s,_,p in seeds])

# Can each lift prove *strict* reduced Horn inequalities, uniformly in
# all unspecified parent slacks? Treat the exceptional tie separately,
# and use nu1-nu2 >= its support bit. No LP or numerical tolerances.
# If some lower bounds are zero, retain the directions and record their
# tight-facet possibilities instead of silently treating them as strict.
data={}
for (i,j,k),R,p in seeds:
    F=reduced(R)
    for v,tie in product((0,1),repeat=2):
        bad=[]; tight=[]
        for h in H:
            a,b=int(0 in h[1]),int(0 in h[2])
            lb=(2 if len(h[0])<6 else 1)-1+(a-b)*v-slack(F,h)
            if h==exception:
                # The lifted parent slack equals D, the complementary Weyl slack.
                lb=1+(not tie)-1-slack(F,h)
            if lb<0: bad.append(h)
            if lb==0: tight.append(h)
        data[i,j,k,v,tie]=(len(bad),len(tight),tuple(tight))
print("lower-bound quality (negative-count,zero-count) by seed/nu-gap/tie:",
      sorted(Counter(v[:2] for v in data.values()).items()))

# Enumerate ALL supports, not a width box. Worst possible plateau cost
# after subtracting a column occurs when the consumed gap was exactly 1.
pats=[]
for g in product((0,1),repeat=7):
    c=cgap(g)
    if c<=9:
        p=tuple(sum(g[i:]) for i in range(8))
        pats.append((g,p,c))
def shrink(p,h): return tuple(x-y for x,y in zip(p,col(h)))
def ok(g,h): return h==0 or g[h-1]
sides=[{} for _ in range(3)]
for index,(g,p,c) in enumerate(pats):
    for h in range(8):
        if not ok(g,h): continue
        x=shrink(p,h)
        for t,child in enumerate((x[1:],x[:1]+x[2:],x[:1]+x[2:])):
            sides[t][index,h]=cost(child)
N=Counter(); covered=Counter(); best=Counter(); rem=Counter()
examples={}
for ix,(lg,l,lc) in enumerate(pats):
    for iy,(ug,u,uc) in enumerate(pats):
        if lc+uc>13: continue
        for iz,(vg,n,nc) in enumerate(pats):
            if lc+uc+nc>13: continue
            key=(lg[0],vg[0],ug[1])
            N[key]+=1
            candidates=[(s,p) for s,R,p in seeds if ok(lg,s[0]) and ok(ug,s[1]) and ok(vg,s[2])]
            for tie in (0,1):
                dmax=-100
                branch_d={}
                for (i,j,k),p in candidates:
                    bad,nzero,_=data[i,j,k,vg[0],tie]
                    if bad or nzero: continue
                    d=15-sides[0][ix,i]-sides[1][iy,j]-sides[2][iz,k]
                    dmax=max(dmax,d)
                    branch_d[p]=max(branch_d.get(p,-100),d)
                # Fulton's/coefficient-two stretching and reported rank-seven
                # exclusion give 1,2,3,4 as valid lower bounds for d=0,1,2,>=3.
                # Multiple directions in a single branch are NOT added.
                lb=sum(min(4,max(1,d+1)) for d in branch_d.values())
                best[tie,min(4,lb)]+=1
                if lb>=4: covered[tie,key]+=1
                else:
                    rem[tie,key]+=1
                    examples.setdefault((tie,key),(lg,ug,vg,branch_d))
print("per (lambda-gap,nu-gap,mu2>mu3): all supports; certified >=4 for D>=2 and for D=1")
for key,n in sorted(N.items()): print(key,n,covered[0,key],covered[1,key])
print("lower bounds aggregated by distinct actual tableau class:",sorted(best.items()))
print("first uncovered both-leading-tie examples:",[(k,v) for k,v in sorted(examples.items()) if k[1][:2]==(0,0)])
```
