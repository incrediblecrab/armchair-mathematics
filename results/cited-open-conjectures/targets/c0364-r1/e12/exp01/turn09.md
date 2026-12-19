```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

# Both leading gaps zero. Reserve a one at the first drop of lambda,
# when that drop is one. This handles mu2=mu3 as well. Unlike marking a
# one in the original child, the new construction guarantees a strictly
# earlier lower one AND prevents the last three from preceding the mark.
def enum(A,B,C,visit=None,cap=None):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells):
            if visit is not None:
                visit(tuple(tuple(grid[i,j] for j in range(A[i],C[i])) for i in range(len(C))))
            return 1
        i,j=cells[k]
        ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t
            used[t]+=1
            ans+=rec(k+1)
            used[t]-=1
            del grid[i,j]
            if cap is not None and ans>=cap: return cap
        return ans
    return rec(0)

@lru_cache(None)
def small(A,B,C): return enum(A,B,C,cap=2)

def horns(n):
    H=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for I in S: bucket[sum(P[I])].append(I)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if small(P[I],P[J],P[K])==1: H.add((I,J,K))
    return H

H7,H8=horns(7),horns(8)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def add(*xs): return tuple(map(sum,zip(*xs)))
def vec(i): return tuple(int(j==i) for j in range(25))
L,U,V=[tuple(vec(8*t+i) for i in range(8)) for t in range(3)]
one,zero=vec(24),(0,)*25
P=L,U,V
W=sub(add(L[0],U[1]),V[1])
gap=sub(V[0],V[1])
def slack(B,H):
    I,J,K=H
    return sub(add(*(B[0][i] for i in I),*(B[1][j] for j in J)),add(*(B[2][k] for k in K)))
def tr(B): return slack(B,(tuple(range(len(B[0]))),)*3)
q=((0,1),(1,2),(1,2))
assert q in H8
assert slack(P,q)==sub(sub(add(W,W,sub(V[1],V[2])),sub(L[0],L[1])),sub(U[1],U[2]))

def lifts(b):
    # b is length of lambda's leading plateau; reserved parent row b+1.
    A=list(L[1:]); A[b-1]=add(A[b-1],one)
    C=(tuple(A),U[:1]+U[2:],V[1:])
    assert tr(C)==add(sub(tr(P),W),gap,one)
    ties=[]
    for I,J,K in H7:
        a,c=int(0 in J),int(0 in K)
        assert a>=c
        f=lambda t:t+int(t!=0)
        par=((0,)+tuple(i+1 for i in I),
             tuple(sorted((1,)+tuple(map(f,J)))),
             tuple(sorted((0 if a>c else 1,)+tuple(map(f,K)))))
        assert par in H8
        # The equality uses nu1=nu2 only upon specializing gap=0.
        assert slack(C,(I,J,K))==add(sub(slack(P,par),W),one if b-1 in I else zero,
                                      gap if a else zero)
        if len(I)==6 and b-1 not in I:
            miss=tuple(next(i for i in range(8) if i not in s)+1 for s in par)
            assert miss[0]==b+1 and miss[2]==miss[0]+miss[1]-8
            ties.append(miss)
    return sorted(ties)

def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
pats=[tuple(sum(g[i:]) for i in range(8)) for g in product((0,1),repeat=7)]
pats=[p for p in pats if cost(p)<=9]
us=Counter((cost(u),cost(u[:1]+u[2:]),u[1]>u[2]) for u in pats)
vs=Counter((cost(v),cost(v[1:])) for v in pats if v[0]==v[1])
for b in (2,3,4):
    ls=Counter()
    for l in pats:
        if sum(x==l[0] for x in l)!=b: continue
        a=list(l[1:]); a[b-1]+=1
        ls[cost(l),cost(a)]+=1
    dims=Counter()
    for ((x,X),nx),((y,Y,qpos),ny),((z,Z),nz) in product(ls.items(),us.items(),vs.items()):
        if x+y+z<=13:
            d=15-X-Y-Z
            assert d>=3
            dims[qpos,d]+=nx*ny*nz
    print("leading plateau",b,"possible unit complementary Weyl ties (i,j,k):",lifts(b))
    for qpos in (False,True):
        print("mu2>mu3",qpos,"supports",sum(v for (q,d),v in dims.items() if q==qpos),
              "minimum strict-child dimension",min(d for q,d in dims if q==qpos))

# Audit all possible changes in column inequalities of the lower rows
# algebraically, by projecting away the child top and mapping child
# letters 2..7 to parent letters 3..8. Parent rows are numbered 1..8.
# After inserting the reserved one, the inner offset decreases by one
# in row r. Its right endpoint in EVERY letter prefix is unchanged.
# The strict prefix above row r+1 for the comparison with ones is now
# one shorter. A child one touching that last column makes p=r+1, and
# changing the rightmost such one to two restores the lost inequality.
for r in (3,4,5):
    for p in range(r+1,9):
        for i in range(4,9):
            def diff_end(k,j):
                # child rows aligned with parent, child alphabet embedded.
                # prefix j=0 means inner row end, j=1 means ones, etc.
                return -int(k==r and j==0)-int(k==p and j==1)
            for j in range(1,9):
                change=diff_end(i-1,j-1)-diff_end(i,j)
                if change<0:
                    assert (i==r+1 and j==1 and p>r+1) or (i==p+1 and j==2)
                    # First case: no child ones here; old margin >=1
                    # since old inner ends are lambda_r+1 and lambda_(r+1).
                    # Second: child prefix above gains its ones going
                    # from j=0 to j=1; row p has >=1 and there are no twos
                    # in the embedded alphabet anywhere below the top.
print("Checked all lower column loss types for each reserved and marked row.")

def audit(l,u,n):
    b=sum(x==l[0] for x in l)
    assert 2<=b<=4 and l[b-1]-l[b]==1
    assert n[0]==n[1] and l[0]+u[1]-n[1]==1 and sum(l)+sum(u)==sum(n)
    d=l[0]+l[1]+u[0]+u[1]-n[0]-n[1]
    assert d>=2
    a=list(l[1:]); a[b-1]+=1
    child=tuple(a),u[:1]+u[2:],n[1:]
    classes=[set() for _ in range(7)]
    def collect(R):
        loc=[i-1 for i in range(2,8) for t in R[i] if t==1]
        assert len(loc)<=1
        classes[loc[0] if loc else 0].add(R)
    total=enum(l,u,n,collect)
    seen=set()
    def inject(S):
        p=next(i for i in range(1,7) if 0 in S[i])
        assert p>=b and sum(row.count(0) for row in S[1:])==d-1
        assert sum(row.count(1) for row in S[:p+1])<=u[1]-1
        R=[(0,)*(u[1]-1),(1,)*(u[1]-1)]
        for i in range(1,7):
            row=tuple(t+int(t>0) for t in S[i])
            if i==b-1: row=(0,)+row
            if i==p: row=tuple(sorted(row[1:]+(1,)))
            R.append(row)
        R=tuple(R)
        assert R in classes[p] and R not in seen
        seen.add(R)
    c=enum(*child,inject)
    counts=tuple(map(len,classes))
    assert c==len(seen) and total==sum(counts)
    print("lambda,mu,nu =",l,u,n,"seven counts",counts,"sum",total,"injected child",c)

for b,qpos in product((2,3,4),(0,1)):
    l=tuple(4 if i<b else 3-(i-b) if i-b<=3 else 0 for i in range(8))
    u=(6,4,4-qpos,3,2,1,1,0)
    # Construct lower rows by allocating the exact trace in a partition
    # with nonempty child; pick a balanced example deterministically.
    def lower(left,rem,mx):
        if not rem:
            if not left: yield ()
            return
        for t in range(min(left,mx),-1,-1):
            if left-t>(rem-1)*t: continue
            for z in lower(left-t,rem-1,t): yield (t,)+z
    A=list(l[1:]); A[b-1]+=1
    for tail in lower(sum(l)+sum(u)-14,6,7):
        n=(7,7)+tail
        if n[-1]==0 or enum(tuple(A),u[:1]+u[2:],n[1:],cap=4)<4: continue
        audit(l,u,n)
        break
    else: raise AssertionError((b,qpos))
```
