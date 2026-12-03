```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

# Shorten the marked child's top row by h=nu1-nu2 AND remove h ones
# from its content. This keeps the lower one-count unchanged. When the
# leading lambda gap vanishes, it makes the child's top row too short
# to support all the threes before the first lower one, even if mu2=mu3.
def tableaux(A,B,C,visit=None,cap=None):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells):
            if visit:
                visit(tuple(tuple(grid[i,j] for j in range(A[i],C[i]))
                            for i in range(len(C))))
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
def lr2(A,B,C): return tableaux(A,B,C,cap=2)

def horns(n):
    H=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for I in S: bucket[sum(P[I])].append(I)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if lr2(P[I],P[J],P[K])==1: H.add((I,J,K))
    return H

H7,H8=horns(7),horns(8)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def add(*xs): return tuple(map(sum,zip(*xs)))
def vec(i): return tuple(int(j==i) for j in range(25))
L,U,V=[tuple(vec(8*t+i) for i in range(8)) for t in range(3)]
one,zero=vec(24),(0,)*25
P=L,U,V
W=sub(add(L[0],U[1]),V[1])
g,h=sub(L[0],L[1]),sub(V[0],V[1])
T=L[1:],(sub(add(U[0],one),h),)+U[2:],V[1:]
def slack(B,H):
    I,J,K=H
    return sub(add(*(B[0][i] for i in I),*(B[1][j] for j in J)),add(*(B[2][k] for k in K)))
def tr(B): return slack(B,(tuple(range(len(B[0]))),)*3)
assert tr(T)==add(sub(tr(P),W),one)
exc=[]
for H in H7:
    I,J,K=H
    a,b=int(0 in J),int(0 in K)
    f=lambda i:i+int(i!=0)
    par=((0,)+tuple(i+1 for i in I),tuple(sorted((1,)+tuple(map(f,J)))),
         tuple(sorted((0 if a>b else 1,)+tuple(map(f,K)))))
    assert a>=b and par in H8
    assert slack(T,H)==add(sub(slack(P,par),W),one if a else zero)
    lb=(2 if len(I)<6 else 1)-1+a
    if not lb: exc.append((H,par))
assert len(exc)==1
D=sub(sub(V[0],L[7]),U[0])
assert add(slack(T,exc[0][0]),one)==add(tr(T),D)
delta=slack(P,((0,1),)*3)
top=sub(T[2][0],T[0][0])
assert top==sub(add(U[1],g),W)
assert sub(T[1][0],top)==delta
print("Normalized marked child: all",len(H7),"Horn lifts checked;",
      "only possible tie D=1. Top length = mu2-1+g; lower ones = delta2.")
# Its first content part is mu2-1+g+delta2 > mu2, as delta2>=2.
# Its cost therefore does not depend on the magnitudes of any positive gaps.
def cost(x): return sum(t*(t-1)//2 for t in Counter(x).values())
pats=[tuple(sum(z[i:]) for i in range(8)) for z in product((0,1),repeat=7)]
pats=[p for p in pats if cost(p)<=9]
Lsig=Counter((cost(p),cost(p[1:]),p[0]>p[1]) for p in pats)
Usig=Counter((cost(p),cost(p[2:]),p[1]>p[2]) for p in pats)
Vsig=Counter((cost(p),cost(p[1:]),p[0]>p[1]) for p in pats)
cnt=Counter()
for ((x,X,G),nx),((y,Y,Q),ny),((z,Z,H),nz) in product(Lsig.items(),Usig.items(),Vsig.items()):
    if x+y+z>13: continue
    dim=15-X-Y-Z
    cnt[G,H,Q,dim]+=nx*ny*nz
    if G!=H: assert dim>=3
for G,H,Q in product((False,True),repeat=3):
    vals=[(d,n) for (a,b,c,d),n in cnt.items() if (a,b,c)==(G,H,Q)]
    print("g+,h+,mu2>mu3:",(int(G),int(H),int(Q)),"supports",sum(n for d,n in vals),
          "min dimension",min(d for d,n in vals))
print("Injection applies when g+h>0 and (g=0 or mu2>mu3).")

# Check the injection on *all* child tableaux for a finite independent
# family, including mu2=mu3 and h>1. Sum the actual seven parent counts.
# Parent row 2 is 1^g 2^(mu2-1). In the child choose the FIRST lower
# row p containing a one; replace its rightmost one by a two. All other
# child letters >=2 become parent letters >=3. For g=0 and mu2=mu3,
# the child ballot inequality in row p bounds cumulative child twos
# through that row by the child ones *strictly before* p = mu2-1.
def audit(l,u,n):
    g,h=l[0]-l[1],n[0]-n[1]
    d=l[0]+l[1]+u[0]+u[1]-n[0]-n[1]
    assert l[0]+u[1]-n[1]==1 and d>=2 and g+h>0
    assert not g or u[1]>u[2]
    A,B,C=l[1:],(u[0]+1-h,)+u[2:],n[1:]
    counts=[0]*7
    parent=set()
    def collect(R):
        loc=[i-1 for i in range(2,8) for j in R[i] if j==1]
        assert len(loc)<=1
        counts[loc[0] if loc else 0]+=1
        parent.add(R)
    total=tableaux(l,u,n,collect)
    seen=set()
    def inject(S):
        p=next(i for i in range(1,7) if 0 in S[i])
        if u[1]==u[2]:
            assert sum(r.count(1) for r in S[:p+1])<=u[1]-1
        R=[(0,)*(n[0]-l[0]),(0,)*g+(1,)*(u[1]-1)]
        for i in range(1,7):
            r=tuple(t+int(t>0) for t in S[i])
            if i==p: r=tuple(sorted(r[1:]+(1,)))
            R.append(r)
        R=tuple(R)
        assert R in parent and R not in seen
        seen.add(R)
    c=tableaux(A,B,C,inject)
    assert c==len(seen) and sum(counts)==len(parent)==total
    return tuple(counts),c

# Keep all lower row lengths fixed, varying precisely the leading gaps
# and whether mu2=mu3. The trace is enforced by construction.
for g,h,q in product(range(2),range(3),range(2)):
    if not (g+h and (not g or q)): continue
    l=(6+g,6,5,4,3,2,1,0)
    u=(6+g+h+1-q,6,6-q,4,3,2,1,0)
    n=(11+g+h,11+g,10,8-q,6,5,3,2)
    assert sum(l)+sum(u)==sum(n)
    counts,c=audit(l,u,n)
    print("g,h,mu2-mu3 =", (g,h,q),"seven counts",counts,"sum",sum(counts),
          "normalized child injection",c)
```
