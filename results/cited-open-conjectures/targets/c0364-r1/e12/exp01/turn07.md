```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

def tableaux(A,B,C,visit=None,cap=None):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)):
        return 0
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

H6,H7,H8=map(horns,(6,7,8))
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
assert sub(T[1][0],top)==sub(add(delta,one),W)
print("All 2042 normalized-child Horn lifts verified. Lower ones = delta2 on W=1.")
for I,J,K in H6:
    H=I,tuple(j+1 for j in J),tuple(k+1 for k in K)
    assert H in H7 and H!=exc[0][0]
    assert slack(T,H)==slack((L[1:-1],U[2:],V[2:]),(I,J,K))
print("All 521 rank-six Horn inequalities strictly positive on exceptional tie.")

def cost(x): return sum(t*(t-1)//2 for t in Counter(x).values())
pats=[tuple(sum(z[i:]) for i in range(8)) for z in product((0,1),repeat=7)]
pats=[p for p in pats if cost(p)<=9]
Lsig=Counter((cost(p),cost(p[1:]),cost(p[1:-1]),p[0]>p[1],p[6]>p[7]) for p in pats)
Usig=Counter((cost(p),cost(p[2:]),p[1]>p[2]) for p in pats)
Vsig=Counter((cost(p),cost(p[1:]),cost(p[2:]),p[0]>p[1]) for p in pats)
cnt,ties=Counter(),Counter()
for ((x,X,X6,G,E),nx),((y,Y,Q),ny),((z,Z,Z6,H),nz) in product(Lsig.items(),Usig.items(),Vsig.items()):
    if x+y+z>13: continue
    dim=15-X-Y-Z
    cnt[G,H,Q,dim]+=nx*ny*nz
    if G!=H: assert dim>=3
    if not (H or E):
        ties[G,Q,10-X6-Y-Z6]+=nx*ny*nz
for G,H,Q in product((False,True),repeat=3):
    vals=[(d,n) for (a,b,c,d),n in cnt.items() if (a,b,c)==(G,H,Q)]
    print("g+,h+,mu2>mu3:",(int(G),int(H),int(Q)),"supports",sum(n for d,n in vals),
          "min dimension",min(d for d,n in vals))
print("Exceptional tie with no dual leading gap: (g+,mu2>mu3,rank6 dimension bound) -> supports",
      sorted(ties.items()))

def audit(l,u,n):
    g,h=l[0]-l[1],n[0]-n[1]
    d=l[0]+l[1]+u[0]+u[1]-n[0]-n[1]
    assert l[0]+u[1]-n[1]==1 and d>=2 and sum(l)+sum(u)==sum(n)
    A,B,C=l[1:],(u[0]+1-h,)+u[2:],n[1:]
    classes=[set() for _ in range(7)]
    def collect(R):
        loc=[i-1 for i in range(2,8) for j in R[i] if j==1]
        assert len(loc)<=1
        classes[loc[0] if loc else 0].add(R)
    total=tableaux(l,u,n,collect)
    seen=set()
    hist=Counter()
    def inject(S):
        marks=0
        lower1=0
        lower3=0
        for p in range(1,7):
            lower3+=S[p].count(1)
            # Tight ballot tests that are not automatic: 1 vs 2 when
            # reading the marked row, 2 vs 3 up to and including that row.
            if 0 in S[p] and g+h+lower1>=1 and lower3<u[1]:
                R=[(0,)*(n[0]-l[0]),(0,)*g+(1,)*(u[1]-1)]
                for i in range(1,7):
                    r=tuple(t+int(t>0) for t in S[i])
                    if i==p: r=tuple(sorted(r[1:]+(1,)))
                    R.append(r)
                R=tuple(R)
                assert R in classes[p] and R not in seen
                seen.add(R)
                marks+=1
            lower1+=S[p].count(0)
        assert lower1==d
        if g+h and (not g or u[1]>u[2]): assert marks>=1
        hist[marks]+=1
    child=tableaux(A,B,C,inject)
    counts=tuple(map(len,classes))
    assert child==sum(hist.values()) and sum(counts)==total
    assert len(seen)==sum(k*v for k,v in hist.items())
    return counts,child,sorted(hist.items())

for g,h,q in product(range(2),range(3),range(2)):
    l=(6+g,6,5,4,3,2,1,0)
    u=(7+g+h-q,6,6-q,4,3,2,1,0)
    n=(11+g+h,11+g,10,8-2*q,6,5,3,2)
    counts,c,marks=audit(l,u,n)
    print("g,h,mu2-mu3 =", (g,h,q),"seven counts",counts,"sum",sum(counts),
          "child",c,"marks histogram",marks)

# An additional forced gap on the previously difficult g>0,h=0,mu2=mu3
# cells: the rank-two Horn constraint (12,23,23) has slack >=2.
q=((0,1),(1,2),(1,2))
assert q in H8
assert slack(P,q)==sub(sub(add(W,W,sub(V[1],V[2])),g),sub(U[1],U[2]))
print("Exact rank-two bound: nu2-nu3 >= (lambda1-lambda2)+(mu2-mu3) on the screened wall.")
```
