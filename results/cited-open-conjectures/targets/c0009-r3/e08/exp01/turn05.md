```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()

def forced_path(e):
    m=len(e); L=R=e
    for k in range(3,9):
        A=[[0]*m for _ in e]; B=[[0]*m for _ in e]
        for j in range(k-1,m):
            s=0
            for i in range(j-k+1,-1,-1):
                s|=R[i+1][j]; A[i][j]=s&e[i][j]
        for i in range(m-k+1):
            s=0
            for j in range(i+k-1,m):
                s|=L[i][j-1]; B[i][j]=s&e[i][j]
        L,R=A,B
    s=0
    for i,j in combinations(range(m),2): s|=L[i][j]|R[i][j]
    return s

bank={}
for d,u in ((13,7),(13,6),(14,7)):
    m=d+1; words=[]
    for U in combinations(range(d),u):
        w=''.join('U' if i in U else 'W' for i in range(d))
        if all(w[:i].count('W')+w[i:].count('U')<=7 for i in range(m)):
            words.append(w)
    assert len(words)==429
    full=(1<<len(words))-1
    U=[0]+[sum(1<<t for t,w in enumerate(words) if w[i]=='U') for i in range(d)]
    r=[[0]*m for _ in range(m)]
    for i,j in combinations(range(1,m),2): r[i][j]=r[j][i]=full^(U[i]&~U[j])
    for q in range(m):
        c=(q+1)%m; o=[(i+c)%m for i in range(m)]
        bad=forced_path([[r[i][j] for j in o] for i in o])
        bank.setdefault((d,q),[]).extend(w for t,w in enumerate(words) if not (bad>>t)&1)
assert [sum(len(bank[d,q]) for q in range(d+1)) for d in (13,14)]==[414,131]

class Natural:
    def __init__(self,d,n=24,name='cadical195'):
        self.d,self.n=d,n
        self.nv=1; C=[[1]]
        def new():
            self.nv+=1
            return self.nv
        def add(*xs):
            if 1 not in xs: C.append([x for x in xs if x!=-1])
        def cap(xs,k):
            if k>=len(xs): return
            f=CardEnc.atmost(xs,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=max(self.nv,f.nv); C.extend(f.clauses)
        V=range(n)
        self.E=E=[[0]*n for _ in V]; O=[[0]*n for _ in V]
        for i,j in combinations(V,2):
            E[i][j]=E[j][i]=new()
            O[i][j],O[j][i]=new(),new()
            add(-O[i][j],E[i][j]); add(-O[j][i],E[i][j])
            add(-E[i][j],O[i][j],O[j][i]); add(-O[i][j],-O[j][i])
        for a,b,c in combinations(V,3):
            for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                add(-O[y][x],-E[x][z],-E[y][z])
        for a,b,c,e in combinations(V,4):
            add(-E[a][b],-E[b][c],-E[c][e],-E[a][e])

        # Iterate by interval width, so *both* smaller same-length
        # envelopes exist. Iterating by left endpoint lost R[k,i+1,j].
        L={}; R={}
        for k in range(2,9):
            for width in range(k-1,n):
                for i in range(n-width):
                    j=i+width
                    for H,inner,smaller in (
                        (L,R.get((k-1,i+1,j),-1),(k,i,j-1)),
                        (R,L.get((k-1,i,j-1),-1),(k,i+1,j))):
                        a=H.get(smaller,-1)
                        b=1 if k==2 else inner
                        z=H[k,i,j]=new() if k<8 else -1
                        # z iff a OR (red(i,j) AND b)
                        add(-a,z); add(E[i][j],-b,z)
                        add(-z,a,-E[i][j]); add(-z,a,b)

        self.P=P={}; self.Y=Y={}; deficits=[]
        for v in V:
            order=list(range(v+1,n))+list(range(v))
            for k in range(1,d+1): Y[v,k]=new()
            def get(t,k):
                return 1 if k<=0 else P.get((v,t,k),-1)
            for t,x in enumerate(order,1):
                e=E[v][x]
                for k in range(1,min(t,d)+1):
                    z=P[v,t,k]=new()
                    a,b=get(t-1,k),get(t-1,k-1)
                    add(-a,z); add(-b,-e,z); add(-z,a,b); add(-z,a,e)
                    y=Y[v,k]
                    add(-e,-b,a,-y,O[v][x]); add(-e,-b,a,y,O[x][v])
                add(-get(t-1,d),-e)
            cap([O[v][x] for x in order],7); cap([O[x][v] for x in order],7)
            deficits.extend(-get(n-1,k) for k in range(1,d+1))
            for deg in range(13,d+1):
                degcond=[get(n-1,deg),-get(n-1,deg+1)]
                for q in range(max(0,deg-v),min(deg,n-1-v)+1):
                    words=bank[deg,q]
                    guard=[-x for x in degcond+[get(n-1-v,q),-get(n-1-v,q+1)]]
                    @lru_cache(None)
                    def bdd(suffixes):
                        if not suffixes: return -1
                        if suffixes==('',): return 1
                        k=deg-len(suffixes[0])+1
                        a=bdd(tuple(s[1:] for s in suffixes if s[0]=='U'))
                        b=bdd(tuple(s[1:] for s in suffixes if s[0]=='W'))
                        if a==b: return a
                        z=new(); y=Y[v,k]
                        add(-z,-y,a); add(-z,y,b)
                        return z
                    add(*guard,bdd(tuple(sorted(words))))
                    bdd.cache_clear()
                    for k in range(deg):
                        chars={w[k] for w in words}
                        if len(chars)==1: add(*guard,Y[v,k+1] if 'U' in chars else -Y[v,k+1])
        if n==24: cap(deficits,n*d-306)
        self.nc=len(C); self.S=Solver(name=name,bootstrap_with=C)

    def ge(self,v,t,k):
        return 1 if k<=0 else self.P.get((v,t,k),-1)

    def assumptions(self,v,q=None,w=None):
        n,d=self.n,self.d
        A=[self.ge(v,n-1,d)]
        A.extend(-self.ge(j,n-1,d) for j in list(range(v))+list(range(n-v,n)))
        if q is not None: A.extend([self.ge(v,n-1-v,q),-self.ge(v,n-1-v,q+1)])
        if w is not None: A.extend(self.Y[v,k] if ch=='U' else -self.Y[v,k]
                                   for k,ch in enumerate(w,1))
        return A

    def solve(self,A,budget):
        self.S.conf_budget(budget)
        return self.S.solve_limited(assumptions=A)

    def model(self):
        pos=set(x for x in self.S.get_model() if x>0)
        return [(i,j) for i,j in combinations(range(self.n),2) if self.E[i][j] in pos]

def verify(n,edges):
    blue=set(edges); P=Q=C=0
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        P+=blue.isdisjoint(((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
        Q+=blue.isdisjoint(((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    for a,b,c,d in combinations(range(n),4):
        C+=all(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
    return P,Q,C

def check(N):
    edges=N.model()
    counts=verify(N.n,edges)
    print("order",N.n,"tested",comb(N.n,8),comb(N.n,4),
          "ordinary/reflected/perimeter",counts,flush=True)
    assert counts==(0,0,0)
    if N.n==24:
        print("K24 BLUE EDGES",edges,flush=True)
        raise SystemExit

T=Natural(13,n=14)
A=T.assumptions(0,13,bank[13,13][0])
assert T.solve(A,10000) is True
check(T)
# Negative controls distinguished by orientation, with all other edges blue
# except those incident to an extra vertex: directly test the DP through
# positive SAT controls and pinned path UNSAT checks separately.
for path in ((0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3)):
    assert T.solve([-T.E[i][j] for i,j in zip(path,path[1:])],10000) is False
T.S.delete()

classes=[[0,3,4],[7,8,9,10,12],[11,14,15],[13,16,17,18,19],[21,24,26],[20,22,23,25],[1,2,5,6]]
cls={j:i for i,S in enumerate(classes) for j in S}
keep=[i for i in range(27) if i not in (3,7,13,20)]
T=Natural(14,n=23)
blue={(a,b) for a,b in combinations(range(23),2) if (cls[keep[a]]-cls[keep[b]])%7 not in (0,1,6)}
assert verify(23,blue)==(0,0,0)
A=[T.E[a][b] if (a,b) in blue else -T.E[a][b] for a,b in combinations(range(23),2)]
assert T.solve(A,30000) is True
check(T); T.S.delete()

for d,limit in ((13,155),(14,271)):
    N=Natural(d)
    vmax=min(11,(24*d-306)//2)
    jobs=[(v,q,w) for v in range(vmax,-1,-1)
          for q in range(max(0,d-v),min(d,23-v)+1) for w in sorted(bank[d,q])]
    remaining=set(range(len(jobs)))
    print("degree",d,"CNF",N.nv,N.nc,"jobs by nearest v",
          Counter(v for v,q,w in jobs),flush=True)
    for length,budget in ((1,700),(2,350),(3,350),(3,2000),(2,6000),(3,10000),(3,50000),(3,250000)):
        grouped={}
        for j in sorted(remaining): grouped.setdefault(jobs[j][:length],[]).append(j)
        attempts=0
        for key,J in grouped.items():
            if monotonic()-start>=limit: break
            result=N.solve(N.assumptions(*key),budget); attempts+=1
            if result is True:
                print("SAT branch",key,flush=True)
                check(N)
            if result is False: remaining.difference_update(J)
        print(d,"prefix",length,"budget",budget,"attempts",attempts,
              "open by v",dict(Counter(jobs[j][0] for j in remaining)),
              "elapsed",round(monotonic()-start,1),flush=True)
        if not remaining or monotonic()-start>=limit: break
    print("degree",d,"unresolved indices as little-endian bit mask hex:",
          hex(sum(1<<j for j in remaining)),flush=True)
    N.S.delete()
```
