```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start = monotonic()

def forced(e):
    m=len(e); L=R=e
    for k in range(3,9):
        A=[[0]*m for _ in e]; B=[[0]*m for _ in e]
        for j in range(k-1,m):
            acc=0
            for i in range(j-k+1,-1,-1):
                acc|=R[i+1][j]; A[i][j]=e[i][j]&acc
        for i in range(m-k+1):
            acc=0
            for j in range(i+k-1,m):
                acc|=L[i][j-1]; B[i][j]=e[i][j]&acc
        L,R=A,B
    z=0
    for i,j in combinations(range(m),2): z|=L[i][j]|R[i][j]
    return z

bank={}
for d,u in ((13,7),(13,6),(14,7)):
    m=d+1; W=[]
    for p in combinations(range(d),u):
        w=''.join('U' if i in p else 'W' for i in range(d))
        if all(w[:i].count('W')+w[i:].count('U')<=7 for i in range(m)): W.append(w)
    assert len(W)==429
    F=(1<<len(W))-1
    U=[0]+[sum(1<<j for j,w in enumerate(W) if w[i]=='U') for i in range(d)]
    C=[[0]*m for _ in range(m)]
    for i,j in combinations(range(1,m),2): C[i][j]=C[j][i]=F^(U[i]&~U[j])
    for q in range(m):
        o=[(i+q+1)%m for i in range(m)]
        f=forced([[C[i][j] for j in o] for i in o])
        bank.setdefault((d,q),[]).extend(w for j,w in enumerate(W) if not (f>>j)&1)
assert [sum(len(bank[d,q]) for q in range(d+1)) for d in (13,14)]==[414,131]

def verify(n,edges):
    blue=set(edges); P=Q=C=0
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        P+=blue.isdisjoint(((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
        Q+=blue.isdisjoint(((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    for a,b,c,d in combinations(range(n),4):
        C+=all(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
    return P,Q,C

class Test:
    def __init__(self,n,d):
        self.n,self.d=n,d
        nv=1; C=[[1]]; V=range(n); pairs=list(combinations(V,2))
        def new():
            nonlocal nv
            nv+=1
            return nv
        def add(*ls):
            if 1 not in ls: C.append([x for x in ls if x!=-1])
        def both(a,b):
            if a==1 or b==-1 or a==b: return b
            if b==1 or a==-1: return a
            z=new(); add(-z,a); add(-z,b); add(z,-a,-b)
            return z
        def cap(xs,k):
            nonlocal nv
            if len(xs)>k:
                f=CardEnc.atmost(xs,bound=k,top_id=nv,encoding=EncType.seqcounter)
                nv=max(nv,f.nv); C.extend(f.clauses)
        def unary(xs,k):
            nonlocal nv
            with ITotalizer(lits=xs,ubound=k,top_id=nv) as t:
                nv=t.top_id; C.extend(t.cnf.clauses)
                return list(t.rhs)

        self.E=E=[[0]*n for _ in V]; O=[[0]*n for _ in V]
        for i,j in pairs:
            E[i][j]=E[j][i]=new()
            O[i][j],O[j][i]=new(),new()
            add(-O[i][j],E[i][j]); add(-O[j][i],E[i][j])
            add(-E[i][j],O[i][j],O[j][i]); add(-O[i][j],-O[j][i])
        for a,b,c in combinations(V,3):
            for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                add(-O[y][x],-E[x][z],-E[y][z])
        for a,b,c,f in combinations(V,4): add(-E[a][b],-E[b][c],-E[c][f],-E[a][f])

        L={}; R={}
        for k in range(2,9):
            for width in range(k-1,n):
                for i in range(n-width):
                    j=i+width
                    for H,inner,small in ((L,R,(k,i,j-1)),(R,L,(k,i+1,j))):
                        a=H.get(small,-1)
                        b=1 if k==2 else (inner[k-1,i+1,j] if H is L else inner[k-1,i,j-1])
                        z=H[k,i,j]=new() if k<8 else -1
                        add(-a,z); add(E[i][j],-b,z)
                        add(-z,a,-E[i][j]); add(-z,a,b)

        # Four independently valid six-peel decompositions. A pass removes
        # the first live edge of each bucket. Inward passes scan shortest
        # first and alternate columns/rows; outward passes scan longest
        # first. After six passes a surviving edge certifies a red P8.
        # Each decomposition has exactly (6n-21)-|red| empty buckets.
        self.minblue=comb(n-6,2)
        D=n*d-2*self.minblue
        self.D=D; self.holes=[]
        for outward in (False,True):
            for firstrow in (False,True):
                active={(i,j):-E[i][j] for i,j in pairs}
                holes=[]
                for k in range(6):
                    row=firstrow^(k%2==1)
                    buckets={}
                    for ij in active:
                        buckets.setdefault(ij[0 if row else 1],[]).append(ij)
                    assert len(buckets)==n-1-k
                    nxt={}
                    for items in buckets.values():
                        items.sort(key=lambda t:t[1]-t[0],reverse=outward)
                        seen=-1
                        for ij in items:
                            e=active[ij]
                            if seen!=-1:
                                if k==5: add(-e,-seen)
                                else: nxt[ij]=both(e,seen)
                            seen=-both(-seen,-e)
                        holes.append(-seen)
                    active=nxt
                assert len(holes)==6*n-21
                # Put cheap bucket implications into the same solver even
                # when the exact edge-count slice has not yet been selected.
                h=unary(holes,D//2)
                add(-h[D//2])
                self.holes.append(h)

        self.P=P={}; self.Y=Y={}; deficits=[]
        for v in V:
            order=list(range(v+1,n))+list(range(v))
            for k in range(1,d+1): Y[v,k]=new()
            def get(t,k): return 1 if k<=0 else P.get((v,t,k),-1)
            for t,x in enumerate(order,1):
                e=E[v][x]
                for k in range(1,min(t,d)+1):
                    z=P[v,t,k]=new(); a,b=get(t-1,k),get(t-1,k-1)
                    add(-a,z); add(-b,-e,z); add(-z,a,b); add(-z,a,e)
                    y=Y[v,k]
                    add(-e,-b,a,-y,O[v][x]); add(-e,-b,a,y,O[x][v])
                add(-get(t-1,d),-e)
            cap([O[v][x] for x in order],7); cap([O[x][v] for x in order],7)
            deficits.extend(-get(n-1,k) for k in range(1,d+1))
            for deg in range(13,d+1):
                @lru_cache(None)
                def bdd(suffs):
                    if not suffs: return -1
                    if suffs==('',): return 1
                    k=deg-len(suffs[0])+1
                    a=bdd(tuple(s[1:] for s in suffs if s[0]=='U'))
                    b=bdd(tuple(s[1:] for s in suffs if s[0]=='W'))
                    if a==b: return a
                    z=new(); y=Y[v,k]; add(-z,-y,a); add(-z,y,b)
                    return z
                for q in range(max(0,deg-v),min(deg,n-1-v)+1):
                    words=bank[deg,q]
                    guard=[-get(n-1,deg),get(n-1,deg+1),-get(n-1-v,q),get(n-1-v,q+1)]
                    add(*guard,bdd(tuple(sorted(words))))
                    for k in range(deg):
                        chars={w[k] for w in words}
                        if len(chars)==1: add(*guard,Y[v,k+1] if 'U' in chars else -Y[v,k+1])
                bdd.cache_clear()
        self.df=unary(deficits,D)
        add(-self.df[D])
        # h empty buckets consume 2h units of the degree-deficit budget.
        # ITotalizer's one-way threshold outputs suffice for these upper bounds.
        for h in self.holes:
            for s in range(1,D//2+1):
                add(-h[s-1],-self.df[D-2*s+1])
        self.nv,self.nc=nv,len(C)
        self.S=Solver(name="cadical195",bootstrap_with=C)

    def ge(self,v,t,k): return 1 if k<=0 else self.P.get((v,t,k),-1)
    def branch(self,v,q=None,w=None):
        d,n=self.d,self.n
        A=[self.ge(v,n-1,d)]
        A.extend(-self.ge(j,n-1,d) for j in list(range(v))+list(range(n-v,n)))
        if q is not None: A.extend([self.ge(v,n-1-v,q),-self.ge(v,n-1-v,q+1)])
        if w is not None: A.extend(self.Y[v,k] if x=='U' else -self.Y[v,k] for k,x in enumerate(w,1))
        return A
    def slice(self,s):
        return [-h[s] for h in self.holes]+[-self.df[self.D-2*s]]
    def solve(self,A,budget):
        self.S.conf_budget(budget)
        return self.S.solve_limited(assumptions=A)
    def check(self):
        pos=set(x for x in self.S.get_model() if x>0)
        blue=[(i,j) for i,j in combinations(range(self.n),2) if self.E[i][j] in pos]
        counts=verify(self.n,blue)
        print("model order",self.n,"blue edges",len(blue),"sets tested",
              comb(self.n,8),comb(self.n,4),"counts",counts,flush=True)
        assert counts==(0,0,0)
        if self.n==24:
            print("BLUE EDGE LIST",blue,flush=True)
            raise SystemExit

# Pin the known K23 positive control including its exact slack/deficit slice.
parts=[[0,3,4],[7,8,9,10,12],[11,14,15],[13,16,17,18,19],[21,24,26],[20,22,23,25],[1,2,5,6]]
cls={j:i for i,S in enumerate(parts) for j in S}
keep=[i for i in range(27) if i not in (3,7,13,20)]
T=Test(23,14)
blue={(a,b) for a,b in combinations(range(23),2) if (cls[keep[a]]-cls[keep[b]])%7 not in (0,1,6)}
pins=[T.E[a][b] if (a,b) in blue else -T.E[a][b] for a,b in combinations(range(23),2)]
s=len(blue)-T.minblue
assert T.solve(pins+T.slice(s),30000) is True
T.check()
assert T.solve(pins+T.slice(s-1),30000) is False
T.S.delete()

old={13:int("1ffffffffffffffffffffffffffffffffff80248460430e000010e000000000000302187000008700000000000",16),
     14:int("7fffffffffffffffffffffc04000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",16)}
for d,limit in ((13,175),(14,272)):
    N=Test(24,d); vmax=min(11,N.D//2)
    jobs=[(v,q,w) for v in range(vmax,-1,-1)
          for q in range(max(0,d-v),min(d,23-v)+1) for w in sorted(bank[d,q])]
    live={s:{j for j,(v,q,w) in enumerate(jobs) if old[d]>>j&1 and 2*v<=N.D-2*s}
          for s in range(N.D//2+1)}
    assert old[d].bit_length()<=len(jobs)
    print("degree",d,"CNF",N.nv,N.nc,"initial jobs",old[d].bit_count(),
          "per slack",{s:len(z) for s,z in live.items()},flush=True)
    for length,budget in ((0,1500),(1,900),(2,450),(3,450),(0,6000),(1,4500),(3,2400),(3,10000),(3,60000)):
        calls=0
        # Begin at both ends of the edge spectrum rather than neglecting
        # the dense cases if a sweep reaches its wall-clock limit.
        order=sorted(live,key=lambda s:(min(s,N.D//2-s),s))
        for s in order:
            grouped={}
            for j in sorted(live[s]): grouped.setdefault(jobs[j][:length],[]).append(j)
            for key,ids in grouped.items():
                if monotonic()-start>=limit: break
                A=N.slice(s)+(N.branch(*key) if key else [])
                r=N.solve(A,budget); calls+=1
                if r is True:
                    print("SAT degree/slack/anchor",d,s,key,flush=True)
                    N.check()
                if r is False: live[s].difference_update(ids)
            if monotonic()-start>=limit: break
        print("d, prefix, budget, calls",d,length,budget,calls,
              "unresolved per blue count",{s+153:len(z) for s,z in live.items()},
              "elapsed",round(monotonic()-start,1),flush=True)
        if not any(live.values()) or monotonic()-start>=limit: break
    print("OPEN MASKS degree",d,{s:hex(sum(1<<j for j in z)) for s,z in live.items() if z},flush=True)
    N.S.delete()
```
