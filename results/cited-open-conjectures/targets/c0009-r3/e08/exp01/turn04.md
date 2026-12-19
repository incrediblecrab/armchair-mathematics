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
    m = len(e)
    L = R = e
    for k in range(3, 9):
        A = [[0]*m for _ in e]
        B = [[0]*m for _ in e]
        for j in range(k-1, m):
            s = 0
            for i in range(j-k+1, -1, -1):
                s |= R[i+1][j]
                A[i][j] = s & e[i][j]
        for i in range(m-k+1):
            s = 0
            for j in range(i+k-1, m):
                s |= L[i][j-1]
                B[i][j] = s & e[i][j]
        L, R = A, B
    result = 0
    for i, j in combinations(range(m), 2):
        result |= L[i][j] | R[i][j]
    return result

bank = {}
for d, u in ((13,7), (13,6), (14,7)):
    m = d+1
    words = []
    for U in combinations(range(d), u):
        w = ''.join('U' if i in U else 'W' for i in range(d))
        if all(w[:i].count('W')+w[i:].count('U') <= 7 for i in range(m)):
            words.append(w)
    assert len(words) == 429
    allw = (1 << len(words))-1
    U = [0]+[sum(1 << t for t,w in enumerate(words) if w[i]=='U') for i in range(d)]
    red = [[0]*m for _ in range(m)]
    for i,j in combinations(range(1,m),2):
        red[i][j] = red[j][i] = allw ^ (U[i] & ~U[j])
    for q in range(d+1):
        # q blue neighbors after v in the natural order; cut just before
        # circular anchor q+1, or before v when q=d.
        c = (q+1) % m
        order = list(range(c,m))+list(range(c))
        fail = forced_path([[red[i][j] for j in order] for i in order])
        bank.setdefault((d,q), []).extend(w for t,w in enumerate(words) if not (fail>>t)&1)
assert {d:sum(len(bank[d,q]) for q in range(d+1)) for d in (13,14)} == {13:414,14:131}

class Natural:
    def __init__(self,d,n=24):
        self.d,self.n = d,n
        self.nv=1
        self.C=C=[[1]]
        def new():
            self.nv += 1
            return self.nv
        def add(*cl):
            if 1 not in cl: C.append([x for x in cl if x != -1])
        def cap(xs,k):
            if k>=len(xs): return
            f=CardEnc.atmost(xs,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=max(self.nv,f.nv)
            C.extend(f.clauses)
        V=range(n)
        self.E=E=[[0]*n for _ in V]
        O=[[0]*n for _ in V]
        for i,j in combinations(V,2):
            E[i][j]=E[j][i]=new()
            O[i][j],O[j][i]=new(),new()
            add(-O[i][j],E[i][j]); add(-O[j][i],E[i][j])
            add(-E[i][j],O[i][j],O[j][i]); add(-O[i][j],-O[j][i])
        # Every blue triangle must be oriented clockwise. This is safe:
        # opposite demands on an edge give common blue neighbors on the
        # two opposite arcs, i.e. a forbidden perimeter. Triangle-free
        # edges may be oriented arbitrarily. Out/in at v give U/W.
        for a,b,c in combinations(V,3):
            for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                add(-O[y][x],-E[x][z],-E[y][z])
        for a,b,c,e in combinations(V,4):
            add(-E[a][b],-E[b][c],-E[c][e],-E[a][e])

        # Prefix envelopes of the two inward red traversals, in actual
        # natural order. Length eight is prohibited, not merely penalized.
        L={}; R={}
        for k in range(2,9):
            for i,j in combinations(V,2):
                if j-i<k-1: continue
                l=L[k,i,j]=new() if k<8 else -1
                r=R[k,i,j]=new() if k<8 else -1
                if k<8:
                    add(-L.get((k,i,j-1),-1),l)
                    add(-R.get((k,i+1,j),-1),r)
                a=R[k-1,i+1,j] if k>2 else 1
                b=L[k-1,i,j-1] if k>2 else 1
                add(E[i][j],-a,l); add(E[i][j],-b,r)

        # Exact prefix counts in the circular list after each vertex.
        # Rank bits are linked to the orientations of actual blue edges.
        self.P=P={}; self.Y=Y={}
        deficits=[]
        for v in V:
            order=list(range(v+1,n))+list(range(v))
            for k in range(1,d+1): Y[v,k]=new()
            def get(t,k):
                if k<=0: return 1
                return P.get((v,t,k),-1)
            for t,x in enumerate(order,1):
                e=E[v][x]
                for k in range(1,min(t,d)+1):
                    z=P[v,t,k]=new()
                    a,b=get(t-1,k),get(t-1,k-1)
                    add(-a,z); add(-b,-e,z)
                    add(-z,a,b); add(-z,a,e)
                    y=Y[v,k]
                    add(-e,-b,a,-y,O[v][x])
                    add(-e,-b,a,y,O[x][v])
                add(-get(t-1,d),-e)
            cap([O[v][x] for x in order],7)
            cap([O[x][v] for x in order],7)
            deficits.extend(-get(n-1,k) for k in range(1,d+1))
            for deg in range(13,d+1):
                degcond=[get(n-1,deg),-get(n-1,deg+1)]
                for q in range(max(0,deg-v),min(deg,n-1-v)+1):
                    words=bank[deg,q]
                    cond=degcond+[get(n-1-v,q),-get(n-1-v,q+1)]
                    guard=[-x for x in cond]
                    # Word table at every high-degree vertex. The cut is
                    # read from the prefix count, never chosen independently.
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
        self.S=Solver(name="cadical195",bootstrap_with=C)

    def ge(self,v,t,k):
        return 1 if k==0 else self.P.get((v,t,k),-1)

    def run(self,v,q,w,budget,nearest=True):
        n,d=self.n,self.d
        A=[self.ge(v,n-1,d),self.ge(v,n-1-v,q),-self.ge(v,n-1-v,q+1)]
        A += [self.Y[v,k] if ch=='U' else -self.Y[v,k] for k,ch in enumerate(w,1)]
        if nearest:
            A += [-self.ge(j,n-1,d) for j in list(range(v))+list(range(n-v,n))]
        self.S.conf_budget(budget)
        res=self.S.solve_limited(assumptions=A)
        if res is not True: return res,None
        pos=set(x for x in self.S.get_model() if x>0)
        return True,[(i,j) for i,j in combinations(range(n),2) if self.E[i][j] in pos]

def verify(n,edges):
    blue=set(edges); P=Q=C=0
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        P+=blue.isdisjoint(((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
        Q+=blue.isdisjoint(((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    for a,b,c,d in combinations(range(n),4):
        C+=all(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
    return P,Q,C

def show_model(n,edges):
    counts=verify(n,edges)
    print("order",n,"tested",comb(n,8),comb(n,4),"counts",counts,flush=True)
    assert counts==(0,0,0)
    if n==24: print("K24 BLUE EDGES",edges,flush=True)

# Positive control: an induced anchor graph with every U->W edge blue.
small=Natural(13,n=14)
w=bank[13,13][0]
ok,edges=small.run(0,13,w,10000)
print("anchor control:",w,ok,flush=True)
assert ok is True
show_model(14,edges)
small.S.delete()

for d,limit in ((13,200),(14,270)):
    N=Natural(d)
    # Choose the maximum-degree vertex nearest an endpoint and reflect
    # the whole host if needed. If d=13 the total deficit is <=6, so the
    # first and last v positions already spend 2v<=6 units of deficit.
    vmax=min(11,(24*d-306)//2)
    jobs=[(v,q,w) for v in range(vmax,-1,-1)
          for q in range(max(0,d-v),min(d,23-v)+1) for w in bank[d,q]]
    print("degree",d,"CNF",N.nv,len(N.C),"canonical layout branches",
          Counter(v for v,q,w in jobs),flush=True)
    remaining=jobs
    solved=Counter()
    for budget in (300,1800,8000,40000,150000):
        todo=[]
        for j,(v,q,w) in enumerate(remaining):
            if monotonic()-start>=limit:
                todo.extend(remaining[j:])
                break
            result,edges=N.run(v,q,w,budget)
            if result is True:
                print("candidate max vertex, cut, word:",v,(q+1)%(d+1),w,flush=True)
                show_model(24,edges)
                raise SystemExit
            if result is None: todo.append((v,q,w))
            else: solved[v]+=1
        remaining=todo
        print("degree",d,"budget",budget,"UNSAT by v",dict(solved),
              "unresolved",len(remaining),"seconds",round(monotonic()-start,1),flush=True)
        if not remaining or monotonic()-start>=limit: break
    if len(remaining)<=50: print("remaining (v,q,word)",remaining,flush=True)
    N.S.delete()
```
