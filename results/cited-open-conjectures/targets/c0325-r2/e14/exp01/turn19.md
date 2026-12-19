```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
import networkx as nx

def bits(t):
    while t:
        a=t&-t
        yield a.bit_length()-1
        t-=a

@lru_cache(None)
def flats(n,T):
    return T+tuple(f for i,j in combinations(range(n),2) for f in [(1<<i)|(1<<j)]
                   if all(f&t!=f for t in T))

class CNF:
    def __init__(self):
        self.p=IDPool()
        self.c=[]
    def amo(self,v):
        self.c.extend([[-x,-y] for x,y in combinations(v,2)])
    def one(self,v):
        self.c.append(v)
        self.amo(v)
    def row(self,N):
        v=[self.p.id() for _ in range(N)]
        self.one(v)
        return v

# Audit: blue index 6 at k=6 occurs in BOTH lists in turns 6 and 7
# for red (252,263), but turn 10 ran only indices 5,9,11.
def omitted11():
    V=(35,44,69,90,134,265,529,1044,2016)
    F=flats(11,V)
    hist=Counter()
    for z in range(11):
        R=tuple(f^(1<<z) for f in F if f>>z&1)
        if len(R)>3: continue
        R+=(0,)*(3-len(R))
        for rows in set(permutations(R)):
            for marks in ((11,13,12),(11,12,13)):
                if marks[1]==13 and rows[0]>rows[2]: continue
                H={u:i for i,(r,a) in enumerate(zip(rows,marks)) for u in list(bits(r))+[a]}
                P=sorted(H)
                def pair(i,j): return tuple(sorted((i,j)))
                for vert in (1,3,5):
                    s=CNF(); c=s.c
                    X={}; non=[]
                    for f in F:
                        if f>>z&1: continue
                        x=s.row(13); non.append((f,x))
                        for p in combinations(bits(f),2): X[p]=x
                    central=s.row(13); c.append([central[vert]])
                    for i,j in combinations(P,2):
                        if H[i]!=H[j] and (i,j) not in X:
                            X[i,j]=central if i>=11 else s.row(13)
                    for a in range(11,14):
                        for d in range(1,13,2):
                            v=[X[pair(i,a)][d] for i in P if i<11 and H[i]!=H[a]]
                            if d==vert or a==13: c.extend([[-u] for u in v])
                            else: s.one(v)
                    for i in P:
                        if i>=11: continue
                        s.one([X[pair(i,a)][d] for a in (11,12) if H[a]!=H[i]
                               for d in range(1,13,2) if d!=vert])
                        for d in range(1,13,2): s.amo([x[d] for f,x in non if f>>i&1])
                    uses={}
                    for f,x in non:
                        e=s.p.id()
                        for d,u in enumerate(x): c.append([-u,-e if d%2 else e])
                        left=set(range(3))-{H[i] for i in bits(f)}
                        if not left: c.append([-e]); continue
                        a=marks[left.pop()]
                        for i in bits(f):
                            uses.setdefault((a,i),[]).append(e)
                            for d in range(0,13,2): c.append([-x[d],X[pair(a,i)][d]])
                    for v in uses.values(): s.amo(v)
                    O={}
                    for i,j in combinations(P,2):
                        if H[i]==H[j]: O[i,j]=[s.p.id()]*12; continue
                        v=[]
                        for k in range(12):
                            u=s.p.id(); v.append(u if H[i]<H[j] else -u)
                            for d,x in enumerate(X[i,j]): c.append([-x,u if d>k else -u])
                        O[i,j]=v
                    for i,j,k in combinations(P,3):
                        for x,y,w in set(zip(O[i,j],O[j,k],O[i,k])):
                            c.extend(([-x,-y,w],[x,y,-w]))
                    with Solver(name='cadical195',bootstrap_with=c) as solver:
                        hist[str(solver.solve())]+=1
    print("b=11 omitted intersection, blue index 6, all symmetry-reduced tests:",dict(hist),flush=True)

omitted11()

# Six reds and h on the line at infinity, with two finite reds A,B.
# Each center has six occupied red rays and needs a blue secant.
# At n=8 it has one exceptional double, no spare blue; AB has marked
# direction since an unmarked AB must contain exactly one blue.
# Thus the 10 finite points determine <=7+2=9 directions, impossible.
# At n=9, apply Ungar to the TEN points consisting of blues + A or B.
# Each center needs one exceptional double and one spare ordinary ray;
# otherwise there are <=9 directions. All seven marked directions and
# the two exceptional directions are distinct and active among blues:
# red directions witness blue pairs, while h cannot join a center ray.
for n in (8,9):
    cases=[]
    for a in range(2,n-5):
        for b in range(2,n-5):
            spare=(n-6-a,n-6-b)
            if n==8:
                hi=7+2+sum(spare)
                if hi>=2*((n+2)//2): cases.append((a,b,spare))
            else:
                if all(7+2+u>=2*((n+1)//2) for u in spare): cases.append((a,b,spare))
    print("direction-count survivors b",n,"(exception sizes, spare counts)",cases,flush=True)

def matching(F,k=0,u=0):
    yield ()
    for i in range(k,len(F)):
        if not F[i]&u:
            for g in matching(F,i+1,u|F[i]): yield (F[i],)+g

def canon(n,T):
    E=set(T); inc=[[t for t in T if t>>i&1] for i in range(n)]
    twin=[sum(1<<j for j in range(n) if all(t>>j&1 or (t^(1<<i)^(1<<j)) in E for t in inc[i])
              and all(t>>i&1 or (t^(1<<i)^(1<<j)) in E for t in inc[j])) for i in range(n)]
    def f(G):
        while True:
            H=[]
            for g in G:
                d={}
                for i in bits(g):
                    k=tuple(sorted(tuple((t&a).bit_count() for a in G) for t in inc[i]))
                    d[k]=d.get(k,0)|(1<<i)
                H.extend(d[k] for k in sorted(d))
            if len(H)==len(G): break
            G=H
        cand=[(g.bit_count(),k) for k,g in enumerate(G) if g.bit_count()>1]
        if not cand:
            v=[g.bit_length()-1 for g in G]
            return tuple(sorted(sum(((t>>i)&1)<<j for j,i in enumerate(v)) for t in T))
        _,k=min(cand)
        u=G[k]; ans=None
        while u:
            a=u&-u; u&=~twin[a.bit_length()-1]
            z=f(G[:k]+[a,G[k]^a]+G[k+1:])
            if ans is None or z<ans: ans=z
        return ans
    return f([(1<<n)-1])

@lru_cache(None)
def spaces(n):
    if n==2: return ((),)
    Z=set()
    for T in spaces(n-1):
        for g in matching(flats(n-1,T)):
            Z.add(canon(n,tuple(set(T)-set(g))+tuple(t|(1<<(n-1)) for t in g)))
    return sorted(Z)

def reps(T):
    n=9; F=flats(n,T)
    D=[t for t in F if t.bit_count()==2]
    allpairs={tuple(sorted((a,b))) for a,b in combinations(D,2) if not a&b}
    G=nx.Graph()
    for i in range(n): G.add_node(i,kind=1)
    for t in T:
        G.add_node(512+t,kind=t.bit_count())
        G.add_edges_from((i,512+t) for i in bits(t))
    aut=list(nx.algorithms.isomorphism.GraphMatcher(G,G,node_match=lambda a,b:a==b).isomorphisms_iter())
    while allpairs:
        a,b=min(allpairs)
        orbit={tuple(sorted(sum(1<<p[i] for i in bits(t)) for t in (a,b))) for p in aut}
        allpairs-=orbit
        yield a,b

def test(T,a,b,budget):
    n=9; F=flats(n,T); A,B=9,10
    s=CNF(); c=s.c
    X=[s.row(18) for f in F]
    S={p:x for f,x in zip(F,X) for p in combinations(bits(f),2)}
    # Nine distinct blue directions; start with exceptional a. Ordinary
    # nonblue directions fall in the open gaps and need not be distinct.
    c.append([X[F.index(a)][0]])
    eb=X[F.index(b)]
    c.append([eb[d] for d in (2,4,6,8)])  # reverse cyclic order if necessary
    for x in X: c.extend([[-v] for v in x[1::2]])
    for d in range(0,18,2):
        c.append([x[d] for x in X])
        for i in range(n): s.amo([x[d] for f,x in zip(F,X) if f>>i&1])
        if d:
            for f,x in zip(F,X):
                if f!=b: c.append([-eb[d],-x[d]])
        else:
            c.extend([[-x[0]] for f,x in zip(F,X) if f!=a])
    for z,exc in ((A,a),(B,b)):
        for i in range(n):
            if exc>>i&1: S[i,z]=X[F.index(exc)]
            else:
                x=s.row(18); S[i,z]=x; c.append([-x[0]])
                for d in range(2,18,2): c.append([-eb[d],-x[d]])
    h=s.row(9); c.append([-h[0]])
    ab=s.row(18); S[A,B]=ab
    c.append([-ab[0]])
    w=[s.p.id() for i in range(n)]; hab=s.p.id(); s.one(w+[hab])
    for i in bits(a|b): c.append([-w[i]])
    for i in range(n):
        for d in range(18):
            c.extend(([-w[i],-ab[d],S[i,A][d]],[-w[i],-ab[d],S[i,B][d]]))
        c.append([w[i]]+[S[i,z][d] for z in (A,B) if not ((a if z==A else b)>>i&1)
                          for d in range(2,18,2)])
    for d in range(2,18,2):
        hr=h[d//2]; c.extend(([-eb[d],-hr],[-eb[d],-ab[d]],[-hr,-ab[d],hab],[-hab,-hr,ab[d]]))
        for z,exc in ((A,a),(B,b)):
            s.one([S[i,z][d] for i in range(n) if not exc>>i&1]+[eb[d],hr])
        for i in range(n):
            c.append([-S[i,A][d],-S[i,B][d],w[i]])
            for f,x in zip(F,X):
                if f not in (a,b) and f>>i&1:
                    c.extend(([-x[d],-S[i,A][d]],[-x[d],-S[i,B][d]]))
    O={p:[s.p.id() for d in range(18)] for p in S}
    for p,o in O.items():
        for d,u in enumerate(o):
            v=o[d+1] if d<17 else -o[0]
            x=S[p][d]
            c.extend(([-x,u,v],[-x,-u,-v],[x,-u,v],[x,u,-v]))
    for i,j,k in combinations(range(11),3):
        for u,v,w0 in zip(O[i,j],O[j,k],O[i,k]):
            c.extend(([-u,-v,w0],[u,v,-w0]))
        for d in range(0,18,2):
            x,y,z=S[i,j][d],S[j,k][d],S[i,k][d]
            if len({x,y,z})>1: c.extend(([-x,-y,z],[-x,-z,y],[-y,-z,x]))
    c.append([O[0,1][0]])
    with Solver(name='cadical195',bootstrap_with=c) as solver:
        solver.conf_budget(budget)
        return solver.solve_limited()

def possible(T,a,b):
    # All seven ideal marks together with every nonempty blue subset.
    F=flats(9,T)
    for u in range(1,512):
        n=u.bit_count()
        m=n*(n-1)//2+7*n-4
        for f in F:
            k=(f&u).bit_count()
            if k>=3: m-=k*(k-1)//2+k-3
            if k>=2 and f not in (a,b): m-=k+1
        if m<3: return False
    return True

start=monotonic()
todo=[]
for T in spaces(9):
    W=sum(t.bit_count()-1 for t in flats(9,T))
    if W not in (20,23,24,25,26) or max(t.bit_count() for t in T)>6: continue
    for a,b in reps(T):
        if possible(T,a,b): todo.append((W,T,a,b))
todo.sort(key=lambda t:(t[0],-max(f.bit_count() for f in t[1]),t[1:]))
print("b=9 six reds+h, exact exceptional-pair orbits after subset bound:",len(todo),
      "by W",dict(Counter(t[0] for t in todo)),flush=True)
hist=Counter(); alive=[]; tried=0
for W,T,a,b in todo:
    if monotonic()-start>235: break
    ans=test(T,a,b,1800)
    tried+=1; hist[W,str(ans)]+=1
    if ans is not False: alive.append((W,T,a,b,ans))
    if tried%200==0: print("tested",tried,dict(hist),flush=True)
print("b=9 tested",tried,"untested",len(todo)-tried,"status",dict(hist),
      "first nonexclusions",alive[:4],"elapsed",round(monotonic()-start,1),flush=True)
```
