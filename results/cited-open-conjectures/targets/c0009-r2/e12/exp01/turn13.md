```python
from itertools import combinations
from time import monotonic
from collections import Counter
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# A (13,12) anchor gives two DISJOINT red cliques in the unknown order.
# Represent both as subsequences with explicit ordinal positions. On C+x
# and D+x+y enforce both traversals directly, without waiting for interval
# rank propagation to discover these implications.
start = monotonic()
N = 32
class CNF:
    def __init__(self):
        self.n = 1
        self.cl = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*l):
        if 1 in l: return
        s=set(l)
        if not any(-a in s for a in s):
            self.cl.append(sorted(s-{-1}))
    def and2(self,a,b):
        if a==-1 or b==-1 or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        z=self.var()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z
    def amo(self,l,k):
        if k==0:
            for a in l:self.add(-a)
        elif len(l)>k:
            enc=CardEnc.atmost(l,k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,enc.nv); self.cl.extend(enc.clauses)

c=CNF()
E=[[-1]*N for _ in range(N)]
for i,j in combinations(range(N),2): E[i][j]=E[j][i]=c.var()
for i,j,k in combinations(range(N),3): c.add(-E[i][j],-E[j][k],-E[i][k])

def clique_track(h):
    member=[c.var() for _ in range(N)]
    # g[i,k]: exactly k clique vertices strictly before position i.
    g=[{k:c.var() for k in range(max(0,h-N+i),min(i,h)+1)} for i in range(N+1)]
    c.add(g[0][0]); c.add(g[N][h])
    loc=[[] for _ in range(h)]
    for i,b in enumerate(member):
        for k,t in g[i].items():
            c.add(-t,b,g[i+1].get(k,-1))
            c.add(-t,-b,g[i+1].get(k+1,-1))
            if k<h and k+1 in g[i+1]:
                loc[k].append((i,c.and2(t,b)))
        c.amo(list(g[i].values()),1)
    for i,j in combinations(range(N),2): c.add(-member[i],-member[j],-E[i][j])
    # z[x,k] is the color from x to the kth clique member.
    z=[[c.var() for k in range(h)] for x in range(N)]
    for k,options in enumerate(loc):
        c.add(*(v for i,v in options))
        for i,v in options:
            for x in range(N):
                c.add(-v,-z[x][k],E[x][i])
                c.add(-v,z[x][k],-E[x][i])
    return member,g,z

C,gC,zC=clique_track(13)
D,gD,zD=clique_track(12)
U=[c.var() for i in range(N)]
V=[c.var() for i in range(N)]
for i in range(N):
    c.add(-C[i],-D[i]); c.add(-U[i],D[i]); c.add(-V[i],C[i])
    for j in range(N):
        c.add(-U[i],-C[j],E[i][j]); c.add(-U[i],C[j],-E[i][j])
        c.add(-V[i],-D[j],E[i][j]); c.add(-V[i],D[j],-E[i][j])
c.add(*U); c.amo(U,1); c.add(*V); c.amo(V,1)
# We need only saturated reconstructions. Each remainder vertex has
# a contact on each side, else its edge to that side's anchor is addable.
for x in range(N):
    c.add(C[x],D[x],*zC[x]); c.add(C[x],D[x],*zD[x])

def traversals(m):
    p=[v//2 if v%2==0 else m-1-v//2 for v in range(m)]
    return [list(zip(q,q[1:])) for q in (p,[m-1-i for i in p])]
paths=traversals(14)
for x in range(N):
    for k,gate in gC[x].items():
        seq=list(range(k))+[-1]+list(range(k,13))
        for p in paths:
            contacts=[zC[x][max(seq[i],seq[j])] for i,j in p if min(seq[i],seq[j])<0]
            c.add(C[x],-gate,*contacts)
for x,y in combinations(range(N),2):
    for a,ga in gD[x].items():
        for b,gb in gD[y].items():
            if not 0<=b-a<=y-x-1: continue
            seq=list(range(a))+[-1]+list(range(a,b))+[-2]+list(range(b,12))
            for p in paths:
                hits=[]
                for i,j in p:
                    s,t=sorted((seq[i],seq[j]))
                    if s>=0: continue
                    if t<0: hits.append(E[x][y])
                    else: hits.append(zD[y if s==-2 else x][t])
                c.add(D[x],D[y],-ga,-gb,*hits)

# Every blue neighborhood is a red clique, so its size is <=13. Since
# U has degree 13, unmarkedness further caps all its neighbors at 12.
# Not enforcing the prohibition on all other high-high edges is a relaxation.
for i in range(N):
    ls=[E[i][j] for j in range(N) if i!=j]
    c.amo(ls+[C[i]],13)

L,R={},{}
cost=[[],[],[]]
def at(row,k): return 1 if k<=1 else row[k] if k<len(row) else -1
def update(v,old,opp,b):
    c.add(-old,v); c.add(b,-opp,v)
    c.add(-v,old,-b); c.add(-v,old,opp)
for d in range(N):
    for i in range(N-d):
        j=i+d; h=min(13,d+1)
        l=[1,1]+[c.var() for _ in range(2,h+1)]
        r=[1,1]+[c.var() for _ in range(2,h+1)]
        L[i,j],R[i,j]=l,r
        if not i: cost[0].extend(-v for v in l[2:])
        if j==31: cost[1].extend(-v for v in r[2:])
        if d==0: continue
        x,y,b=R[i,j-1],L[i+1,j],E[i][j]
        # With no excess a red edge sends x+1 to L and y+1 to R,
        # making the recurrence propagate in both directions. Each
        # extra unit is one of at most two tokens in the whole triangle.
        e1=c.var() if d>=3 else -1
        e2=c.var() if d>=4 else -1
        for e in (e1,e2):
            if e!=-1: cost[2].append(e); c.add(-e,-b)
        c.add(-e2,e1)
        for k in range(2,min(14,d+1)+1):
            vl,vr=at(l,k),at(r,k)
            update(vl,at(y,k),at(x,k-1),b)
            update(vr,at(x,k),at(y,k-1),b)
            c.add(-vl,at(l,k-1)); c.add(-vr,at(r,k-1))
            c.add(b,-vl,at(r,k-1)); c.add(b,-vr,at(l,k-1))
            for t,gate in ((0,e1),(1,e2),(2,-1)):
                c.add(b,gate,-vl,at(x,k-1-t))
                c.add(b,gate,-vr,at(y,k-1-t))

def bounded(ls,k):
    b=c.var()
    if not k:
        for x in ls: c.add(-b,-x)
    else:
        enc=CardEnc.atmost(ls,k,top_id=c.n,encoding=EncType.seqcounter)
        c.n=max(c.n,enc.nv)
        c.cl.extend([-b,*cl] for cl in enc.clauses)
    return b
bounds=[[bounded(ls,k) for k in (0,1,2)] for ls in cost]
# A blue short-boundary edge can spoil two distinct full ranks.
for rev in (0,1):
    for i,j in combinations(range(13),2):
        x,y=(31-i,31-j) if rev else (i,j)
        for m in (i+j+1,i+j+2):
            if m<=13:
                full=R[32-m,31][m] if rev else L[0,m-1][m]
                c.add(-E[x][y],-full)
        if i+j<=12:c.add(-bounds[rev][0],-E[x][y])
        if i+j<=11:c.add(-bounds[rev][1],-E[x][y])

def certify(model):
    blue=lambda i,j:int(E[i][j] in model)
    mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(N),2)))
    ll=[[1]*N for _ in range(N)]; rr=[[1]*N for _ in range(N)]
    for j in range(N):
        for i in range(j-1,-1,-1):
            x,y=rr[i][j-1],ll[i+1][j]
            ll[i][j],rr[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=max(map(max,ll)),max(map(max,rr))
    tri=sum(blue(i,j)*blue(i,k)*blue(j,k) for i,j,k in combinations(range(N),3))
    assert 190<=mask.bit_count()<=191 and max(ranks)<=13 and tri==0
    print("COUNTEREXAMPLE:",hex(mask),"blue edges",mask.bit_count(),
          "greatest-/least-first ranks",ranks,"blue triangles",tri,flush=True)

cases=[(0,0,2),(0,1,1),(0,2,0),(1,1,0)]
print("symbolic seven-remainder anchor with ordinal clique projections:",
      c.n,"variables",len(c.cl),"clauses",flush=True)
done=[]; slices=Counter(); hit=False
with Solver(name="cadical195",bootstrap_with=c.cl) as solver:
    while len(done)<len(cases) and monotonic()-start<246 and not hit:
        for case in cases:
            if case in done or monotonic()-start>=246:continue
            ass=[b[k] for b,k in zip(bounds,case)]
            solver.conf_budget(18000)
            res=solver.solve_limited(assumptions=ass); slices[case]+=1
            if res is False:
                done.append(case); solver.add_clause([-x for x in ass])
                print("UNSAT",case,"slices",slices[case],"elapsed",round(monotonic()-start,1),flush=True)
            elif res is True:
                certify(set(solver.get_model())); hit=True; break
        if sum(slices.values())%16==0:
            print("slices",dict(slices),"elapsed",round(monotonic()-start,1),flush=True)
    print("seven-case e=191 exhausted allocations",done,
          "unresolved",sorted(set(cases)-set(done)) if not hit else "witness",
          "stats",solver.accum_stats(),flush=True)
```
