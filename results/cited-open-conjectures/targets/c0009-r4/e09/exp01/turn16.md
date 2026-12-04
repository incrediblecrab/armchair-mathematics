```python
from itertools import combinations
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the remaining end-window cells by splitting on all 18 membership
# bits. For a blue 3-path i,j,k in the core, exterior blue neighbors of k
# cannot precede exterior blue neighbors of i along a blue exterior edge.
# Channel this implication in both directions, sharing the two-step states.
N=40
K=range(18)
X=range(18,40)
V=range(N)
start=monotonic()
class F:
    def __init__(self,n=0): self.n=n; self.cl=[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def cap(self,l,k):
        enc=CardEnc.atmost(l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=enc.nv; self.cl.extend(enc.clauses)
    def thresholds(self,l,cap):
        yes=self.var(); self.add(yes)
        row=[yes]+[-yes]*cap
        for i,x in enumerate(l):
            new=[yes]
            for t in range(1,cap+1):
                if t>i+1: new.append(-yes); continue
                z=self.var(); a,b=row[t],row[t-1]
                self.cl.extend(([-a,z],[-b,-x,z],[-z,a,b],[-z,a,x]))
                new.append(z)
            row=new
        return row

f=F()
E=[[0]*N for _ in V]
for i,j in combinations(V,2): E[i][j]=E[j][i]=f.var()
two={}
for i in V:
    for j in range(i+2,N):
        t=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],t)
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
for i in K:
    for j in range(i+3,18):
        for h in range(i+2,j): f.add(-two[i,h],-E[h][j])

exc=[]; D=[]
for i in V:
    t=f.thresholds([-E[i][j] for j in V if j!=i],23)
    f.add(t[14]); f.add(-t[23]); D.append(t)
    exc+=t[15:23]
f.cap(exc,8)

# Along these two disjoint cyclic intervals, a 3-path in one and a
# blue edge in the other cannot be joined at both ends in perimeter order.
def bridges(U,W):
    for y in W:
        left={}; right={}
        for i in U:
            a=left[i]=f.var(); b=right[i]=f.var()
            for x in W:
                if x<y: f.add(-E[i][x],-E[x][y],a)
                if x>y: f.add(-E[i][x],-E[x][y],b)
        for i,j in combinations(U,2): f.add(-E[i][j],-left[j],-right[i])
bridges(K,X)
bridges(X,K)

# All common exterior neighbors of a blue core edge lie on one arc,
# and contain no forward blue P3. If two core vertices have a common
# interior neighbor, their common exterior neighbors are a red clique.
for i,j in combinations(K,2):
    cx=[]
    for x in X:
        z=f.var(); f.add(-E[i][x],-E[j][x],z); cx.append(z)
    tt=f.thresholds(cx,19)
    f.add(-E[i][j],-tt[19])
    if (i,j) in two: f.add(-two[i,j],-tt[10])

paths=((0,9,1,8,2,7,3,6,4,5),(9,0,8,1,7,2,6,3,5,4))
cells={
    0:{3:{6:[15,16,17]}},
    1:{2:{5:[14,15,16,17],6:[14,15,16,17]},3:{6:[14,15,16,17]}},
    2:{1:{2:[15,16,17]},2:{5:[15,16,17]},3:{5:[15,16,17],6:[14]},4:{5:[15,16,17]}},
    3:{1:{2:[15,16,17]},2:{5:[15,16,17]},3:{5:[15,16,17]},4:{5:list(range(11,18))}},
    4:{1:{2:[15,16,17]},2:{5:[15,16,17]},3:{5:[10,11,12,14,15,16,17],6:[10,11,12]},
       4:{5:list(range(10,18))}}
}
def branch(u):
    g=F(f.n)
    o=list(range(40-u,40))+list(range(40-u))
    L,R={},{}
    for t in range(2,11):
        for d in range(t-1,40):
            for i in range(40-d):
                j=i+d
                for H,J,sm,inn in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                    z=[] if t==10 else [g.var()]
                    g.add(E[o[i]][o[j]],*([-J[t-1,*inn]] if t>2 else []),*z)
                    if z:
                        H[t,i,j]=z[0]
                        if (t,*sm) in H: g.add(-H[t,*sm],*z)
    return g,o

def verify(m,o):
    pos=set(i for i in m if i>0)
    B=[[i!=j and E[o[i]][o[j]] in pos for j in V] for i in V]
    t=[[int(i!=j and not B[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j))) if i!=j and not B[i][j]
            else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in combinations(V,2))
    R=sum(t[j][i] for i,j in combinations(V,2))
    C=sum(B[a][b] and B[b][c] and B[c][d] and B[d][e] and B[e][a]
          for a,b,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle row masks in linear order, absolute indices:",
          [sum(1<<j for j in range(i+1,N) if B[i][j]) for i in V],"I,R,C",I,R,C,flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

def solve(s,ass,sec,o):
    clock=Timer(sec,s.interrupt); clock.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        clock.cancel(); clock.join(); s.clear_interrupt()
    if ans: verify(s.get_model(),o)
    return ans

for u,marks in cells.items():
    if monotonic()-start>266: break
    g,o=branch(u)
    ids={}; cases=[]
    def full(q):
        if q in ids: return ids[q]
        z=ids[q]=g.var()
        for i,j in combinations(q,2): g.add(-z,-E[i][j])
        for x in V:
            if x in q: continue
            t=sorted((*q,x),key=o.index); r=t.index(x)
            cc=set()
            for p in paths:
                h=p.index(r)
                cc.add(tuple(sorted(E[x][t[p[j]]] for j in (h-1,h+1) if 0<=j<10)))
            for c in cc:
                if not any(set(b)<set(c) for b in cc): g.add(-z,*c)
        return z

    for a,byfirst in marks.items():
        for first,lasts in byfirst.items():
            for last in lasts:
                for mid in combinations(range(first+1,last),8-first):
                    q=(*range(first),*mid,last)
                    S=tuple(i for i in K if i not in q)
                    ass=[full(q),full(S),-D[a][15],*[E[a][i] for i in S]]
                    cases.append((sum(1<<i for i in q),a,ass))
    print("window",u,"explicit marked interleavings",len(cases),"distinct cliques",len(ids),flush=True)
    # All failed cases are actual UNSAT returns. Conflict budgets and
    # deadlines only leave cases unresolved, never count them as excluded.
    with Solver(name="m22",bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        left=cases
        expire=min(start+267,monotonic()+max(30,(264-(monotonic()-start))/(5-u)))
        for budget in (100,450,1800):
            nxt=[]
            for idx,(mask,a,ass) in enumerate(left):
                if monotonic()>=expire:
                    nxt.extend(left[idx:]); break
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=ass)
                if ans: verify(s.get_model(),o)
                if ans is None: nxt.append((mask,a,ass))
            left=nxt
            print("budget",budget,"remaining",len(left),"elapsed",round(monotonic()-start,1),flush=True)
            if not left or monotonic()>=expire: break
        if left and len(left)<=100:
            s.conf_budget(-1)
            rem=[]
            for idx,(mask,a,ass) in enumerate(left):
                sec=(expire-monotonic())/(len(left)-idx)
                if sec<0.03: rem.extend(left[idx:]);break
                if solve(s,ass,min(3,sec),o) is not False: rem.append((mask,a,ass))
            left=rem
    print("FINAL",u,"UNSAT",len(cases)-len(left),"unresolved",len(left),
          "by mark",dict(Counter(a for _,a,_ in left)),
          "residual (Q mask,mark)" if len(left)<=100 else "first ten",
          [(m,a) for m,a,_ in (left if len(left)<=100 else left[:10])],flush=True)
```
