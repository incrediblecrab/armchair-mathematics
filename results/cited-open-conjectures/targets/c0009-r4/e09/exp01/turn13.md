```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Width 18, maximum degree 25. Turn 12 leaves only a before every S
# with S rank 0, or a after every S with S rank 2. Reflection sends the
# latter to the former: a full last rank is the entire set of sinks.
# Number positions cyclically: core 0..17, exterior 18..39. Rotate
# ONLY for the red path test, enumerating all true linear window starts.
N=40
K=range(18)
X=range(18,40)
V=range(N)
start=monotonic()
class Formula:
    def __init__(self,n=0): self.n,self.cl=n,[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def both(self,*l):
        z=self.var()
        for v in l: self.add(-z,v)
        self.add(z,*[-v for v in l]); return z
    def thresholds(self,xs,cap):
        one=self.var(); self.add(one)
        hist=[[one]+[-one]*cap]
        for x in xs:
            row=hist[-1]; i=len(hist); new=[one]
            for t in range(1,cap+1):
                if t>i: new.append(-one); continue
                z=self.var(); a,b=row[t],row[t-1]
                self.cl.extend(([-a,z],[-b,-x,z],[-z,a,b],[-z,a,x]))
                new.append(z)
            hist.append(new)
        return hist
    def atmost(self,xs,k):
        enc=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=enc.nv; self.cl.extend(enc.clauses)

f=Formula()
E=[[0]*N for _ in V]
for i,j in combinations(V,2): E[i][j]=E[j][i]=f.var()
two={}
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
# All pairs of core vertices have a common exterior blue neighbor,
# since each has <=6+delta red neighbors exterior and sum(delta)<=8.
for i in K:
    for j in range(i+3,18):
        for h in range(i+2,j): f.add(-two[i,h],-E[h][j])

excess=[]; deg25=[]
for i in V:
    row=f.thresholds([-E[i][j] for j in V if i!=j],23)[-1]
    f.add(row[14]); f.add(-row[23])
    excess.extend(row[15:23]); deg25.append(-row[15])
f.atmost(excess,8)

Q=[f.var() for i in K]
S=[-q for q in Q]
A=[f.var() for _ in range(9)]
f.add(*A); f.atmost(A,1)
for a,z in enumerate(A):
    f.add(-z,deg25[a])
    for i in range(a+1): f.add(-z,Q[i])
    for i in range(a+1,18): f.add(-z,Q[i],E[a][i])

p=(0,9,1,8,2,7,3,6,4,5)
paths=(p,tuple(9-i for i in p))
extremes=[]
for G in (Q,S):
    T=f.thresholds(G,10)
    f.add(T[-1][9]); f.add(-T[-1][10])
    for i,j in combinations(K,2): f.add(-G[i],-G[j],-E[i][j])
    member={}
    for i in K:
        for t in range(max(0,i-9),min(8,i)+1):
            member[i,t]=f.both(G[i],T[i][t],-T[i][t+1])
    extremes.append(([(i,z) for (i,t),z in member.items() if t==0],
                     [(i,z) for (i,t),z in member.items() if t==8]))
    near=[[f.var() for _ in range(9)] for x in K]
    for (i,t),z in member.items():
        for x in K:
            if x!=i:
                f.add(-z,-near[x][t],E[i][x])
                f.add(-z,near[x][t],-E[i][x])
    for x in K:
        for t in range(10):
            guard=[G[x],-T[x][t],T[x][t+1]]
            for o in paths:
                h=o.index(t)
                rs=[o[j] for j in (h-1,h+1) if 0<=j<10]
                f.add(*guard,*[near[x][r-(r>t)] for r in rs])

# S is the entire source rank of the marked neighborhood. Its other 16
# members occur in the exterior in the fixed cyclic order 18..39.
B={}; U={}; W={}; sink={}
for x in X:
    B[x],U[x],W[x],sink[x]=[f.var() for _ in range(4)]
    for a,z in enumerate(A):
        f.add(-z,-B[x],E[a][x]); f.add(-z,B[x],-E[a][x])
    f.add(-B[x],U[x],W[x]); f.add(-U[x],B[x]); f.add(-W[x],B[x])
    f.add(-U[x],-W[x]); f.add(-W[x],sink[x]); f.add(-sink[x],B[x])
f.atmost(list(U.values()),9); f.atmost(list(W.values()),9); f.atmost(list(sink.values()),9)
BT=f.thresholds(list(B.values()),17)[-1]; f.add(BT[16]); f.add(-BT[17])
for x,y in combinations(X,2):
    f.add(-B[x],-B[y],-E[x][y],U[x])
    f.add(-B[x],-B[y],-E[x][y],W[y])
    f.add(-sink[x],-B[y],-E[x][y])
for x in X:
    f.add(-W[x],*[f.both(U[y],E[y][x]) for y in range(18,x)])
    f.add(-U[x],*[f.both(S[i],E[i][x]) for i in K])

# For a Q vertex seeing an earlier S, exterior neighbors in N(a) can
# only be sinks (otherwise a,s,q,x,y is a cyclic blue perimeter).
for j in K:
    hits=[f.both(S[i],E[i][j]) for i in range(j)]
    z=f.var()
    for h in hits: f.add(-h,z)
    for x in X: f.add(-Q[j],-z,-B[x],-E[j][x],sink[x])

def branch(u):
    g=Formula(f.n)
    order=list(range(40-u,40))+list(range(40-u))
    L,R={},{}
    for t in range(2,11):
        for d in range(t-1,40):
            for i in range(40-d):
                j=i+d
                for H,J,sm,inn in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                    z=[] if t==10 else [g.var()]
                    g.add(E[order[i]][order[j]],*([-J[t-1,*inn]] if t>2 else []),*z)
                    if z:
                        H[t,i,j]=z[0]
                        if (t,*sm) in H: g.add(-H[t,*sm],*z)
    for minima,maxima in extremes:
        for x in X:
            # Q+x (and S+x) has an endpoint at x in one orientation.
            for i,z in (maxima if x>=40-u else minima): g.add(-z,E[x][i])
    # Each side of the window sees a common core vertex, hence no blue P4.
    for side in (list(range(18,40-u)),list(range(40-u,40))):
        for i,j in combinations(side,2):
            for h in range(i+2,j): g.add(-two[i,h],-E[h][j])
    return g,order

def verify(model,order):
    pos={v for v in model if v>0}
    b=[[i!=j and E[order[i]][order[j]] in pos for j in V] for i in V]
    t=[[int(i!=j and not b[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j)))
            if i!=j and not b[i][j] else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in combinations(V,2))
    R=sum(t[j][i] for i,j in combinations(V,2))
    C=sum(b[a][v] and b[v][c] and b[c][d] and b[d][e] and b[e][a]
          for a,v,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle row masks in true linear order, absolute bits:",
          [sum(1<<j for j in range(i+1,N) if b[i][j]) for i in V],
          "I,R,C",I,R,C,flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

def ask(s,ass,sec,order):
    timer=Timer(sec,s.interrupt); timer.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()
    if ans: verify(s.get_model(),order)
    return ans

print("Compact degree-25 search, full core interleaving free; base",f.n,len(f.cl),flush=True)
result={}
for u in (0,22,1,21,2,20,3,19,4,18,5,17,6,16,7,15,8,14,9,13,10,12,11):
    if monotonic()-start>266: break
    g,order=branch(u)
    with Solver(name='g4',bootstrap_with=f.cl) as solver:
        solver.append_formula(g.cl)
        if ask(solver,[],1.6,order) is False:
            result[u]=[]
        else:
            remain=[]
            for a in range(8,-1,-1):
                if ask(solver,[A[a]],0.85,order) is not False: remain.append(a)
            result[u]=sorted(remain)
    print("window start",u,"unresolved marked offsets (a before all S):",result[u],
          "elapsed",round(monotonic()-start,1),flush=True)
print("Closed window starts for normalized orientation:",sorted(u for u,r in result.items() if not r))
print("Entire windows closed in both orientations:",
      sorted(u for u in result if result[u]==[] and result.get(22-u)==[]))
```
