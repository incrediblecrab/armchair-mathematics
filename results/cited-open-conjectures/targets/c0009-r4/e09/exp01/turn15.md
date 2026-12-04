```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Width 18, degree 25. Strengthen completion by classifying EVERY blue
# edge, not just edges at the marked anchor. For a blue uv there is a
# common neighbor: d(u)+d(v)-40 >= 10-delta_u-delta_v >= 2.
# Orient u->v if the open cyclic arc (u,v) has no common neighbor.
# Otherwise orient v->u if (v,u) is empty of common neighbors; call the
# edge bilateral if both arcs contain one. At each vertex its outgoing,
# incoming and bilateral neighbors are three RED CLIQUES: respectively
# sources, sinks, and vertices with both predecessor and successor in
# its cyclically ordered blue neighborhood. A blue edge between two
# members of the third class gives a forward P4 there.
N=40
V=range(N)
K=range(18)
start=monotonic()
class Formula:
    def __init__(self,n=0): self.n,self.cl=n,[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def both(self,*l):
        z=self.var()
        for v in l: self.add(-z,v)
        self.add(z,*[-v for v in l])
        return z
    def thresholds(self,xs,cap):
        one=self.var(); self.add(one)
        hist=[[one]+[-one]*cap]
        for x in xs:
            row=hist[-1]; new=[one]
            for t in range(1,cap+1):
                if t>len(hist): new.append(-one); continue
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
D=[[0]*N for _ in V]
M=[[0]*N for _ in V]
for i,j in combinations(V,2):
    e=E[i][j]=E[j][i]=f.var()
    a=D[i][j]=f.var(); b=D[j][i]=f.var()
    m=M[i][j]=M[j][i]=f.var()
    f.add(-e,a,b,m)
    for x in (a,b,m): f.add(-x,e)
    for x,y in combinations((a,b,m),2): f.add(-x,-y)

# The third vertex of a blue triangle determines the only permitted
# orientation of each one-sided edge. Two bilateral edges cannot meet in
# a blue triangle. Keep the unrestricted five-perimeter clauses as well.
two={}
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i,j,k in combinations(V,3):
    for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
        f.add(-D[b][a],-E[b][c],-E[c][a])
        f.add(-M[a][b],-M[b][c],-E[c][a])
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])

def arc(i,j):
    return [(i+t)%N for t in range(1,(j-i)%N)]
for i,j in combinations(V,2):
    for a,b in ((i,j),(j,i)):
        w=arc(a,b)
        if not w: f.add(-M[i][j]); continue
        # A bilateral edge has a common neighbor on this arc. A one-sided
        # edge oriented b->a also needs a common neighbor here.
        hits=[f.both(E[a][x],E[b][x]) for x in w]
        f.add(-M[i][j],*hits); f.add(-D[b][a],*hits)

excess=[]; deg25=[]
for i in V:
    row=f.thresholds([-E[i][j] for j in V if i!=j],23)[-1]
    f.add(row[14]); f.add(-row[23])
    excess.extend(row[15:23]); deg25.append(-row[15])
    roles=([D[i][j] for j in V if i!=j],
           [D[j][i] for j in V if i!=j],
           [M[i][j] for j in V if i!=j])
    for role in roles:
        T=f.thresholds(role,10)[-1]
        f.add(-T[10])
        for h in range(7):
            # delta <= h implies every role size >= 7-h.
            f.add(row[15+h],T[7-h])
f.atmost(excess,8)

Q=[f.var() for i in K]
S=[-v for v in Q]
A=[f.var() for _ in range(9)]
f.add(*A); f.atmost(A,1)
for a,z in enumerate(A):
    f.add(-z,deg25[a])
    for i in range(a+1): f.add(-z,Q[i])
    for i in range(a+1,18):
        # Width-18 normalized survivors have a before all S, rank 0.
        f.add(-z,Q[i],D[a][i])

p=(0,9,1,8,2,7,3,6,4,5)
paths=(p,tuple(9-i for i in p))
extremes=[]
for G in (Q,S):
    T=f.thresholds(G,10); f.add(T[-1][9]); f.add(-T[-1][10])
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
            for o in paths:
                h=o.index(t)
                rs=[o[j] for j in (h-1,h+1) if 0<=j<10]
                f.add(G[x],-T[x][t],T[x][t+1],*[near[x][r-(r>t)] for r in rs])
for i in K:
    for j in range(i+3,18):
        for h in range(i+2,j): f.add(-two[i,h],-E[h][j])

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
    for mins,maxs in extremes:
        for x in range(18,40):
            for i,z in (maxs if x>=40-u else mins): g.add(-z,E[x][i])
    return g,order

def verify(model,o):
    pos=set(v for v in model if v>0)
    B=[[i!=j and E[o[i]][o[j]] in pos for j in V] for i in V]
    t=[[int(i!=j and not B[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j)))
            if i!=j and not B[i][j] else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in combinations(V,2))
    R=sum(t[j][i] for i,j in combinations(V,2))
    C=sum(B[a][b] and B[b][c] and B[c][d] and B[d][e] and B[e][a]
          for a,b,c,d,e in combinations(V,5))
    print("CANDIDATE upper-triangular blue row masks, absolute linear indices:",
          [sum(1<<j for j in range(i+1,N) if B[i][j]) for i in V],
          "I,R,C",I,R,C,flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

def ask(s,ass,sec,o):
    timer=Timer(sec,s.interrupt); timer.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()
    if ans: verify(s.get_model(),o)
    return ans

# Reopen only still-unresolved cells. In the first two windows, closing
# the normalized orientation also closes the entire window by reflection.
cells={0:[3,4,5],1:[2,3,4,5],20:[4],2:[1,2,3,4,5],
       3:[1,2,3,4,5],19:[0,1,2,3,4,5],4:[1,2,3,4,5],18:[0,1,2,4,5]}
print("All-anchor edge-role model:",f.n,"variables",len(f.cl),"clauses",flush=True)
for u,marks in cells.items():
    if monotonic()-start>258: break
    g,order=branch(u)
    with Solver(name='g4',bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        for a in marks:
            if monotonic()-start>263: break
            ass=[A[a]]
            if ask(s,ass,2.0,order) is False:
                print("UNSAT window,mark",u,a,flush=True); continue
            # Split by the first S; all other core membership remains free.
            rest=[]
            for first in range(a+1,10):
                case=ass+Q[:first]+[S[first]]
                if ask(s,case,0.75,order) is not False: rest.append(first)
            left={}
            for first in rest:
                case=ass+Q[:first]+[S[first]]
                if ask(s,case,0.6,order) is False: continue
                # Last Q can precede first S only in the two-run word.
                lasts=([8] if first==9 else list(range(max(8,first+1),18)))
                unk=[]
                for last in lasts:
                    if ask(s,case+[Q[last]]+S[last+1:],0.18,order) is not False:
                        unk.append(last)
                if unk: left[first]=unk
            print("window,mark",u,a,"unresolved {first S:[last Q]}",
                  left,"elapsed",round(monotonic()-start,1),flush=True)
```
