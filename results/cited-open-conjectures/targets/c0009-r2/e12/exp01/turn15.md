```python
from collections import Counter
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Direct seven-remainder reconstruction. Test ALL triangle-free T types
# simultaneously at the low pentagon sums left unfinished on turn 14.
# Fix u in B=N(v), v in A=N(u). Every path x-t-y, x in A-v, y in B-u,
# closes an anchored pentagon. If S bounds all anchored pentagon sums,
# then max_degree_A_contact(t)+degree(t)+max_degree_B_contact(t)<=S-25.
start = monotonic()
A=list(range(13)); B=list(range(13,25)); T=list(range(25,32))
v,u=A[0],B[0]
atlas=[g for g in nx.graph_atlas_g() if len(g)==7 and not any(nx.triangles(g).values())]
print("triangle-free seven-vertex remainder types",len(atlas),flush=True)

class CNF:
    def __init__(self):
        self.n=1; self.cl=[[1]]
    def var(self):
        self.n+=1; return self.n
    def add(self,*l):
        if 1 in l:return
        s=set(l);s.discard(-1)
        if not any(-t in s for t in s):self.cl.append(sorted(s))
    def both(self,x,y):
        if -1 in (x,y) or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        z=self.var();self.add(-z,x);self.add(-z,y);self.add(z,-x,-y)
        return z
    def amo(self,l,k):
        k-=l.count(1);l=[x for x in l if abs(x)>1]
        if k<0:self.add()
        elif k==0:self.cl.extend([-x] for x in l)
        elif k<len(l):
            s=CardEnc.atmost(l,k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,s.nv);self.cl.extend(s.clauses)
    def count(self,l):
        fixed=l.count(1); l=[x for x in l if abs(x)>1]
        def rec(xs):
            if not xs:return [1]
            if len(xs)==1:return [1,xs[0]]
            k=len(xs)//2;a,b=rec(xs[:k]),rec(xs[k:])
            z=[1]+[self.var() for _ in range(min(len(xs),14))]
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    if 0<i+j<len(z):self.add(-x,-y,z[i+j])
                    if i+j+1<len(z):
                        self.add(a[i+1] if i+1<len(a) else -1,
                                 b[j+1] if j+1<len(b) else -1,-z[i+j+1])
            return z
        return ([1]*fixed+rec(l)+[-1]*15)[:15]
    def lex(self,a,b):
        pre=1
        for x,y in zip(a,b):
            if x!=y:
                self.add(-pre,-x,y)
                pre=self.both(self.both(pre,-self.both(x,-y)),-self.both(-x,y))

def build(g,m,S):
    c=CNF(); E=[[-1]*32 for _ in range(32)]
    def edge(x,y,z):E[x][y]=E[y][x]=z
    for a,b in g.edges:edge(T[a],T[b],1)
    for x in A:edge(x,u,1)
    for y in B:edge(v,y,1)
    for t in T:
        for x in A[1:]+B[1:]:edge(t,x,c.var())
        for part in (A[1:],B[1:]):c.add(*(E[t][x] for x in part))
    for a,b in g.edges:
        for x in A[1:]+B[1:]:c.add(-E[T[a]][x],-E[T[b]][x])
    for x in A[1:]:
        for y in B[1:]:
            w=c.var();edge(x,y,w)
            common=[c.both(E[x][t],E[y][t]) for t in T]
            c.add(w,*common)
            for z in common:c.add(-w,-z)

    # In any independent I in T, its contact union on A has size >=|I|,
    # and on B has size >=|I|-1, or I extends the noncontacts to a red K14.
    for mask in range(1,128):
        I=[T[i] for i in range(7) if mask>>i&1]
        if len(I)<2 or any(E[x][y]==1 for x,y in combinations(I,2)):continue
        for side,allow in ((A[1:],0),(B[1:],1)):
            covered=[]
            for x in side:
                z=c.var();c.add(-z,*(E[x][t] for t in I))
                covered.append(z)
            c.amo([-z for z in covered],len(side)-len(I)+allow)

    D=[c.count(row) for row in E]
    for i in range(32):c.add(-D[i][13 if i in A else 14])
    for x,y in combinations(range(32),2):
        c.add(-D[x][13],-D[y][13],-E[x][y])
    c.amo([d[13] for d in D],13)
    # From 384 + k - 2e = sum max(12-d,0). Using both the actual k
    # and all deficit thresholds avoids a 496-input edge counter.
    low=[-d[j] for d in D for j in range(1,13)]
    c.amo(low+[-d[13] for d in D],416-2*m)
    c.amo(low,397-2*m)

    # First sort by degree, then by the T-neighborhood. The two
    # anchors are distinguished; no symmetry of T is needed.
    for part in (A[1:],B[1:]):
        for i,j in zip(part,part[1:]):
            for k in range(1,14):c.add(-D[i][k],D[j][k])
            c.lex(list(reversed(D[i][1:14]))+[E[i][t] for t in T],
                  list(reversed(D[j][1:14]))+[E[j][t] for t in T])

    for t in T:
        mx=[]
        for side in (A[1:],B[1:]):
            ds=[1]+[c.var() for j in range(13)]
            for j in range(1,14):
                c.add(-ds[j],ds[j-1])
                for x in side:c.add(-E[x][t],-D[x][j],ds[j])
            mx.append(ds)
        for j in range(1,14):
            for k in range(1,14):
                h=S-24-j-k
                if h<=13:c.add(-mx[0][j],-mx[1][k],-D[t][max(h,0)])

    # Saturation at cross pairs is already exact. Add it also on T
    # and between T and either anchor side.
    for t in T:
        for x in range(t):
            if E[t][x]!=1 and not any(a==b==1 for a,b in zip(E[t],E[x])):
                c.add(E[t][x],*(c.both(a,b) for a,b in zip(E[t],E[x]) if -1 not in (a,b)))
    return c,E

def ind14(rows):
    def f(mask,need,taken):
        if not need:return taken
        while mask.bit_count()>=need:
            v=mask&-mask;mask-=v
            ans=f(mask&~rows[v.bit_length()-1],need-1,taken|v)
            if ans:return ans
        return 0
    return f(2**32-1,14,0)

# First canonical T types likely to require the most search are edgeless.
# Per-type limits ensure a hard type cannot prevent an exact coverage report.
for m,S in ((192,57),(191,56),(191,57)):
    counts=Counter(); unresolved=[]; witness=[]; tested=set()
    for no,g in enumerate(atlas):
        if monotonic()-start>252:break
        c,E=build(g,m,S)
        with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
            spent=sol.accum_stats()['conflicts']
            while monotonic()-start<254:
                sol.conf_budget(18000)
                sat=sol.solve_limited()
                if sat is False:
                    counts['unsat']+=1;break
                if sat is None:
                    if sol.accum_stats()['conflicts']-spent<36000:continue
                    unresolved.append(no);break
                truth=set(sol.get_model())
                rows=tuple(sum(1<<j for j,x in enumerate(row) if x in truth) for row in E)
                bad=ind14(rows)
                if bad:
                    I=[i for i in range(32) if bad>>i&1]
                    sol.add_clause([E[x][y] for x,y in combinations(I,2)])
                    continue
                deg=[r.bit_count() for r in rows];e=sum(deg)//2
                assert (deg[u],deg[v])==(13,12) and e>=m
                actual=max(25+deg[x]+deg[t]+deg[y] for x in A[1:] for t in T for y in B[1:]
                           if rows[t]>>x&1 and rows[t]>>y&1)
                assert actual<=S
                assert all((not(rows[i]&rows[j]) and min(deg[i],deg[j])<13)
                           if rows[i]>>j&1 else rows[i]&rows[j]
                           for i,j in combinations(range(32),2))
                # A nonmaximum chosen anchor need not represent a new graph.
                # If some OTHER anchored pentagon has sum>S, this graph
                # is already in a previous stratum. Add its degree/edge cut.
                cut=False
                for a in range(32):
                    if deg[a]!=13:continue
                    for b in range(32):
                        if deg[b]!=12 or not(rows[a]>>b&1):continue
                        for z in range(32):
                            if (rows[a]|rows[b])>>z&1:continue
                            f=rows[z]&rows[a]; h=rows[z]&rows[b]
                            if not f or not h:continue
                            x=max((i for i in range(32) if f>>i&1),key=deg.__getitem__)
                            y=max((i for i in range(32) if h>>i&1),key=deg.__getitem__)
                            if 25+deg[z]+deg[x]+deg[y]>S:
                                cut=True;break
                        if cut:break
                    if cut:break
                if cut:
                    # Block this exact contact-type reconstruction, not just
                    # its cycle (the latter would need degree guards).
                    sol.add_clause([-E[i][t] if E[i][t] in truth else E[i][t]
                                    for i in A[1:]+B[1:] for t in T])
                    counts['nonmax models']+=1;continue
                witness.append((no,e,actual));break
            else:unresolved.append(no)
        tested.add(no)
        if (no+1)%15==0:
            print("m,S",m,S,"T types processed",no+1,dict(counts),
                  "cutoffs",len(unresolved),"unordered survivors",witness,
                  "elapsed",round(monotonic()-start,1),flush=True)
    print("m,S",m,S,"UNSAT T types",counts['unsat'],"of",len(atlas),
          "cutoff ids",unresolved,"unstarted ids",sorted(set(range(len(atlas)))-tested),
          "unordered survivors (T id,e,max at chosen anchor)",witness,flush=True)
    if monotonic()-start>246:break
```
