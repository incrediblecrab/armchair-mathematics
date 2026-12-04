```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = monotonic()
cases = []
for g in ("G`UkbC", "J@JGirWwdE?"):
    G = nx.from_graph6_bytes(g.encode())
    A = nx.to_numpy_array(G, nodelist=range(len(G)), dtype=np.int16)
    cs = list(nx.find_cliques(nx.complement(G)))
    if len(G) == 8:
        W = [(2,5,4,4,5,3,3,6),(2,5,4,5,5,3,3,5),(2,6,4,4,5,3,3,5)]
    else:
        W = np.array(list(product(*(range(a,b+1) for a,b in
            [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]))),
            dtype=np.int16)
        W = W[W.sum(1)==32]
        D = W@A
        H = (D==13).astype(np.int16)
        ok = (D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
        for c in cs: ok &= W[:,c].sum(1)<=13
        aut = [list(f[i] for i in G) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        W = sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[ok]})
    for w in W:
        typ = [t for t,z in enumerate(w) for _ in range(z)]
        blue = [[bool(A[t,u]) for u in typ] for t in typ]
        C = [[i for i,t in enumerate(typ) if t in c] for c in cs if sum(w[j] for j in c)==13]
        cases.append((g,w,typ,blue,C))
assert len(cases)==124

class Instance:
    def __init__(self,case):
        self.case=case
        g,w,typ,blue,C=case
        self.nv=0
        self.s=Solver(name="cadical195")
        clause=self.s.add_clause
        self.P={}
        for i,j in combinations(range(32),2):
            x=self.new()
            self.P[i,j]=x
            self.P[j,i]=-x
            if typ[i]==typ[j]: clause([x])
        for i,j,k in combinations(range(32),3):
            a,b,c=self.P[i,j],self.P[j,k],self.P[i,k]
            clause([-a,-b,c]);clause([a,b,-c])
        # The first member of one class precedes the last member of another
        # in at least one orientation, after renumbering identical twins.
        clause([self.P[0,w[0]+w[1]-1]])
        path=[a for i in range(7) for a in (i,13-i)]
        tours=[path,[13-a for a in path]]
        self.U=[]
        for c in C:
            # U[i,h] means that at least h members of c are strictly before i.
            # The 13 clique members have distinct slots 0..12. Every outsider
            # has a gap 0..13. Comparisons against every clique member fix it.
            U=[[None]+[self.new() for h in range(13)] for i in range(32)]
            self.U.append(U)
            for i in range(32):
                for h in range(2,14):clause([-U[i][h],U[i][h-1]])
                if i in c:clause([-U[i][13]])
            for i in c:
                for j in range(32):
                    if i==j:continue
                    p=self.P[i,j]
                    clause([-p,U[j][1]])
                    for h in range(1,13):
                        clause([-p,-U[i][h],U[j][h+1]])
                    if j not in c:
                        for h in range(1,14):
                            clause([p,-U[j][h],U[i][h]])
            at={}
            for i in c:
                for h in range(13):
                    x=at[i,h]=self.new()
                    if h:clause([-x,U[i][h]])
                    clause([-x,-U[i][h+1]])
                    clause([x,U[i][h+1]]+([-U[i][h]] if h else []))
            for t in set(typ[i] for i in range(32) if i not in c):
                V=[i for i in range(32) if typ[i]==t]
                B=[i for i in c if blue[i][V[0]]]
                if len(B)==13:continue
                N=[]
                for h in range(13):
                    x=self.new();N.append(x)
                    clause([-x]+[at[i,h] for i in B])
                    for i in B:clause([x,-at[i,h]])
                for j in V:
                    for k in range(14):
                        guard=([-U[j][k]] if k else [])+([U[j][k+1]] if k<13 else [])
                        for tour in tours:
                            ix=tour.index(k)
                            nbr=tour[max(0,ix-1):ix]+tour[ix+1:ix+2]
                            clause(guard+[N[h-int(h>k)] for h in nbr])
    def new(self):
        self.nv+=1
        return self.nv
    def order(self):
        model=set(self.s.get_model())
        return sorted(range(32),key=lambda j:sum(self.P[i,j] in model for i in range(32) if i!=j))
    def add_ranks(self):
        # T[u,v,k]: a chain whose first red edge is u->v has order >= k.
        # T[u,v,2] is always true, T[u,v,14] always false. Each next
        # vertex must be strictly between the previous two. These implications
        # are necessary and sufficient, independent of any clique screen.
        g,w,typ,blue,C=self.case
        clause=self.s.add_clause
        T={(u,v):[None]*3+[self.new() for _ in range(3,14)]
           for u in range(32) for v in range(32) if u!=v and not blue[u][v]}
        for t in T.values():
            for k in range(4,14):clause([-t[k],t[k-1]])
        for v in range(32):
            for u,z in combinations([u for u in range(32) if (u,v) in T],2):
                # If z is between u and v, T[u,v] >= 1+T[v,z].
                # Factor the two orientations into one guard. The symmetric
                # case, u between z and v, is a different implication.
                for a,b in ((u,z),(z,u)):
                    p,q=self.P[a,b],self.P[b,v]
                    if typ[a]==typ[b]==typ[v]:
                        if not ((a<b<v) or (v<b<a)):continue
                        guard=[]
                    elif (typ[a]==typ[b] and typ[b]==typ[v]):
                        raise AssertionError
                    else:
                        x=self.new()
                        clause([-p,-q,x]);clause([p,q,x])
                        guard=[-x]
                    S,D=T[v,b],T[a,v]
                    clause(guard+[D[3]])
                    for k in range(3,13):clause(guard+[-S[k],D[k+1]])
                    clause(guard+[-S[13]])
        self.T=T
    def solve(self,budget):
        self.s.conf_budget(budget)
        return self.s.solve_limited()
    def check(self,v):
        _,_,_,B,C=self.case
        ix={u:i for i,u in enumerate(v)}
        tour=[a for i in range(7) for a in (i,13-i)]
        nscreen=0
        for c in C:
            for j in range(32):
                if j in c:continue
                z=sorted(c+[j],key=ix.get)
                for q in (tour,[13-x for x in tour]):
                    assert any(B[z[a]][z[b]] for a,b in zip(q,q[1:]))
                    nscreen+=1
        L,R={},{}
        for i in reversed(range(32)):
            L[i,i]=R[i,i]=1
            for j in range(i+1,32):
                x,y=R[i,j-1],L[i+1,j]
                L[i,j],R[i,j]=(y,x) if B[v[i]][v[j]] else (max(y,x+1),max(x,y+1))
        ml,mr=max(L.values()),max(R.values())
        if max(ml,mr)<=13:
            mask=sum(int(B[v[i]][v[j]])<<k for k,(i,j) in enumerate(combinations(range(32),2)))
            triples=[B[v[i]][v[j]] and B[v[i]][v[k]] and B[v[j]][v[k]]
                     for i,j,k in combinations(range(32),3)]
            assert len(triples)==4960 and not any(triples) and mask.bit_count()==194
            print("COUNTEREXAMPLE:",hex(mask),"ranks",ml,mr,"triangles",sum(triples),"/4960",
                  self.case[:2],"order",v,flush=True)
        return ml,mr,nscreen

screen={}
stat=Counter()
rankhist=Counter()
checked=0
for i,case in enumerate(cases):
    f=Instance(case)
    r=f.solve(1200)
    if r is True:
        v=f.order()
        ml,mr,ncheck=f.check(v)
        checked+=ncheck
        rankhist[max(ml,mr)]+=1
        if max(ml,mr)<=13:raise SystemExit
        screen[i]=v
    stat[str(r)]+=1
    f.s.delete()
    if monotonic()-start>160:break
print("Clique-screen statuses",dict(stat),"checked individual traversal constraints",checked,
      "histogram of longest full rank for one screen model per SAT case",dict(sorted(rankhist.items())),
      "elapsed",round(monotonic()-start,1),flush=True)

# Prefer the surviving screen orders closest to full avoidance.
def score(i):
    B=cases[i][3];v=screen[i]
    l=[1]*32;r=[1]*32
    best=1;viol=0
    for d in range(1,32):
        for j in range(32-d):
            x,y=r[j],l[j+1]
            l[j],r[j]=(y,x) if B[v[j]][v[j+d]] else (max(y,x+1),max(x,y+1))
            best=max(best,l[j],r[j]);viol+=max(l[j]-13,0)+max(r[j]-13,0)
    return best,viol
for i in sorted(screen,key=score):
    if monotonic()-start>255:break
    t=monotonic()
    f=Instance(cases[i])
    f.add_ranks()
    r=f.solve(8000)
    print("full case",i,"w",cases[i][1],"initial rank/excess",score(i),"status",r,
          "vars",f.nv,"conflicts",f.s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
          flush=True)
    if r is True:
        ml,mr,_=f.check(f.order())
        assert max(ml,mr)<=13
        break
    f.s.delete()
```
