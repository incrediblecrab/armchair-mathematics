```python
from itertools import combinations
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()

class CNF:
    def __init__(self):
        self.n = 1
        self.cl = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*l):
        if 1 in l: return
        s = set(l)-{-1}
        if not any(-x in s for x in s): self.cl.append(sorted(s))
    def both(self,x,y):
        if -1 in (x,y) or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        z=self.var()
        self.add(-z,x); self.add(-z,y); self.add(z,-x,-y)
        return z
    def amo(self,l,k):
        k-=l.count(1); l=[v for v in l if abs(v)>1]
        if k<0: self.add()
        elif k==0: self.cl.extend([-x] for x in l)
        elif k<len(l):
            s=CardEnc.atmost(l,k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,s.nv); self.cl.extend(s.clauses)
    def count(self,l):
        fixed=l.count(1)
        def rec(v):
            if not v: return [1]
            if len(v)==1: return [1,v[0]]
            k=len(v)//2; a,b=rec(v[:k]),rec(v[k:])
            z=[1]+[self.var() for _ in range(min(len(v),14-fixed))]
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    if 0<i+j<len(z): self.add(-x,-y,z[i+j])
                    if i+j+1<len(z):
                        self.add(a[i+1] if i+1<len(a) else -1,
                                 b[j+1] if j+1<len(b) else -1,-z[i+j+1])
            return z
        return ([1]*fixed+rec([v for v in l if abs(v)>1])+[-1]*15)[:15]
    def lex(self,a,b):
        pre=1
        for x,y in zip(a,b):
            if x!=y:
                self.add(-pre,-x,y)
                pre=self.both(self.both(pre,-self.both(x,-y)),-self.both(-x,y))

# Finish precisely the missing part of the 191-edge catalog. It suffices
# to exclude anchors for which EVERY pentagon through that edge has sum
# <=57. Do not assume a particular degree sequence or maximize over anchors.
def remainder(g):
    c=CNF(); A=list(range(13)); B=list(range(13,25)); T=list(range(25,32))
    E=[[-1]*32 for _ in range(32)]
    def ed(x,y,v): E[x][y]=E[y][x]=v
    for i,j in g.edges: ed(T[i],T[j],1)
    for x in A: ed(x,B[0],1)
    for y in B: ed(A[0],y,1)
    for t in T:
        for side in (A[1:],B[1:]):
            for x in side: ed(t,x,c.var())
            c.add(*(E[t][x] for x in side))
    for i,j in g.edges:
        for x in A[1:]+B[1:]: c.add(-E[x][T[i]],-E[x][T[j]])
    for x in A[1:]:
        for y in B[1:]:
            w=c.var(); ed(x,y,w)
            z=[c.both(E[x][t],E[y][t]) for t in T]
            c.add(w,*z)
            for v in z: c.add(-w,-v)
    for t in T:
        for x in range(t):
            if E[t][x]!=1 and not any(a==b==1 for a,b in zip(E[t],E[x])):
                c.add(E[t][x],*(c.both(a,b) for a,b in zip(E[t],E[x]) if -1 not in (a,b)))
    for mask in range(1,128):
        I=[T[i] for i in range(7) if mask>>i&1]
        if len(I)<2 or any(E[x][y]==1 for x,y in combinations(I,2)): continue
        for side,extra in ((A[1:],0),(B[1:],1)):
            covered=[]
            for x in side:
                z=c.var(); c.add(-z,*(E[x][t] for t in I)); covered.append(z)
            c.amo([-z for z in covered],len(side)+extra-len(I))
    D=[c.count(r) for r in E]
    for i,d in enumerate(D): c.add(-d[13 if i in A else 14])
    for i,j in combinations(range(32),2): c.add(-D[i][13],-D[j][13],-E[i][j])
    hi=[d[13] for d in D]
    c.amo(hi,13)
    # Three internally disjoint pentagons (turn 10 cut argument); each
    # needs >=4 units of shortfall on its three internal vertices. Hence
    # 384+k-2e >=12, and k>=10 when e>=191.
    c.amo([-x for x in hi],22)
    low=[-d[j] for d in D for j in range(1,13)]
    c.amo(low+[-x for x in hi],34); c.amo(low,15)
    for side in (A[1:],B[1:]):
        for i,j in zip(side,side[1:]):
            for k in range(1,14): c.add(-D[i][k],D[j][k])
            c.lex(D[i][13:0:-1]+[E[i][t] for t in T],
                  D[j][13:0:-1]+[E[j][t] for t in T])
    for t in T:
        maxima=[]
        for side in (A[1:],B[1:]):
            mx=[1]+[c.var() for _ in range(13)]
            for k in range(1,14):
                c.add(-mx[k],mx[k-1])
                for x in side: c.add(-E[x][t],-D[x][k],mx[k])
            maxima.append(mx)
        for j in range(1,14):
            for k in range(1,14):
                h=57-24-j-k
                if h<=13: c.add(-maxima[0][j],-maxima[1][k],-D[t][max(h,0)])
    return c,E

def ind14(B):
    def go(s,k,v):
        if not k:return v
        while s.bit_count()>=k:
            b=s&-s;s-=b
            z=go(s&~B[b.bit_length()-1],k-1,v|b)
            if z:return z
        return 0
    return go(2**32-1,14,0)

atlas=[g for g in nx.graph_atlas_g() if len(g)==7 and not any(nx.triangles(g).values())]
assert len(atlas)==107
done=[]; undecided=[]; witnesses=[]
for i in range(41,107):
    if monotonic()-start>235: break
    c,E=remainder(atlas[i])
    with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
        while monotonic()-start<238:
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None: continue
            if res is False: done.append(i); break
            m=set(sol.get_model())
            rows=tuple(sum(1<<j for j,x in enumerate(row) if x in m) for row in E)
            I=ind14(rows)
            if I:
                sol.add_clause([E[x][y] for x,y in combinations(
                    [j for j in range(32) if I>>j&1],2)])
                continue
            witnesses.append((i,rows))
            print("unordered low-sum anchor model",i,rows,flush=True)
            break
        else: undecided.append(i)
    if i%15==0:
        print("191 edges, S<=57, additional UNSAT types",len(done),"elapsed",
              round(monotonic()-start,1),flush=True)
print("remaining 191-edge low-sum atlas ids: UNSAT",done,
      "other",sorted(set(range(41,107))-set(done)),flush=True)
if len(done)==66:
    print("Combined with turns 15 and 18: 191-edge unordered catalog complete.",
          "371+416 =",371+416,
          "; all unordered cases from 191 through 195 =",371+416+226+317+124+9,flush=True)

# Use the remaining time on the four open 195-edge graphs. For a red
# edge xy, the ACTUAL ranks of traversals beginning xy and yx differ
# by exactly |L[i+1,j]-R[i,j-1]|, with i<j the positions of x,y.
# Consequently the sum of (absolute difference - 1)_+ over the graph
# is at most 2(195-190)=10. This pruning needs no position variables.
cases={
 7:("GiKc[g",(5,5,2,5,5,2,6,2)), 9:("GiKc[g",(5,5,3,4,5,2,6,2)),
 2:("GhI[aS",(5,5,5,5,2,3,5,2)), 6:("GhI[aS",(5,5,5,5,2,4,4,2))}
def ordering(G,wt):
    c=CNF()
    typ=[i for i in G for _ in range(wt[i])]
    assert len(typ)==32 and sum(wt[i]*wt[j] for i,j in G.edges)==195
    O=[[-1]*32 for _ in typ]
    R={}
    for i,j in combinations(range(32),2):
        v=1 if typ[i]==typ[j] else c.var()
        O[i][j],O[j][i]=v,-v
        if not G.has_edge(typ[i],typ[j]):
            for x,y in ((i,j),(j,i)):
                r=[1,1,1]+[c.var() for _ in range(11)]+[-1]
                for k in range(4,14): c.add(-r[k],r[k-1])
                R[x,y]=r
    for i,j,k in combinations(range(32),3):
        c.add(-O[i][j],-O[j][k],O[i][k]); c.add(O[i][j],O[j][k],-O[i][k])
    odd=[typ.index(i)+wt[i]//2 for i in G if wt[i]%2]
    if len(odd)>1:c.add(O[odd[0]][odd[1]])
    for (x,y),r in R.items():
        for z in range(32):
            if z==x or (y,z) not in R:continue
            a,b=O[x][z],O[z][y]
            if a==-b:continue
            if a==b:t=1
            elif abs(a)==1 or abs(b)==1:t=a*b
            else:
                t=c.var();c.add(-a,-b,t);c.add(a,b,t);c.add(-t,-a,b);c.add(-t,a,-b)
            s=R[y,z]
            for k in range(2,14):c.add(-t,-s[k],r[k+1])
    skew=[]
    for (x,y),r in R.items():
        if x>y:continue
        s=R[y,x]
        # At most ten distinct edges can absorb any nonzero excess.
        # Also bound the number of edges absorbing >=2, >=3, etc.;
        # this is a relaxation of the single exact mixed-unit budget.
        ls=[]
        for t in (1,2,3):
            f=c.var();ls.append(f)
            if t>1:c.add(-f,ls[-2])
            for k in range(t+3,14):
                c.add(-r[k],s[k-t],f);c.add(-s[k],r[k-t],f)
        skew.extend(ls)
    c.amo(skew,10)
    cliques=nx.find_cliques(nx.complement(G))
    for K in cliques:
        V=[i for i in range(32) if typ[i] in K];h=len(V)
        if h<9:continue
        pos={}
        for x in V:
            lo=sum(typ[v]==typ[x] and v<x for v in V)
            hi=h-1-sum(typ[v]==typ[x] and v>x for v in V)
            pos[x]=[1 if k<=lo else -1 if k>hi else c.var() for k in range(h+1)]
            for k in range(1,h):c.add(-pos[x][k],pos[x][k-1])
        for x in V:
            for y in V:
                if x==y:continue
                p,q=pos[x],pos[y]
                for k in range(h):c.add(-O[x][y],-p[k],q[k+1])
                for a in range(h-1):
                    for b in range(a+1,h):
                        c.add(p[a+1],-q[b],R[x,y][b-a+1])
                        c.add(p[a+1],-q[b],R[y,x][b-a+1])
                        for r,e in ((R[x,y],min(2*(h-1-b),2*a+1)),
                                    (R[y,x],min(2*a,2*(h-1-b)+1))):
                            if e:c.add(-O[x][y],-p[a],q[b+1],-r[14-e])
    return c,O,typ

def certify(G,w):
    blue=lambda i,j:G.has_edge(w[i],w[j])
    mask=sum(int(blue(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    L=[[1]*32 for _ in w];R=[[1]*32 for _ in w]
    for j in range(32):
        for i in range(j-1,-1,-1):
            x,y=R[i][j-1],L[i+1][j]
            L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=max(map(max,L)),max(map(max,R))
    tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in combinations(range(32),3))
    assert mask.bit_count()==195 and max(ranks)<=13 and tri==0
    print("COUNTEREXAMPLE ordered blue mask",hex(mask),"word",w,
          "greatest-/least-first ranks",ranks,"blue triangles",tri,flush=True)

excluded=[1,3,4,5,8]
for no in (7,9,2,6):
    if monotonic()-start>254:break
    g6,wt=cases[no];G=nx.from_graph6_bytes(g6.encode());c,O,typ=ordering(G,wt)
    deadline=min(start+263,monotonic()+92)
    res=None
    with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
        del c
        while res is None and monotonic()<deadline:
            sol.conf_budget(6000);res=sol.solve_limited()
        if res is True:
            m=set(sol.get_model())
            p=sorted(range(32),key=lambda j:sum(O[i][j] in m for i in range(32)))
            assert all(O[x][y] in m for x,y in combinations(p,2))
            certify(G,[typ[i] for i in p])
        print("195-edge graph",no,"UNSAT" if res is False else "WITNESS" if res else "CUTOFF",
              "conflicts",sol.accum_stats()['conflicts'],"elapsed",round(monotonic()-start,1),flush=True)
    if res is False:excluded.append(no)
    if res is True:break
print("195-edge graph ids with every order excluded:",sorted(excluded),flush=True)
```
