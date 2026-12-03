```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import random
import numpy as np
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

N = 40
V = list(range(N))
edges = list(combinations(V, 2))
E = [[0]*N for _ in V]
for i, (x, y) in enumerate(edges, 1):
    E[x][y] = E[y][x] = i
rng = random.Random(470702)
deadline = monotonic() + 260

# In a red 9-clique with extremes i,j, all x<i must see j blue
# (prepend x to the reflected P9), and all x>j must see i blue.
# If the clique consists of common neighbors, i and j also see u,v.
def clique_can_fit(arc, u, v):
    t = sorted(arc)
    return any(39-j + (u <= j) + (v <= j) <= 27
               and i + (u >= i) + (v >= i) <= 27
               for k, i in enumerate(t) for j in t[k+8:])

def admiss(p,q,a,d):
    return p <= a and q <= d and 10 <= p+q <= 18 and (
        min(p,q) == 0 or max(p,q) <= 9)

excluded = set()
inventory = Counter()
for u,v in edges:
    if (u,v) > (39-v,39-u):
        continue
    A = V[u+1:v]
    D = V[v+1:]+V[:u]
    fa, fd = clique_can_fit(A,u,v), clique_can_fit(D,u,v)
    for p in range(19):
        for q in range(19):
            if admiss(p,q,len(A),len(D)):
                typ = "both" if p*q else "inside" if p else "outside"
                inventory[typ] += 1
                # With only one occupied arc, forward path levels give
                # two red cliques; at 17 or 18 one has order nine.
                if ((not fa and ((p == 9 and q) or p >= 17))
                    or (not fd and ((q == 9 and p) or q >= 17))):
                    excluded.add((u,v,p,q))
print("Inventory", inventory, "clique-extreme exclusions", len(excluded),
      "by (p,q)", sorted(Counter((p,q) for u,v,p,q in excluded).items()),
      flush=True)

def independent_counts(B):
    @lru_cache(None)
    def f(i,j,atlow,k):
        if not k: return 1
        if j-i-1 < k: return 0
        if atlow:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A = np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in edges if not B[i,j])
                 for side in (False,True)) + (int(((A@A@A@A)*A).sum()),)

def violations(B):
    # Return one red path for each violating outer edge and orientation.
    @lru_cache(None)
    def rec(i,j,atlow,k):
        if k == 0: return ()
        if j-i-1 < k: return None
        for h in range(i+1,j):
            x = i if atlow else j
            if B[x,h]: continue
            t = rec(i,h,False,k-1) if atlow else rec(h,j,True,k-1)
            if t is not None: return (E[x][h],)+t
        return None
    red = []
    for i,j in edges:
        if not B[i,j]:
            for side in (False,True):
                t = rec(i,j,side,8)
                if t is not None: red.append((E[i][j],)+t)
    # Choose one actual perimeter per (first,middle,last), not an
    # arbitrary non-monotone 5-cycle. Existence testing is exhaustive.
    U = np.triu(B,1).astype(np.int32)
    W = U@U
    blue = []
    for i,j in edges:
        if B[i,j]:
            for k0 in np.flatnonzero(W[i]*W[:,j]):
                k = int(k0)
                h = int(np.flatnonzero(U[i]*U[:,k])[0])
                l = int(np.flatnonzero(U[k]*U[:,j])[0])
                blue.append([-E[i][h],-E[h][k],-E[k][l],-E[l][j],-E[i][j]])
    rng.shuffle(red); rng.shuffle(blue)
    return red[:320], blue[:640]

class Packed:
    # Entire inner arc is a red common 9-clique. The outer arc has
    # q=1..9 common neighbors. No free edge is preset for symmetry.
    def __init__(self,u):
        self.u=u
        v=self.v=u+10
        K=V[u+1:v]
        D=V[v+1:]+V[:u]
        s=self.s=Cadical195()
        pool=self.pool=IDPool(start_from=781)
        add=s.add_clause
        def bound(xs,lo,hi):
            if lo>0:
                s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=pool,
                                                 encoding=EncType.seqcounter).clauses)
            if hi<len(xs):
                s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=pool,
                                                encoding=EncType.seqcounter).clauses)
        add([E[u][v]])
        for x in K:
            add([E[u][x]]); add([E[v][x]])
        for x,y in combinations(K,2): add([-E[x][y]])
        for x in V[:K[0]]: add([E[x][K[-1]]])
        for x in V[K[-1]+1:]: add([E[K[0]][x]])
        for x,y in combinations(D,2):
            add([-E[v][x],-E[x][y],-E[y][u]])
        Z=[]
        for x in D:
            z=pool.id(); Z.append(z)
            add([-z,E[u][x]]); add([-z,E[v][x]])
            add([z,-E[u][x],-E[v][x]])
        # Exact prefix cardinalities up to 10 for query assumptions.
        prev={}
        for i,z in enumerate(Z,1):
            cur={}
            for k in range(1,min(10,i)+1):
                out=cur[k]=pool.id()
                a=prev.get(k)
                b=prev.get(k-1)
                if a: add([-a,out])
                if k==1: add([-z,out])
                else: add([-z,-b,out])
                add([-out,z]+([a] if a else []))
                if k>1: add([-out,b]+([a] if a else []))
            prev=cur
        self.at=prev
        for w in V:
            bound([E[w][x] for x in V if x!=w],25 if w in (u,v) else 0,27)
        # Exact necessary path-level constraints also at the two extreme
        # clique vertices, whose blue edges extend all the way to a tail.
        for w in (u,v,K[0],K[-1]):
            seq=V[w+1:]+V[:w]
            lab={x:[pool.id() for _ in range(3)] for x in seq}
            for x,row in lab.items():
                add([-E[w][x],*row])
                for a in row: add([-a,E[w][x]])
                for a,b in combinations(row,2): add([-a,-b])
            for t in range(3): bound([lab[x][t] for x in seq],0,9)
            for x,y in combinations(seq,2):
                for h in range(3):
                    for k in range(h+1):
                        add([-lab[x][h],-lab[y][k],-E[x][y]])
            if w in (u,v):
                other=v if w==u else u
                add([lab[other][1]])
                for x in K: add([lab[x][0 if w==u else 2]])
        self.compact=False

    def strengthen(self):
        if self.compact: return
        self.compact=True
        add=self.s.add_clause
        new=self.pool.id
        # W[i,j] is implied by any forward blue two-edge path i->j.
        # Two such paths concatenated and closed give exactly C5.
        W={(i,j):new() for i,j in edges if j-i>=2}
        for i,k,j in combinations(V,3):
            add([-E[i][k],-E[k][j],W[i,j]])
            if k-i>=2 and j-k>=2: add([-W[i,k],-W[k,j],-E[i][j]])
        # L/R are lower bounds on the existence of a red alternating
        # path pinned at the left/right end of the given linear interval.
        L,R={},{}
        for width in range(1,N):
            for i in range(N-width):
                j=i+width
                for d,opp,left in ((L,R,True),(R,L,False)):
                    same=(i,j-1) if left else (i+1,j)
                    flip=(i+1,j) if left else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        tail=[] if k==10 else [new()]
                        if tail: d[i,j,k]=tail[0]
                        a=d.get((*same,k)); b=opp.get((*flip,k-1))
                        if a: add([-a,*tail])
                        if k==2: add([E[i][j],*tail])
                        elif b: add([E[i][j],-b,*tail])

    def query(self,q,budget):
        s=self.s
        s.conf_budget(budget)
        ans=s.solve_limited(assumptions=[self.at[q],-self.at[q+1]])
        if ans is not True: return "UNSAT" if ans is False else "UNKNOWN"
        b=np.zeros((N,N),dtype=bool)
        for t in s.get_model():
            if 1<=t<=780:
                i,j=edges[t-1]; b[i,j]=b[j,i]=True
        rr,bb=violations(b)
        if not rr and not bb:
            counts=independent_counts(b)
            assert counts==(0,0,0)
            print("WITNESS", self.u,self.v,9,q, "counts",counts,
                  "symmetric blue masks",
                  [sum(1<<j for j in V if b[i,j]) for i in V],flush=True)
            return "WITNESS"
        assert not self.compact, "a compact-encoding model failed the independent separator"
        s.append_formula(rr); s.append_formula(bb)
        return "CUT"

# Sweep the complete family v=u+10, p=9, q>0. Reflection leaves 15
# positions. Reuse learned clauses across the nine exact q assumptions.
proved=set()
stats=Counter()
instances={}
order=list(range(4,15))
for u in order:
    if monotonic()>deadline-15: break
    obj=instances[u]=Packed(u)
    statuses={}
    for q in range(1,10):
        if monotonic()>deadline-10: break
        res=obj.query(q,120)
        if res=="WITNESS": raise SystemExit
        statuses[q]=res; stats[res]+=1
        if res=="UNSAT": proved.add((u,u+10,9,q))
    print("relaxed sweep",u,statuses,flush=True)

for u in order:
    if u not in instances or monotonic()>deadline-10: break
    obj=instances[u]
    todo=[q for q in (1,9,2,8,3,7,4,6,5) if (u,u+10,9,q) not in proved]
    if not todo: continue
    obj.strengthen()
    status={}
    for q in todo:
        if monotonic()>deadline-4: break
        res=obj.query(q,650)
        if res=="WITNESS": raise SystemExit
        status[q]=res; stats["full_"+res]+=1
        if res=="UNSAT": proved.add((u,u+10,9,q))
    print("full sweep",u,status,flush=True)
    obj.s.delete()
    del instances[u]
for obj in instances.values(): obj.s.delete()
print("SAT-proved exclusions beyond extreme test:",sorted(proved-excluded),
      "total distinct exact exclusions",len(proved|excluded),
      "of",sum(inventory.values()),"query histogram",dict(stats),flush=True)
```
