```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 263
V = list(range(40))
edges = list(combinations(V, 2))
E = [[0]*40 for _ in V]
for i,(x,y) in enumerate(edges,1):
    E[x][y] = E[y][x] = i
pat = (0,9,1,8,2,7,3,6,4,5)

# The 18 common vertices on the occupied arc form two red 9-cliques
# S,T; every blue core edge goes from an earlier S to a later T.
# Every vertex outside a red 9-clique sees it in blue. Thus each z
# on the empty arc sees some s in S and some t in T. Each such s or t
# has a blue matching partner. If the occupied arc runs a -> b and
# y precedes z on the empty arc, b-y blue forces y-z red:
# b,y,z,s,partner(s),b. Likewise z-a blue forces y-z red.
# These implications do not require guessing the matching.
def has_red10(r):
    n = r.shape[1]
    l = h = np.broadcast_to(np.triu(np.ones((n,n),bool)),r.shape)
    for k in range(2,11):
        a,b = np.zeros_like(r),np.zeros_like(r)
        a[:,:-1] = h[:,1:]
        b[:,:,1:] = l[:,:,:-1]
        l = np.logical_or.accumulate(r&a,axis=2)
        h = np.logical_or.accumulate((r&b)[:,::-1],axis=1)[:,::-1]
    return (l|h).any(axis=(1,2))

words = []
for ss in combinations(range(18),9):
    if all(x<=2*i for i,x in enumerate(ss)):
        w=np.zeros(18,bool); w[list(ss)]=True
        words.append(w)
words=np.array(words)
assert len(words)==4862
def good_words(arc):
    perm=np.argsort(arc)
    ans=[]
    for lo in range(0,len(words),256):
        w=words[lo:lo+256]
        b=np.triu(w[:,:,None] & ~w[:,None,:],1)
        r=np.triu(~(b|b.transpose(0,2,1))[:,perm][:,:,perm],1)
        ans.extend((lo+np.flatnonzero(~has_red10(r))).tolist())
    return ans

def certificate(B):
    @lru_cache(None)
    def f(i,j,atlow,k):
        if not k: return 1
        if j-i<=k: return 0
        if atlow:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in edges if not B[i,j])
                 for side in (False,True))+(int(((A@A@A@A)*A).sum()),)

class Branch:
    def __init__(self,u,v,inside):
        self.key=(u,v,18 if inside else 0,0 if inside else 18)
        A,D=V[u+1:v],V[v+1:]+V[:u]
        a,b,arc,D=(u,v,A,D) if inside else (v,u,D,A)
        assert len(arc)==18 and len(D)==20
        self.arc=arc
        self.todo=good_words(arc)
        self.initial=len(self.todo)
        self.gates={}
        self.s=s=Cadical195()
        self.pool=p=IDPool(start_from=781)
        add=s.add_clause
        def bound(xs,lo,hi):
            if lo:
                s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=p,
                                                 encoding=EncType.seqcounter).clauses)
            if hi<len(xs):
                s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=p,
                                                encoding=EncType.seqcounter).clauses)

        add([E[a][b]])
        for w in (a,b):
            for x in arc: add([E[w][x]])
            bound([E[w][x] for x in D],6,8)
        for x in D: add([-E[a][x],-E[b][x]])
        for y,z in combinations(D,2):
            add([-E[b][y],-E[y][z]])
            add([-E[z][a],-E[y][z]])
        role=self.role={x:p.id() for x in arc}
        incident={x:[] for x in arc}
        for x,y in combinations(arc,2):
            add([-E[x][y],role[x]])
            add([-E[x][y],-role[y]])
            m=p.id()
            add([-m,E[x][y]])
            incident[x].append(m); incident[y].append(m)
        for xs in incident.values(): bound(xs,1,1)
        for w in V:
            if w not in (a,b):
                bound([E[w][x] for x in V if x!=w],0,27)

        # A matched s,t and the two anchors form a blue K4 in cyclic
        # order a,s,t,b. At s the neighbors t,b,a have ranks 0,1,2;
        # at t the neighbors b,a,s have ranks 0,1,2. This determines
        # both anchor ranks at each common vertex without fixing st.
        for w in arc:
            seq=V[w+1:]+V[:w]
            lab={x:[p.id() for _ in range(3)] for x in seq}
            for x,row in lab.items():
                add([-E[w][x],*row])
                for z in row: add([-z,E[w][x]])
                for i,j in combinations(row,2): add([-i,-j])
            for h in range(3): bound([lab[x][h] for x in seq],0,9)
            add([-role[w],lab[b][1]]); add([-role[w],lab[a][2]])
            add([role[w],lab[b][0]]); add([role[w],lab[a][1]])
            for x,y in combinations(seq,2):
                e=-E[x][y]
                add([e,-lab[x][2],-E[w][y]])
                add([e,-E[w][x],-lab[y][0]])
                add([e,-lab[x][1],-lab[y][1]])

        # Only the blue-cycle encoding uses this cyclic cut. The red
        # recurrence below always uses the original numerical order.
        seq=[a]+arc+[b]+D
        W={(x,y):p.id() for x,y in combinations(seq,2)}
        for x,h,y in combinations(seq,3):
            add([-E[x][h],-E[h][y],W[x,y]])
            add([-W[x,h],-W[h,y],-E[x][y]])
        L,H={},{}
        for width in range(1,40):
            for i in range(40-width):
                j=i+width
                for d,opp,left in ((L,H,True),(H,L,False)):
                    old=(i,j-1) if left else (i+1,j)
                    flip=(i+1,j) if left else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [p.id()]
                        if rhs: d[i,j,k]=rhs[0]
                        if (*old,k) in d: add([-d[*old,k],*rhs])
                        if k==2: add([E[i][j],*rhs])
                        elif (*flip,k-1) in opp:
                            add([E[i][j],-opp[*flip,k-1],*rhs])

    def gate(self,t):
        if t in self.gates: return self.gates[t]
        g=self.gates[t]=self.pool.id()
        arc=self.arc
        for x,s in zip(arc,words[t]):
            self.s.add_clause([-g,self.role[x] if s else -self.role[x]])
        # Short direct clauses from actual P10 copies with 8 or 9
        # vertices in a fixed red clique, not a clique approximation.
        short=set()
        for bit in (True,False):
            K=[x for x,s in zip(arc,words[t]) if s==bit]
            KS=set(K); O=[x for x in V if x not in KS]
            for z in (1,2):
                for outside in combinations(O,z):
                    for kin in combinations(K,10-z):
                        vs=sorted(kin+outside)
                        for rev in (False,True):
                            path=[vs[9-h if rev else h] for h in pat]
                            cl=tuple(sorted(E[x][y] for x,y in zip(path,path[1:])
                                            if x not in KS or y not in KS))
                            short.add(cl)
        kept=set()
        for cl in sorted(short,key=lambda x:(len(x),x)):
            if any(sub in kept for h in range(1,len(cl))
                   for sub in combinations(cl,h)): continue
            kept.add(cl)
            self.s.add_clause([-g,*cl])
        return g

    def query(self,t,budget):
        g=self.gate(t)
        self.s.conf_budget(budget)
        ans=self.s.solve_limited(assumptions=[g])
        if ans is not True: return ans
        B=np.zeros((40,40),bool)
        for z in self.s.get_model():
            if 1<=z<=780:
                i,j=edges[z-1]; B[i,j]=B[j,i]=True
        cnt=certificate(B)
        assert cnt==(0,0,0)
        print("WITNESS",self.key,"certificate",cnt,
              "full symmetric blue masks; bit j = edge to j:",
              [sum(1<<j for j in V if B[i,j]) for i in V],flush=True)
        return True

# The other 16 packed branches were already excluded. Do not equate
# a conflict-budget exit or an untested word with an exclusion.
keys=[(8,29,False),(9,30,False),(1,22,False),(10,29,True),(9,28,True)]
objs=[Branch(*k) for k in keys]
print("packed branches revisited, initial core words:",
      [(o.key,o.initial) for o in objs],flush=True)
stats=Counter()
for budget in (250,900,3000,12000,40000):
    # Round-robin so one expensive word cannot hide an entire branch.
    queues={o:list(o.todo) for o in objs}
    ix=0
    while monotonic()<deadline and any(ix<len(q) for q in queues.values()):
        for o,q in queues.items():
            if ix>=len(q) or monotonic()>=deadline: continue
            t=q[ix]
            ans=o.query(t,budget)
            if ans is True: raise SystemExit
            if ans is False:
                o.todo.remove(t)
                stats["UNSAT words"]+=1
                if not o.todo: print("EXCLUDED",o.key,flush=True)
            else: stats["limited exits"]+=1
        ix+=1
    print("budget",budget,"remaining by branch",[len(o.todo) for o in objs],
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()>=deadline or not any(o.todo for o in objs): break
for o in objs:
    o.s.delete()
    print(o.key,"unresolved lexicographic ballot-word indices",o.todo,flush=True)
print("packed family exact exclosures",16+sum(not o.todo for o in objs),
      "of 21; this run",dict(stats),flush=True)
```
