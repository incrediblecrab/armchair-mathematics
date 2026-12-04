```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Exhaust all four labeled antipodal chord slots independently. Try to
# certify every repetition count, not just the circumference used for SAT.
start = monotonic()
patterns = set(product(range(6), repeat=4))

class Cylinder:
    def __init__(self,a,g,r):
        b,p = 6-a,6+g
        W,H = p*r,6+2*g
        pair = lambda u,v: tuple(sorted((u,v)))
        V = {(x,y) for x in range(W) for y in range(H+1)}
        E = {pair((x,y),((x+1)%W,y)) for x,y in V}
        E.update(pair((x,y),(x,y+1)) for x,y in V if y<H)
        rim = ([(x,0) for x in range(b)] + [(b,y) for y in range(a)] +
               [(x,a) for x in range(b,0,-1)] + [(0,y) for y in range(a,0,-1)])
        D = [[[] for i in range(6)] for j in range(4)]
        for t in range(r):
            for j in range(4):
                def f(x,y):
                    for _ in range(j): x,y=6-y,x
                    return ((p*t+x)%W,y+g)
                V.difference_update(f(x,y) for x in range(1,b) for y in range(1,a))
                E.difference_update(pair(f(x,y),f(x+1,y)) for x in range(b) for y in range(1,a))
                E.difference_update(pair(f(x,y),f(x,y+1)) for x in range(1,b) for y in range(a))
                for i in range(6): D[j][i].append(pair(f(*rim[i]),f(*rim[i+6])))
        self.V=sorted(V); index={v:i for i,v in enumerate(self.V)}
        self.E=[(index[u],index[v]) for u,v in sorted(E)]
        self.D=[[[(index[u],index[v]) for u,v in edges] for edges in group] for group in D]
        self.H=H; self.p=p; self.r=r; self.W=W
        self.adj=[0]*len(V)
        for u,v in self.E:
            self.adj[u]|=1<<v; self.adj[v]|=1<<u

    def og(self,s):
        # The core has no odd cycle of length below seven. Each chord
        # closes a length-six rim arc. Any shorter odd cycle has a chord.
        adj=self.adj.copy(); roots=set()
        for j,i in enumerate(s):
            for u,v in self.D[j][i]:
                adj[u]|=1<<v; adj[v]|=1<<u; roots.add(u)
        def neighbors(m):
            ans=0
            while m:
                b=m&-m; ans|=adj[b.bit_length()-1]; m-=b
            return ans
        ans=7
        for u in roots:
            one=adj[u]; two=neighbors(one)
            if two&one: return 3
            if ans==7 and neighbors(two)&two: ans=5
        return ans

def search(C,targets,seam,deadline):
    # For r=2,3 force identical palettes on the cut in both searches;
    # verified r=2 and r=3 colorings can then be concatenated for all r>=2.
    n=len(C.V)
    var=lambda u,c:1+5*u+c
    act=lambda j,i:1+5*n+6*j+i
    clauses=[]
    for u in range(n):
        X=[var(u,c) for c in range(5)]
        clauses.extend(combinations(X,4))
        clauses.extend(tuple(-v for v in J) for J in combinations(X,3))
    for u,v in C.E:
        clauses.extend((-var(u,c),-var(v,c)) for c in range(5))
    for j in range(4):
        for i in range(6):
            for u,v in C.D[j][i]:
                clauses.extend((-act(j,i),-var(u,c),-var(v,c)) for c in range(5))
    for y in range(C.H+1 if seam else 2):
        u=C.V.index((0,y))
        for c in ((0,1) if y%2==0 else (2,3)): clauses.append((var(u,c),))
    yes=set(); no=set(); unknown=set(); left=set(targets)
    solves=0
    with Solver(name='g4',bootstrap_with=clauses) as S:
        while left and monotonic()<deadline:
            s=min(left)
            S.conf_budget(3000)
            ok=S.solve_limited(assumptions=[act(j,i) for j,i in enumerate(s)])
            solves+=1
            if ok is not True:
                left.remove(s)
                (no if ok is False else unknown).add(s)
                continue
            model={z for z in S.get_model() if z>0}
            P=[sum(1<<c for c in range(5) if var(u,c) in model) for u in range(n)]
            assert all(x.bit_count()==2 for x in P)
            assert all(not(P[u]&P[v]) for u,v in C.E)
            if seam:
                assert all(P[C.V.index((0,y))]==(3 if y%2==0 else 12) for y in range(C.H+1))
            options=[[i for i in range(6) if all(not(P[u]&P[v]) for u,v in C.D[j][i])]
                     for j in range(4)]
            assert all(i in opts for i,opts in zip(s,options))
            proved=set(product(*options))&targets
            assert not(proved&no)
            yes.update(proved); left.difference_update(proved)
    return yes,no,(unknown|left)-yes,solves

configs=[(3,0),(2,0),(1,0),(2,1),(3,1),(1,1)]
results={}
for a,g in configs:
    C=Cylinder(a,g,1)
    girth={s:C.og(s) for s in patterns}
    tri={s for s in patterns if girth[s]==3}
    yes,no,unknown,calls=search(C,patterns-tri,False,min(start+180,monotonic()+26))
    no.update(tri)
    results[a,g]=(girth,yes,no,unknown)
    print("a,g",a,g,"r=1 (odd girth,5:2 status)",
          dict(sorted(Counter((girth[s],"yes" if s in yes else "no" if s in no else "?")
                              for s in patterns).items())),
          "SAT calls",calls,flush=True)

for a,g in configs:
    girth,y1,n1,u1=results[a,g]
    targets=patterns-y1
    if not targets: continue
    if monotonic()>start+245: break
    C2=Cylinder(a,g,2); C3=Cylinder(a,g,3)
    y2,n2,u2,c2=search(C2,targets,True,min(start+253,monotonic()+18))
    y3,n3,u3,c3=search(C3,y2,True,min(start+261,monotonic()+20))
    rem=targets-y3
    print("a,g",a,g,"ALL r from quotient",len(y1),
          "additional ALL r>=2 from compatible 2+3 seams",len(y3),
          "r=2 seam yes/no/?",(len(y2),len(n2),len(u2)),
          "r=3 among seam successes",(len(y3),len(n3),len(u3)),
          "calls",c2,c3,"unsettled for all r>=2",len(rem),flush=True)
    print("unsettled samples: slots; odd girth on closed r=1,2,3",
          [(s,girth[s],C2.og(s),C3.og(s)) for s in sorted(rem)[:8]],flush=True)
print("seconds",round(monotonic()-start,1))
```
