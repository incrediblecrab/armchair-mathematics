```python
from itertools import combinations, product
from collections import Counter
import time
from pysat.solvers import Solver

# Exhaustive length boxes, not a random sample. Class 4 means ANY length >=4.
# First try a four-column coloring that lifts to every repetition count.
# If necessary, try compatible eight- and twelve-column colorings: concatenating
# those two closed strips covers every m>=2 without changing either hub color.
start = time.monotonic()
def core(ms):
    ids = {}
    def idx(key):
        if key not in ids: ids[key] = len(ids)
        return ids[key]
    H, J = idx("H"), idx("J")
    edges = []
    for arm,m in enumerate(ms):
        def v(i,z):
            i %= 4*m
            return idx((arm if i else -1,i,z))
        for i in range(4*m):
            f,j = i%4,(i-1)%4
            edges.extend([(v(i,0),v(i+1,0),f), (v(i,2),v(i+1,2),j),
                          (v(i,1),v(i+1,1),12),
                          (H,v(i,0),4+f),(J,v(i,2),4+j),
                          (v(i,0),v(i,1),8+f),(v(i,2),v(i,1),8+j)])
    return len(ids),edges

def cycle_forms(m):
    n,E=core([m])
    adj=[[] for _ in range(n)]
    for a,b,q in E:
        adj[a].append((b,q)); adj[b].append((a,q))
    forms=set()
    for a in range(n):
        def visit(b,used,qs):
            for c,q in adj[b]:
                if c==a and len(qs)>=2:
                    forms.add(tuple(sorted(qs+(q,))))
                elif c>a and c not in used and len(qs)<4:
                    visit(c,used|{c},qs+(q,))
        visit(a,{a},())
    return forms

forms=cycle_forms(2)
assert forms==cycle_forms(3)
# With >=8 columns a skeleton cycle of length <=5 cannot wind horizontally.
# If it uses a hub, deleting that hub leaves a path of length <=3; no such
# cycle uses both hubs (their distance is 4). Thus these forms apply to all m>=2.
def X(q,l): return 4*q+l
forbidden=set()
for f in forms:
    qs=sorted(set(f))
    for ls in product(range(1,7-len(f)),repeat=len(qs)):
        L=sum(f.count(q)*l for q,l in zip(qs,ls))
        if L in (3,5):
            forbidden.add(tuple(-X(q,l) for q,l in zip(qs,ls)))

perms=[]
for rot in range(4):
    for sign in (1,-1):
        perm=[]
        for block in (0,4,8):
            for i in range(4):
                z=rot+sign*i-(sign==-1 and block==0)
                perm.append(block+z%4)
        perms.append(tuple(perm+[12]))
for P in perms:
    assert {tuple(sorted(P[q] for q in f)) for f in forms}==forms

def onehot(S,vs):
    S.add_clause(vs)
    for a,b in combinations(vs,2): S.add_clause([-a,-b])

def Y(q,l): return 3*q+l
class Target:
    def __init__(self,t,ms):
        n,self.E=core(ms)
        self.n,self.t=n,t
        S=self.S=Solver(name="g4")
        if t==5:
            adj=[{(a-1)%5,(a+1)%5} for a in range(5)]
        else:
            sets=list(map(set,combinations(range(5),2)))
            adj=[{i for i,T in enumerate(sets) if not T&U} for U in sets]
        mask=self.mask=[[0]*t for _ in range(t)]
        def C(v,c): return 40+t*v+c
        for v in range(n): onehot(S,[C(v,c) for c in range(t)])
        S.add_clause([C(0,0)])
        for c in range(t):
            row={c}
            for l in range(1,6):
                row=set.union(*(adj[z] for z in row))
                if l>=4: assert len(row)==t
                if l<=4:
                    for z in row: mask[c][z]|=1<<(l-1)
                if l<=3:
                    for a,b,q in self.E:
                        S.add_clause([-Y(q,l),-C(a,c)]+[C(b,z) for z in row])
    def box(self):
        pos=set(self.S.get_model())
        colors=[next(c for c in range(self.t) if 40+self.t*v+c in pos)
                for v in range(self.n)]
        box=[15]*13
        for a,b,q in self.E: box[q]&=self.mask[colors[a]][colors[b]]
        return box
    def cover(self,x):
        if not self.S.solve(assumptions=[Y(q,l) for q,l in enumerate(x) if l<4]):
            return None
        box=self.box()
        assert all(B & (1<<(l-1)) for B,l in zip(box,x))
        # Pareto-enlarge a verified coloring rectangle. Keeping every previously
        # allowed length protects the witness even when SAT changes its coloring.
        for l in (3,1,2):
            bit=1<<(l-1)
            for q in range(13):
                if box[q]&bit or (l<=2 and box[q]&(3^bit)): continue
                ask=[Y(i,k) for i,B in enumerate(box) for k in (1,2,3)
                     if B & (1<<(k-1))]
                if self.S.solve(assumptions=ask+[Y(q,l)]):
                    new=self.box()
                    assert all((u&v)==u for u,v in zip(box,new)) and new[q]&bit
                    box=new
        return box

targets=[("C5/4",Target(5,[1])),("KG/4",Target(10,[1])),
         ("C5/8+12",Target(5,[2,3])),("KG/8+12",Target(10,[2,3]))]
S=Solver(name="g4")
for q in range(13): onehot(S,[X(q,l) for l in range(1,5)])
for cl in sorted(forbidden): S.add_clause(cl)
S.set_phases([X(q,1) for q in range(13)])
counts=Counter()
miss=[]
added=set()
complete=False
while time.monotonic()-start<245 and len(miss)<5:
    if not S.solve():
        complete=True
        break
    pos=set(S.get_model())
    x=tuple(next(l for l in (1,2,3,4) if X(q,l) in pos) for q in range(13))
    assert all(sum(x[q] for q in f) not in (3,5) for f in forms)
    for name,target in targets:
        box=target.cover(x)
        if box is not None:
            counts[name]+=1
            if counts[name]==1 and name!="C5/4":
                print("first requiring",name,x,flush=True)
            break
    else:
        miss.append(x)
        print("uncovered by both quotient constructions:",x,flush=True)
        box=[1<<(l-1) for l in x]
    for P in perms:
        b=tuple(box[q] for q in P)
        if b not in added:
            added.add(b)
            S.add_clause([X(q,l) for q,z in enumerate(b) for l in range(1,5)
                          if not z&(1<<(l-1))])
    if sum(counts.values()) in (100,1000,5000):
        print("progress",dict(counts),"boxes",len(added),
              "seconds",round(time.monotonic()-start,1),flush=True)
print("exhausted",complete,"certificate representatives",dict(counts),
      "distinct boxes incl. symmetry/misses",len(added),"misses",miss,
      "short-cycle forms",len(forms),"short-cycle nogoods",len(forbidden),
      "seconds",round(time.monotonic()-start,2))
```
