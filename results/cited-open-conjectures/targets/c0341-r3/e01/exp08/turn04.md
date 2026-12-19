```python
from itertools import product, combinations
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Let each of the four shared boundary arcs now have its OWN length.
# Variable order r[0:4], h[0:4], t[0:4], e[0:4]. Class 4 means >=4.
start = time.monotonic()
def skeleton(d,m):
    E=[]
    for i in range(4*m):
        n=(i+1)%(4*m)
        E.append((3*i+1,3*n+1,12+i%4))
        for z,f,H in [(0,i%4,12*m),(2,(i-d)%4,12*m+1)]:
            E.extend([(3*i+z,3*n+z,f),(H,3*i+z,4+f),
                      (3*i+z,3*i+1,8+f)])
    return 12*m+2,E

def shortforms(d,m):
    N,E=skeleton(d,m)
    adj=[[] for _ in range(N)]
    for a,b,q in E:
        adj[a].append((b,q)); adj[b].append((a,q))
    out=set()
    for a in range(N):
        def visit(v,used,qs):
            for b,q in adj[v]:
                if b==a and len(qs)>=2:
                    out.add(tuple(sorted(qs+(q,))))
                elif b>a and b not in used and len(qs)<4:
                    visit(b,used|{b},qs+(q,))
        visit(a,{a},())
    return out

# Independently count the allowed parameter vectors. Given r, hub constraints
# involve only h, and given r,t each boundary-arc constraint involves only e_i.
Q=np.array(list(product(range(1,5),repeat=4)),dtype=np.int16)
def eligibility(forms):
    inner=[f for f in forms if max(f)<8]
    outer=[f for f in forms if f not in inner]
    assert all(sum(q>=12 for q in f)==1 and
               all(q<4 or q>=8 for q in f) for f in outer)
    total=constant=0
    for r in Q:
        ok=np.ones(len(Q),bool)
        for f in inner:
            L=sum(r[q] if q<4 else Q[:,q-4] for q in f)
            ok &= (L!=3)&(L!=5)
        allowed=np.ones((4,256,4),bool)
        for f in outer:
            L=sum(r[q] if q<4 else Q[:,q-8] for q in f if q<12)
            V=np.asarray(L).reshape(-1,1)+np.arange(1,5)
            allowed[max(f)-12] &= (V!=3)&(V!=5)
        h=int(ok.sum())
        total+=h*int(allowed.sum(axis=2).prod(axis=0).sum())
        constant+=h*int(allowed.all(axis=0).sum())
    return total,constant

def onehot(S,L):
    S.add_clause(L)
    for a,b in combinations(L,2): S.add_clause([-a,-b])
def X(q,l): return 4*q+l
def Y(q,l): return 3*q+l

class Target:
    def __init__(self,d,t):
        self.N,self.E=skeleton(d,1)
        self.t=t
        self.S=S=Solver(name="g4")
        if t==5:
            adj=[{(c-1)%5,(c+1)%5} for c in range(5)]
        else:
            sets=list(map(set,combinations(range(5),2)))
            adj=[{j for j,T in enumerate(sets) if not T&U} for U in sets]
        self.mask=[[0]*t for _ in range(t)]
        def C(v,c): return 49+t*v+c
        for v in range(self.N): onehot(S,[C(v,c) for c in range(t)])
        S.add_clause([C(self.N-2,0)])
        for c in range(t):
            row={c}
            for l in range(1,6):
                row=set.union(*(adj[z] for z in row))
                if l>=4: assert len(row)==t
                if l<=4:
                    for z in row: self.mask[c][z]|=1<<(l-1)
                if l<=3:
                    for a,b,q in self.E:
                        S.add_clause([-Y(q,l),-C(a,c)]+[C(b,z) for z in row])

    def colors(self):
        pos=set(self.S.get_model())
        return tuple(next(c for c in range(self.t) if 49+self.t*v+c in pos)
                     for v in range(self.N))

    def rectangle(self,colors):
        box=[15]*16
        for a,b,q in self.E: box[q]&=self.mask[colors[a]][colors[b]]
        return tuple(box)

    def witness(self,x):
        if not self.S.solve(assumptions=[Y(q,l) for q,l in enumerate(x) if l<4]):
            return None
        colors=self.colors()
        box=self.rectangle(colors)
        assert all(B&(1<<(l-1)) for B,l in zip(box,x))
        for l in (3,1,2):
            bit=1<<(l-1)
            for q in range(16):
                if box[q]&bit or (l<=2 and box[q]&(3^bit)): continue
                ask=[Y(i,k) for i,B in enumerate(box) for k in (1,2,3)
                     if B&(1<<(k-1))]
                if self.S.solve(assumptions=ask+[Y(q,l)]):
                    colors=self.colors()
                    new=self.rectangle(colors)
                    assert all((u&v)==u for u,v in zip(box,new)) and new[q]&bit
                    box=new
        return colors

example=(1,3,2,1,1,2,3,2,1,1,2,1,1,1,1,1)
for d in (1,0):
    forms=shortforms(d,2)
    assert forms==shortforms(d,3) and forms<=shortforms(d,1)
    total,constant=eligibility(forms)
    S=Solver(name="g4")
    for q in range(16): onehot(S,[X(q,l) for l in range(1,5)])
    nogoods=set()
    for f in forms:
        qs=sorted(set(f))
        for ls in product(range(1,7-len(f)),repeat=len(qs)):
            if sum(f.count(q)*l for q,l in zip(qs,ls)) in (3,5):
                nogoods.add(tuple(-X(q,l) for q,l in zip(qs,ls)))
    for cl in sorted(nogoods): S.add_clause(cl)
    S.set_phases([X(q,1) for q in range(16)])
    targets=[Target(d,t) for t in (5,10)]
    print("d",d,"forms,nogoods",len(forms),len(nogoods),
          "eligible arbitrary/constant boundary vectors",total,constant,
          "sample C5 endpoint colors, (U,B,L)*4 then hubs",
          targets[0].witness(example),flush=True)
    stats=Counter()
    misses=[]
    covered=set()
    done=False
    while time.monotonic()-start<245 and len(misses)<4:
        if not S.solve():
            done=True
            break
        pos=set(S.get_model())
        x=tuple(next(l for l in range(1,5) if X(q,l) in pos) for q in range(16))
        assert all(sum(x[q] for q in f) not in (3,5) for f in forms)
        for target in targets:
            colors=target.witness(x)
            if colors is None: continue
            stats[target.t]+=1
            if target.t==10 and stats[10]<=2: print("needs Petersen",d,x,colors,flush=True)
            # Recompute each rotated rectangle FROM its actual joint coloring.
            # No symmetry-only blocks, and no independence assumption on caps.
            for s in range(4):
                c=tuple(colors[3*((i+s)%4)+z] for i in range(4)
                        for z in range(3))+colors[-2:]
                box=target.rectangle(c)
                if box not in covered:
                    covered.add(box)
                    S.add_clause([X(q,l) for q,B in enumerate(box) for l in range(1,5)
                                  if not B&(1<<(l-1))])
            break
        else:
            misses.append(x)
            S.add_clause([-X(q,l) for q,l in enumerate(x)])
            print("quotient miss",d,x,flush=True)
    print("d",d,"exhausted",done,"target witness counts",dict(stats),
          "distinct directly certified coloring rectangles",len(covered),
          "misses",misses,"elapsed",round(time.monotonic()-start,2),flush=True)
    S.delete()
    for t in targets: t.S.delete()
```
