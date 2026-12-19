```python
from itertools import product, combinations
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
sample = (1,3,2,1, 1,2,3,2, 1,1,2,1, 1,1,1,1)

def core(d, ms):
    # All arms share their hubs and their phase-zero cut triple. A single
    # closed arm of length 4 already lifts to every repetition count.
    ids = {"H":0, "J":1}
    edges, arms = [], []
    for arm,m in enumerate(ms):
        vs = []
        for i in range(4*m):
            row = []
            for z in range(3):
                key = (arm if i else -1,i,z)
                if key not in ids: ids[key] = len(ids)
                row.append(ids[key])
            vs.append(tuple(row))
        arms.append(vs)
        for i,(u,b,l) in enumerate(vs):
            U,B,L = vs[(i+1)%len(vs)]
            f,j = i%4,(i-d)%4
            edges.extend([(u,U,f),(l,L,j),(b,B,12+f),
                          (0,u,4+f),(1,l,4+j),(u,b,8+f),(l,b,8+j)])
    return len(ids),edges,arms

def forms(d,m):
    n,E,_ = core(d,[m])
    adj = [[] for _ in range(n)]
    for a,b,q in E:
        adj[a].append((b,q))
        adj[b].append((a,q))
    out = set()
    for a in range(n):
        def visit(v,used,qs):
            for b,q in adj[v]:
                if b==a and len(qs)>=2:
                    out.add(tuple(sorted(qs+(q,))))
                elif b>a and b not in used and len(qs)<4:
                    visit(b,used|{b},qs+(q,))
        visit(a,{a},())
    return sorted(out)

Q = np.array(list(product(range(1,5),repeat=4)),dtype=np.int16)
def eligibility(fs):
    # The mixed 5-edge skeleton cycle H-U-B-B'-U'-H involves h,t AND e.
    # Condition on r,h,t before multiplying the four boundary choices.
    inner = [f for f in fs if max(f)<12]
    assert all(max(f)<8 for f in inner)
    outer = []
    def part(f,offset):
        return sum((Q[:,q-offset] for q in f if offset<=q<offset+4),
                   np.zeros(len(Q),dtype=np.int16))
    for f in fs:
        if max(f)<12: continue
        assert sum(q>=12 for q in f)==1
        outer.append((max(f)-12,part(f,0),
                      part(f,4)[:,None]+part(f,8)[None,:]))
    pairs = [(part(f,0),part(f,4)) for f in inner]
    pop = np.array([b.bit_count() for b in range(16)],dtype=np.uint8)
    allow = np.array([sum(1<<(e-1) for e in range(1,5) if k+e not in (3,5))
                      for k in range(21)],dtype=np.uint8)
    total = constant = 0
    for i in range(256):
        ok = np.ones(256,dtype=bool)
        for r,h in pairs:
            s = r[i]+h
            ok &= (s!=3)&(s!=5)
        M = np.full((4,int(ok.sum()),256),15,dtype=np.uint8)
        for z,r,ht in outer:
            M[z] &= allow[r[i]+ht[ok,:]]
        total += int(pop[M].prod(axis=0,dtype=np.int32).sum(dtype=np.int64))
        constant += int(pop[np.bitwise_and.reduce(M,axis=0)].sum(dtype=np.int64))
    return total,constant

def onehot(vs):
    return [vs]+[[-a,-b] for a,b in combinations(vs,2)]
def X(q,l): return 4*q+l
def Y(q,l): return 3*q+l
def kg(n,k):
    sets = list(combinations(range(n),k))
    return sets,[{b for b,B in enumerate(sets) if set(A).isdisjoint(B)} for A in sets]
def walks(adj,limit):
    W = [[{i} for i in range(len(adj))]]
    for _ in range(limit):
        W.append([set.union(*(adj[c] for c in row)) for row in W[-1]])
    return W

class Target:
    def __init__(self,d,ms,t):
        self.n,self.E,self.arms = core(d,ms)
        adj = ([{(c-1)%5,(c+1)%5} for c in range(5)] if t==5 else kg(5,2)[1])
        W = walks(adj,5)
        assert all(len(row)==t for l in (4,5) for row in W[l])
        self.t = t
        self.mask = [[sum(1<<(l-1) for l in range(1,5) if b in W[l][a])
                      for b in range(t)] for a in range(t)]
        def C(v,c): return 49+t*v+c
        cs = [[C(0,0)]]
        for v in range(self.n): cs.extend(onehot([C(v,c) for c in range(t)]))
        for a,b,q in self.E:
            for c in range(t):
                for l in range(1,4):
                    cs.append([-Y(q,l),-C(a,c)]+[C(b,e) for e in sorted(W[l][c])])
        self.S = Solver(name="g4",bootstrap_with=cs)

    def decode(self):
        pos = set(self.S.get_model())
        return tuple(next(c for c in range(self.t) if 49+self.t*v+c in pos)
                     for v in range(self.n))

    def rectangle(self,C):
        B = [15]*16
        for a,b,q in self.E: B[q] &= self.mask[C[a]][C[b]]
        return tuple(B)

    def witness(self,x):
        if not self.S.solve(assumptions=[Y(q,l) for q,l in enumerate(x) if l<4]):
            return None
        C = self.decode()
        B = self.rectangle(C)
        assert all(z&(1<<(l-1)) for z,l in zip(B,x))
        for l in (3,1,2):
            bit = 1<<(l-1)
            for q in range(16):
                if B[q]&bit or (l<=2 and B[q]&(3^bit)): continue
                ask = [Y(j,k) for j,z in enumerate(B) for k in (1,2,3)
                       if z&(1<<(k-1))]
                if self.S.solve(assumptions=ask+[Y(q,l)]):
                    C = self.decode()
                    new = self.rectangle(C)
                    assert all((u&v)==u for u,v in zip(B,new)) and new[q]&bit
                    B = new
        return C

def compact_sample_certificate(d,m):
    # Try for an explicit (7:3) coloring, stronger than just passing (5:2).
    n,E,arms = core(d,[m])
    sets,adj = kg(7,3)
    t = len(sets)
    W = walks(adj,max(sample))
    def C(v,c): return 1+t*v+c
    cs = [[C(0,0)]]
    for v in range(n): cs.extend(onehot([C(v,c) for c in range(t)]))
    for a,b,q in E:
        for c in range(t):
            cs.append([-C(a,c)]+[C(b,e) for e in sorted(W[sample[q]][c])])
    with Solver(name="g4",bootstrap_with=cs) as S:
        S.conf_budget(30000)
        ans = S.solve_limited()
        if ans is not True: return ans
        pos = set(S.get_model())
        cols = [next(c for c in range(t) if C(v,c) in pos) for v in range(n)]
        assert all(cols[b] in W[sample[q]][cols[a]] for a,b,q in E)
        fmt = lambda v: ''.join(str(a) for a in sets[cols[v]])
        print("sample (7:3) d,m",d,m,"hub colors",fmt(0),fmt(1),
              "cut triples",[tuple(map(fmt,row)) for row in arms[0]],flush=True)
        return True

for d in (1,0):
    if compact_sample_certificate(d,1) is not True:
        print("sample three-period (7:3) solver status",
              compact_sample_certificate(d,3),flush=True)

for d in (1,0):
    fs = forms(d,2)
    assert fs==forms(d,3) and set(fs)<=set(forms(d,1))
    # With >=8 columns a hub-free short cycle cannot wind; a short cycle
    # through a hub contains a rim-to-rim path of length at most three.
    cs = []
    for q in range(16): cs.extend(onehot([X(q,l) for l in range(1,5)]))
    nogoods = set()
    for f in fs:
        qs = sorted(set(f))
        for L in product(range(1,7-len(f)),repeat=len(qs)):
            if sum(f.count(q)*l for q,l in zip(qs,L)) in (3,5):
                nogoods.add(tuple(-X(q,l) for q,l in zip(qs,L)))
    cs.extend(map(list,sorted(nogoods)))
    print("d",d,"forms,nogoods",len(fs),len(nogoods),
          "eligible arbitrary/constant boundary vectors",eligibility(fs),flush=True)
    S = Solver(name="g4",bootstrap_with=cs)
    S.set_phases([X(q,1) for q in range(16)])
    targets = [(f"{t}/{ms}",Target(d,ms,t)) for ms in ([1],[2,3]) for t in (5,10)]
    stats,boxes,misses = Counter(),set(),[]
    exhausted = False
    while time.monotonic()-start<246 and len(misses)<4:
        if not S.solve():
            exhausted = True
            break
        pos = set(S.get_model())
        x = tuple(next(l for l in range(1,5) if X(q,l) in pos) for q in range(16))
        assert all(sum(x[q] for q in f) not in (3,5) for f in fs)
        for name,T in targets:
            colors = T.witness(x)
            if colors is None: continue
            stats[name] += 1
            colorings = [colors]
            if len(T.arms)==1:
                vs = T.arms[0]
                for s in (1,2,3):
                    c = list(colors)
                    for i,row in enumerate(vs):
                        for z,v in enumerate(row): c[v] = colors[vs[(i+s)%4][z]]
                    colorings.append(c)
            for c in colorings:
                B = T.rectangle(c)
                if B in boxes: continue
                boxes.add(B)
                cl = [X(q,l) for q,z in enumerate(B) for l in range(1,5)
                      if not z&(1<<(l-1))]
                cs.append(cl)
                S.add_clause(cl)
            break
        else:
            misses.append(x)
            S.add_clause([-X(q,l) for q,l in enumerate(x)])
            print("quotient miss",d,x,flush=True)
    if exhausted and not misses:
        with Solver(name="m22",bootstrap_with=cs) as check:
            assert not check.solve()
    print("d",d,"exhausted",exhausted,"joint witness counts",dict(stats),
          "verified rectangles",len(boxes),"misses",misses,
          "elapsed",round(time.monotonic()-start,2),flush=True)
    S.delete()
    for _,T in targets: T.S.delete()
```
