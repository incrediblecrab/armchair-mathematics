```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from pysat.solvers import Minisat22

@lru_cache(None)
def triang(lo, hi):
    if hi <= lo + 1:
        return ((),)
    return tuple(l + r + ((lo, j, hi),) for j in range(lo + 1, hi)
                 for l in triang(lo, j) for r in triang(j, hi))

D = triang(0, 5)
C = range(4)
H = ("h", 0)

def graph(w, marks=(), collar=True):
    adj = defaultdict(set)
    capfaces = []
    def triangle(f):
        for v, z in combinations(f, 2):
            adj[v].add(z)
            adj[z].add(v)
    for i, d in enumerate(w):
        j = (i + 1) % len(w)
        U, M, V, R, A, Q = rim = (
            ("u", i), ("m", i), ("u", j), ("q", j), ("a", i), ("q", i))
        fs = [(H,U,M), (H,M,V)] + [tuple(rim[t] for t in f) for f in D[d]]
        for f in fs:
            triangle(f)
        capfaces.extend(fs)
        if collar:
            B,E,S,X = ("b",i),("b",j),("s",i),("x",i)
            for f in [(B,Q,X),(Q,A,X),(A,B,X),(A,B,S),(A,S,E),(A,E,R)]:
                triangle(f)
    for j in marks:
        t = ("t", j)
        for v in capfaces[j]:
            adj[t].add(v)
            adj[v].add(t)
    return adj, capfaces

def profile(adj, paint):
    counts = {v:len({paint[z] for z in nb}) for v,nb in adj.items()}
    assert all(counts[v] >= min(3,len(nb)) for v,nb in adj.items())
    return dict(sorted(Counter(counts.values()).items()))

# For each exceptional word, try a short certificate: an unmarked coloring
# with F its set of non-rainbow cap faces, and for each f in F a coloring
# with just f marked that is rainbow on every cap face. Such certificates
# survive every superset of marks on their rainbow faces.
class Solver:
    def __init__(self,w,marks=()):
        self.adj,self.fs = graph(w,marks)
        self.s = Minisat22()
        self.cols = {v:tuple(range(4*i+1,4*i+5)) for i,v in enumerate(self.adj)}
        self.guards = [4*len(self.adj)+1+i for i in range(len(self.fs))]
        add = self.s.add_clause
        for v,nb in self.adj.items():
            row = self.cols[v]
            add(row)
            for a,b in combinations(row,2):
                add([-a,-b])
            for allowed in combinations(C,min(3,len(nb))-1):
                add([self.cols[z][c] for z in nb for c in C if c not in allowed])
        add([self.cols[H][0]])
        for f,g in zip(self.fs,self.guards):
            for v,z in combinations(f,2):
                for c in C:
                    add([-g,-self.cols[v][c],-self.cols[z][c]])
    def find(self,rainbow):
        if not self.s.solve(assumptions=[self.guards[j] for j in rainbow]):
            return None
        pos = set(self.s.get_model())
        paint = {v:next(c for c in C if r[c] in pos) for v,r in self.cols.items()}
        profile(self.adj,paint)
        assert all(len({paint[v] for v in self.fs[j]})==3 for j in rainbow)
        return paint

def rows(w,col):
    return "/".join("".join(str(col[r,i]) for i in range(len(w)))
                    for r in "umqabsx")

exceptional = [(0,0,0),(0,7,2),(0,12,2),(1,7,2),(1,12,2),(2,2,2),(7,7,7)]
allf = set(range(18))
for w in exceptional:
    repairs = {}
    for j in range(18):
        J = Solver(w,[j])
        col = J.find(allf)
        if col is not None:
            repairs[j] = col
        J.s.delete()
    J = Solver(w)
    base = J.find(allf - repairs.keys())
    if base is None:
        print("word",w,"needs more general mark intervals; singleton repairs",
              sorted(repairs),flush=True)
        J.s.delete()
        continue
    getF = lambda col: {j for j,f in enumerate(J.fs) if len({col[v] for v in f})<3}
    F = getF(base)
    assert F <= repairs.keys()
    for k in range(min(3,len(F))+1):
        for cand in combinations(sorted(repairs),k):
            col = J.find(allf-set(cand))
            if col is not None:
                base,F = col,getF(col)
                break
        else:
            continue
        break
    J.s.delete()
    assert F <= repairs.keys()
    covered = 2**(18-len(F)) + sum(2**(17-i) for i in range(len(F)))
    assert covered == 2**18
    print("word",w,"repairable singleton count",len(repairs),"F",sorted(F),
          "base",rows(w,base),"repairs (face,rows,mark color)",
          [(j,rows(w,repairs[j]),repairs[j]['t',j]) for j in sorted(F)],
          "mark patterns certified",covered,flush=True)

w = (0,3,0)
def decode(rowdata):
    return {H:0, **{(r,i):int(c) for r,row in zip("umqabsx",rowdata.split("/"))
                     for i,c in enumerate(row)}}
cap = decode("300/010/122/211")
full = decode("300/012/221/312/103/000/000")
lists = [sorted(set(C)-{cap['a',(i-1)%3],cap['q',i],cap['a',i]}) for i in range(3)]
print("fixed-cap certificate",w,"cap seen histogram",profile(graph(w,collar=False)[0],cap),
      "b lists",lists,"free full seen histogram",profile(graph(w)[0],full),
      "free full neighborhood sizes by row",{
          r:tuple(len({full[v] for v in graph(w)[0][r,i]}) for i in range(3))
          for r in "umqabsx"},flush=True)
```
