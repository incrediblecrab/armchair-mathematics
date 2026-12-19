```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="one-hub-shores-"))
src = r'''
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import or_, and_
from time import monotonic

LF = tuple(tuple(map(int, f)) for f in "019 089 126 167 179 236 345 356 789".split())
LM = tuple(f for f in LF if f not in ((0,8,9),(7,8,9)))
def edges(faces):
    return {tuple(sorted(e)) for f in faces for e in combinations(f,2)}
forbid = {e for e in edges(LF) if max(e)<8 and e[1]!=e[0]+1}
def adj(n, faces):
    N = [set() for _ in range(n)]
    for i,j in edges(faces):
        N[i].add(j); N[j].add(i)
    return N
def normalize(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
def left_words():
    N = adj(10,LF)
    touched = set().union(*map(set,LM))
    assert set(range(8)) <= touched
    out = {}
    for tail in product(range(4),repeat=8):
        x = (0,1)+tail   # 01 belongs to a marked triangle
        w = x[:8]
        if w in out or normalize(w)!=w: continue
        if not all(len({x[i] for i in f})==3 for f in LM): continue
        if not all(len({x[i] for i in N[v]})>=min(3,len(N[v]))
                   for v in range(10) if v not in touched): continue
        y = x + tuple(6-sum(x[i] for i in f) for f in LM)
        G = adj(len(y), LF + tuple((10+k,f[i],f[(i+1)%3])
                    for k,f in enumerate(LM) for i in range(3)))
        assert all(len({y[j] for j in ns})>=min(len(ns),3) for ns in G)
        out[w]=x[8:]
    return out
LEFT = left_words()
assert len(LEFT)==32

@lru_cache(None)
def polygons(path):
    if tuple(sorted((path[0],path[-1]))) in forbid: return ()
    if len(path)==2: return ((),)
    return tuple(((path[0],path[k],path[-1]),)+a+b
                 for k in range(1,len(path)-1)
                 for a in polygons(path[:k+1])
                 for b in polygons(path[k:]))
def shores(b):
    h=b
    for d in range(3,b+1):
        for rim in combinations(range(b),d):
            gaps = []
            wheel = []
            for i,j in zip(rim,rim[1:]+rim[:1]):
                path = tuple(k%b for k in range(i,(j if j>i else j+b)+1))
                gap = polygons(path)
                if not gap: break
                gaps.append(gap)
                wheel.append((h,i,j))
            else:
                for P in product(*gaps):
                    yield tuple(wheel)+sum(P,())

class Rows:
    def __init__(self,b):
        self.b=b
        # A bit is a full core assignment in one palette, including the hub.
        p=b+1-8
        stride=4**p
        sub=(1<<stride)-1
        self.all=(1<<(len(LEFT)*stride))-1
        self.vc=[]
        for i in range(8):
            self.vc.append(tuple(sum(sub<<(j*stride) for j,w in enumerate(LEFT)
                                        if w[i]==c) for c in range(4)))
        for i in range(p):
            k=4**i
            base=((1<<k)-1)*(self.all//((1<<(4*k))-1))
            self.vc.append(tuple(base<<(c*k) for c in range(4)))
    @lru_cache(None)
    def sees(self,ns):
        t=min(3,len(ns))
        masks=[reduce(or_,(self.vc[i][c] for i in ns),0) for c in range(4)]
        return reduce(or_,(reduce(and_,q,self.all) for q in combinations(masks,t)),0)
    def check(self,F):
        # Close all rim intervals before testing the hub's neighborhood.
        N=adj(self.b+1,F)
        R=tuple(self.sees(tuple(sorted(f))) for f in F)
        private=range(8,self.b+1)
        good=tuple(self.sees(tuple(sorted(N[v]))) for v in private)
        incident=tuple(sum(1<<j for j,f in enumerate(F) if v in f) for v in private)
        suffix=[self.all]*(len(F)+1)
        for k in reversed(range(len(F))): suffix[k]=suffix[k+1]&R[k]
        bare=reduce(and_,good,self.all)
        if suffix[0]&bare: return True,True,None
        # Independent markings. At a node one witness can certify every
        # completion if it makes every undecided face rainbow and already
        # satisfies each private vertex not touched by a forced mark.
        def visit(k,M,rows):
            allowed=rows
            for inc,g in zip(incident,good):
                if not inc&M: allowed &= g
            if allowed&suffix[k]: return None
            if not rows or k==len(F): return M
            fail=visit(k+1,M|(1<<k),rows&R[k])
            if fail is not None: return fail
            return visit(k+1,M,rows)
        fail=visit(0,0,self.all)
        return fail is None,False,fail

def run(b,deadline=None):
    rows=Rows(b)
    n=univ=0; bydegree=[0]*(b+1)
    start=monotonic()
    for F in shores(b):
        assert len(F)==b
        ok,u,fail=rows.check(F)
        n+=1; univ+=u; bydegree[sum(b in f for f in F)]+=1
        if not ok:
            print("EMPTY",b,F,"marked face indices",
                  [i for i in range(b) if fail>>i&1],flush=True)
            return False
        if deadline and n%256==0 and monotonic()>deadline:
            print("PARTIAL boundary",b,"cores",n,"one-witness",univ,flush=True)
            return False
    print("COMPLETE right core order",b+1,"boundary",b,"legal shores",n,
          "independent marked shores",n*(1<<b),"single witnesses for all markings",univ,
          "shore counts by hub degree 3..b",bydegree[3:],
          "seconds",round(monotonic()-start,2),flush=True)
    rows.sees.cache_clear()
    return True
'''
(work/"hub.py").write_text(src)
print("workspace",work,flush=True)
exec(compile(src,"hub.py","exec"))
print("left words",len(LEFT),"forbidden shared chords",sorted(forbid),flush=True)
end=monotonic()+245
for b in range(8,12):
    if not run(b,end): break
```
