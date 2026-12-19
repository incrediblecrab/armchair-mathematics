```python
import sys, pathlib, time
work = pathlib.Path("/tmp/two_rail_a6izg0_x")
sys.path.insert(0,str(work))
from rail import *

extra = r'''
from collections import deque
def expand(M):
    def permrow(x,a):
        y=0
        while x:
            b=x&-x; y|=1<<a[b.bit_length()-1]; x-=b
        return y
    return tuple(permrow(M[k],a) for k,a in lift)

def closure(alphabet, deadline):
    gens={}
    for p,M in alphabet:
        gens.setdefault((len(p)%10,M),p)
    I=tuple(1<<r for r in reps)
    def make(M):
        F=expand(M)
        @lru_cache(maxsize=16384)
        def row(x):
            z=0
            while x:
                b=x&-x; z|=F[b.bit_length()-1]; x-=b
            return z
        return row
    ops={M:make(M) for d,M in gens}
    root=(0,I); prev={root:None}; Q=deque([root])
    while Q:
        if len(prev)>250000 or time.monotonic()>deadline:
            return ("incomplete",len(prev),len(Q))
        node=Q.popleft(); d,A=node
        for (e,B),p in gens.items():
            f=ops[B]
            key=((d+e)%10,tuple(f(x) for x in A))
            if key in prev: continue
            prev[key]=(node,p)
            if key[0]==5 and not diag(key[1]):
                w=[]
                while prev[key] is not None:
                    key,p=prev[key]; w.append(p)
                return ("ZERO",w[::-1])
            Q.append(key)
    counts=Counter(d for d,M in prev)
    return ("exhausted",len(gens),len(prev),[counts[d] for d in range(10)],
            sorted(Counter(diag(M) for d,M in prev if d==5).items()))

class Robust:
    # Active selector (i,j) enforces properness and both neighbourhood
    # conditions for this possible matching edge, with cyclic rails.
    def __init__(self,n,r=0):
        self.n=n; self.edges=[(i,j) for i,js in enumerate(choices(n)) for j in js]
        self.sel={e:8*n+1+k for k,e in enumerate(self.edges)}
        def v(b,i,c): return 4*(b*n+(i%n))+1+c
        f=[]
        for b in (0,1):
            for i in range(n):
                f.append([v(b,i,c) for c in C])
                f.extend([-v(b,i,c),-v(b,i,d)] for c,d in combinations(C,2))
                f.extend([-v(b,i,c),-v(b,i+1,c)] for c in C)
        for (b,i),c in zip(((0,-1),(0,0),(1,-1),(1,0)),S[reps[r]]):
            f.append([v(b,i,c)])
        for (i,j),q in self.sel.items():
            f.extend([-q,-v(0,i,c),-v(1,j,c)] for c in C)
            for b,h,k in ((0,i,j),(1,j,i)):
                for a,c,d in list(permutations(C,3))+[(c,c,c) for c in C]:
                    f.append([-q,-v(b,h-1,a),-v(b,h+1,c),-v(1-b,k,d)])
        self.sol=Minisat22(bootstrap_with=f)
    def witness(self,edges):
        if not self.sol.solve(assumptions=[self.sel[e] for e in edges]): return None
        m=set(self.sol.get_model()); n=self.n
        return tuple(tuple(next(c for c in C if 4*(b*n+i)+1+c in m) for i in range(n)) for b in (0,1))
    def bad(self,w):
        A,B=w; n=self.n
        return frozenset((i,j) for i,j in self.edges
                         if A[i]==B[j] or len({A[i-1],A[(i+1)%n],B[j]})!=2
                         or len({B[j-1],B[(j+1)%n],A[i]})!=2)
'''
(work/"extra.py").write_text("from rail import *\n"+extra)
from extra import *
start=time.monotonic()
for p in allp(10): get(p)
rng=random.Random(741015)
for _ in range(1536): get(sampler(15)[1](rng))
alphabet=[(tuple(p),unpack(b)) for p,b in db.execute("select p,m from panels order by length(p),p")]
for n in (7,8,10,15):
    Ms=[m for p,m in alphabet if len(p)==n]
    print(n,"panels",len(Ms),"relations",len(set(Ms)),"diags",sorted(Counter(map(diag,Ms)).items()),flush=True)
print("product search",closure(alphabet,start+210),flush=True)

D=Robust(15)
print("all possible edges simultaneously",D.witness(D.edges),flush=True)
for sign in (1,4):
    es=[(i,j) for i,j in D.edges if (j-i)%5==sign]
    w=D.witness(es)
    print("uniform sign",sign,"witness",w,"number forbidden",len(D.bad(w)) if w else None,flush=True)
# Test exact witnesses that cover many permutations at once. A colouring
# valid on a superset of the matching is a witness for every matching in it.
hist=Counter()
for _ in range(100):
    p=sampler(15)[1](rng)
    req=set(enumerate(p)); w=D.witness(req)
    if w is None:
        print("no 0101 seam",p,"diagonal mask",diag(get(p)),flush=True); break
    bad=D.bad(w); req.update(set(D.edges)-bad)
    tries=list(bad); rng.shuffle(tries)
    for e in tries:
        if e not in bad: continue
        v=D.witness(req|{e})
        if v:
            w=v; bad=D.bad(v); req.update(set(D.edges)-bad)
    hist[len(bad)]+=1
print("forbidden-edge counts for maximal witness templates",sorted(hist.items()),"seconds",round(time.monotonic()-start,1),flush=True)
```
