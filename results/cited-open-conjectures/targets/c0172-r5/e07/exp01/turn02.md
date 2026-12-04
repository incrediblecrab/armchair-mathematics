```python
from pathlib import Path
w = Path("/home/runner/work/_temp/w/grid3-udf7famw")
(w/"cover.py").write_text(r'''
import pickle, random, time
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from pysat.solvers import Solver
W = Path(__file__).parent
P,G,R,T,M,C,J = pickle.loads((W/"tiles.pkl").read_bytes())
K = [M[j] for j in J]
D = [len(k) for k in K]
ALL = [(1<<d)-1 for d in D]
S = [set() for _ in range(16)]
I = [[] for _ in S]
for i,s in enumerate(C):
    for j,v in enumerate(s):
        I[v].append((i,j))
        S[v].update((s[(j+1)%4], s[(j-1)%4]))

def assemble(x):
    adj = [set() for _ in S]
    maps = []
    for i,k in enumerate(x):
        _,a = G[K[i][k]]
        mp = list(C[i])+list(range(len(adj),len(adj)+len(a)-4))
        maps.append(mp)
        adj.extend(set() for _ in a[4:])
        for v,ns in enumerate(a):
            adj[mp[v]].update(mp[u] for u in ns)
    return adj,maps

def witness(x, rng):
    adj,mp = assemble(x)
    n = len(adj)
    def lit(v,c): return 4*v+c+1
    F = [[lit(v,c) for c in range(4)] for v in range(n)]
    for v,a in enumerate(adj):
        for c,d in combinations(range(4),2):
            F.append([-lit(v,c),-lit(v,d)])
        for p in combinations(range(4),5-min(3,len(a))):
            F.append([lit(u,c) for u in sorted(a) for c in p])
    F.append([1])
    with Solver(name='g4', bootstrap_with=F) as s:
        s.set_phases([lit(v,rng.randrange(4)) for v in range(1,n)])
        if not s.solve(): return None
        mod = set(s.get_model())
    col = [next(c for c in range(4) if lit(v,c) in mod) for v in range(n)]
    assert all(len({col[u] for u in a}) >= min(3,len(a)) for a in adj)
    rows = []
    for i,k in enumerate(x):
        a = G[K[i][k]][1]
        rows.append(tuple(sum({1<<col[mp[i][u]] for u in a[j]}) for j in range(4)))
    return tuple(col[:16]),rows

def normalize(p):
    z = list(dict.fromkeys(p))
    z += [c for c in range(4) if c not in z]
    return P.index(tuple(z.index(c) for c in p)),z

@lru_cache(None)
def options(i,p):
    t,z = normalize(p)
    remap = [sum(1<<z[c] for c in range(4) if m>>c&1) for m in range(16)]
    out = []
    for k in K[i]:
        rows = [tuple(remap[m] for m in r) for r in R[k][t]
                if J[i]==4 or r[J[i]].bit_count() >= min(3,len(G[k][1][J[i]]))]
        out.append(tuple(rows))
    return tuple(out)

# Demands on a tile position: (0,0) unrestricted, (mask,0) require
# those colors, (0,base) require three colors in base union local mask.
@lru_cache(120000)
def support(i,p,dem):
    def ok(row):
        return all((a&m)==a and (not b or (m|b).bit_count()>=3)
                   for m,(a,b) in zip(row,dem))
    return sum(1<<k for k,rows in enumerate(options(i,p)) if any(ok(r) for r in rows))

def box(x,col,rows,rng):
    pp = [tuple(col[v] for v in s) for s in C]
    dem = [[(0,0)]*4 for _ in C]
    def sup(i): return support(i,pp[i],tuple(dem[i]))
    A = [sup(i) for i in range(9)]
    verts = list(range(16)); rng.shuffle(verts)
    for v in verts:
        b = sum({1<<col[u] for u in S[v]})
        if len(I[v])==1 or b.bit_count()>=3: continue
        ways = []
        for i,j in I[v]:
            if (rows[i][j]|b).bit_count()>=3:
                ways.append(((i,j,(0,b)),))
        if b.bit_count()==1:
            for (i,j),(h,l) in combinations(I[v],2):
                for a in range(4):
                    for d in range(4):
                        if (b|1<<a|1<<d).bit_count()!=3: continue
                        if rows[i][j]>>a&1 and rows[h][l]>>d&1:
                            ways.append(((i,j,(1<<a,0)),(h,l,(1<<d,0))))
        assert ways
        best = -1
        for changes in ways:
            ratio = 1.
            for i,j,q in changes:
                dem[i][j]=q
                ratio *= sup(i).bit_count()/A[i].bit_count()
                dem[i][j]=(0,0)
            score=ratio*(1+.00001*rng.random())
            if score>best: best,chosen=score,changes
        for i,j,q in chosen:
            dem[i][j]=q; A[i]=sup(i)
    assert all(m>>v&1 for m,v in zip(A,x))
    return tuple(A)

def symmetries():
    out=[]
    for flip in range(2):
        for rot in range(4):
            def tr(v):
                r,c=divmod(v,4)
                if flip: c=3-c
                for _ in range(rot): r,c=c,3-r
                return 4*r+c
            f=[]
            for i,s in enumerate(C):
                q=[tr(v) for v in s]
                h=next(h for h,t in enumerate(C) if set(t)==set(q))
                perm=[C[h].index(v) for v in q]
                m=[]
                for o,L,b in K[i]:
                    oo=perm[o]%2
                    p=[o]+list(range(4,4+L-1))+[(o+2)%4]
                    t=[oo]+list(range(4,4+L-1))+[(oo+2)%4]
                    faces=[{a,d,side} for a,d in zip(t,t[1:]) for side in ((oo+1)%4,(oo+3)%4)]
                    bb=0
                    for j,(a,d) in enumerate(zip(p,p[1:])):
                        for u,side in enumerate(((o+1)%4,(o+3)%4)):
                            g={perm[v] if v<4 else v for v in (a,d,side)}
                            bb|=((b>>(2*j+u))&1)<<faces.index(g)
                    tar=T[J[h]][oo,L,bb]
                    m.append(next(k for k,key in enumerate(K[h]) if T[J[h]][key]==tar))
                assert sorted(m)==list(range(D[h]))
                f.append((h,m))
            out.append(f)
    return out
SYM=symmetries()
@lru_cache(65536)
def transform(m,perm):
    return sum(1<<a for j,a in enumerate(perm) if m>>j&1)
def orbit(A):
    for f in SYM:
        B=[0]*9
        for i,(h,m) in enumerate(f):
            B[h]=transform(A[i],tuple(m))
        yield tuple(B)

class Cover:
    def __init__(self):
        self.s=Solver(name="cadical195")
        self.v=[]; self.top=0
        self.mem={}; self.seen=set()
        for d in D:
            vs=list(range(self.top+1,self.top+d+1)); self.top+=d
            self.s.add_clause(vs)
            for a,b in combinations(vs,2): self.s.add_clause([-a,-b])
            self.v.append(vs)
    def block(self,A):
        if A in self.seen: return
        self.seen.add(A); cl=[]
        for i,m in enumerate(A):
            if m==ALL[i]: continue
            if (i,m) not in self.mem:
                vs=self.v[i]
                ins=[v for j,v in enumerate(vs) if m>>j&1]
                outs=[v for j,v in enumerate(vs) if not m>>j&1]
                if len(ins)==1: a=ins[0]
                elif len(outs)==1: a=-outs[0]
                else:
                    self.top+=1; a=self.top
                    self.s.add_clause([-a]+ins)
                    self.s.add_clause([a]+outs)
                self.mem[i,m]=a
            cl.append(-self.mem[i,m])
        self.s.add_clause(cl)
    def next(self):
        if not self.s.solve(): return None
        m=set(self.s.get_model())
        return tuple(next(i for i,v in enumerate(vs) if v in m) for vs in self.v)

def run(seconds):
    save=W/"seeds.pkl"
    seeds=pickle.loads(save.read_bytes()) if save.exists() else []
    cv=Cover()
    for A in seeds:
        for B in orbit(A): cv.block(B)
    rng=random.Random(1873+len(seeds))
    t=time.monotonic(); final=False
    while time.monotonic()-t<seconds:
        x=cv.next()
        if x is None:
            final=True; break
        w=witness(x,rng)
        if w is None:
            print("REJECT",x,[K[i][v] for i,v in enumerate(x)],flush=True); break
        A=box(x,*w,rng)
        for B in orbit(A): cv.block(B)
        seeds.append(A)
        if len(seeds) in (1,10,100,1000,5000) or len(seeds)%10000==0:
            print("seed",len(seeds),"support sizes",[a.bit_count() for a in A],
                  "elapsed",round(time.monotonic()-t,2),flush=True)
    save.write_bytes(pickle.dumps(seeds))
    print("seeds",len(seeds),"distinct boxes",len(cv.seen),"exhausted",final,
          "elapsed",round(time.monotonic()-t,2),flush=True)
if __name__=="__main__": run(185)
''')
import runpy
runpy.run_path(str(w/"cover.py"), run_name="__main__")
```
