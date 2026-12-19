```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="two_rail_"))
print("WORK", work, flush=True)
src = r'''
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import random, sqlite3, pathlib, time
from pysat.solvers import Minisat22

C = range(4)
S = [s for s in product(C, repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
idx = {s:i for i,s in enumerate(S)}
actions = [[idx[tuple(g[v] for v in s)] for s in S] for g in permutations(C)]
reps = sorted({min(a[i] for a in actions) for i in range(144)})
lift = [next((k,a) for k,r in enumerate(reps) for a in actions if a[r]==i) for i in range(144)]
stabs = [[a for a in actions if a[r]==r] for r in reps]
def choices(n):
    return [tuple(j for j in range(n) if (j-i)%5 in (1,4)) for i in range(n)]
def allp(n):
    ch = choices(n)
    def gen(w, used):
        if len(w)==n:
            yield tuple(w)
        else:
            for j in ch[len(w)]:
                if not (used>>j)&1:
                    yield from gen(w+[j],used|(1<<j))
    return gen([],0)
@lru_cache(None)
def sampler(n):
    ch = choices(n)
    @lru_cache(None)
    def cnt(m):
        return 1 if m.bit_count()==n else sum(cnt(m|(1<<j)) for j in ch[m.bit_count()] if not (m>>j)&1)
    def sample(rng):
        m=0; w=[]
        for i in range(n):
            t=rng.randrange(cnt(m))
            for j in ch[i]:
                if (m>>j)&1: continue
                q=cnt(m|(1<<j))
                if t<q:
                    w.append(j); m|=1<<j; break
                t-=q
        return tuple(w)
    return cnt(0),sample
def matrix(p):
    n=len(p); t=n+2
    # On each rail the vertices 0 and n+1 are exterior ghosts.
    def lit(v,c): return 4*v+c+1
    edges=[(b+i,b+i+1) for b in (0,t) for i in range(n+1)]
    edges += [(i+1,t+j+1) for i,j in enumerate(p)]
    N=[[] for _ in range(2*t)]
    f=[]
    for v in range(2*t):
        f.append([lit(v,c) for c in C])
        f.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(C,2))
    for u,v in edges:
        N[u].append(v); N[v].append(u)
        f.extend([-lit(u,c),-lit(v,c)] for c in C)
    for ns in N:
        if len(ns)==1: continue
        assert len(ns)==3
        f.extend([-lit(v,c) for v in ns] for c in C)
        f.extend([-lit(v,c) for v,c in zip(ns,cs)] for cs in permutations(C,3))
    def units(vs,s): return [lit(v,c) for v,c in zip(vs,s)]
    outs=[units((n,n+1,t+n,t+n+1),s) for s in S]
    rows=[]
    with Minisat22(bootstrap_with=f) as sol:
        for r,stab in zip(reps,stabs):
            a=units((0,1,t,t+1),S[r]); row=0
            for j in range(144):
                orbit={h[j] for h in stab}
                if j==min(orbit) and sol.solve(assumptions=a+outs[j]):
                    row |= sum(1<<x for x in orbit)
            rows.append(row)
    return tuple(rows)
def diag(M):
    return sum(1<<k for k,r in enumerate(reps) if M[k]>>r&1)
def pack(M): return b''.join(int(x).to_bytes(18,'little') for x in M)
def unpack(b): return tuple(int.from_bytes(b[i:i+18],'little') for i in range(0,len(b),18))
db=sqlite3.connect(pathlib.Path(__file__).with_name('panels.sqlite'))
db.execute('create table if not exists panels (p blob primary key, m blob not null)')
def get(p):
    old=db.execute('select m from panels where p=?',(bytes(p),)).fetchone()
    if old: return unpack(old[0])
    M=matrix(p)
    db.execute('insert into panels values (?,?)',(bytes(p),pack(M)))
    db.commit()
    return M
'''
(work/"rail.py").write_text(src)
sys.path.insert(0,str(work))
from rail import *
print("admissible", {n:sampler(n)[0] for n in (7,8,10,15)}, "seam orbit reps", [S[r] for r in reps], flush=True)
rng=random.Random(410815)
start=time.monotonic()
for n in (7,8,10,15):
    if n<=8:
        ps=list(allp(n))
    else:
        ps=[tuple((i+d)%n for i in range(n)) for d in (1,-1)]
        for sign in (1,-1):
            for _ in range(6):
                layers=[rng.sample(range(n//5),n//5) for r in range(5)]
                ps.append(tuple(5*layers[i%5][i//5]+(i+sign)%5 for i in range(n)))
        ps.extend(sampler(n)[1](rng) for _ in range(12))
        ps=list(dict.fromkeys(ps))
    dist=Counter(); mats=set(); sizes=[]; common=127
    for p in ps:
        M=get(p); mats.add(M); d=diag(M); dist[d]+=1; common &= d
        sizes.append(sum(M[k].bit_count() for k,a in lift))
        if time.monotonic()-start>235: break
    print("n",n,"tabulated",sum(dist.values()),"distinct",len(mats),"diagonal masks",sorted(dist.items()),
          "common",common,"relation sizes",(min(sizes),max(sizes)),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235: break
```
