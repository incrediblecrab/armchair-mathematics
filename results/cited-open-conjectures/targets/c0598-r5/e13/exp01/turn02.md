```python
import os, pickle, tempfile, time
from collections import Counter

source = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import defaultdict

def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x ^= b

def mask(it):
    return sum(1<<i for i in it)

E=list(combinations(range(6),2))
F=list(combinations(range(4),2))
def graph(a,b,w):
    g=[0]*12
    def add(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for i in range(2):
        for j in range(2,6):
            add(i,j)
    if a: add(0,1)
    for h in bits(b):
        i,j=F[h]; add(i+2,j+2)
    for i in range(6): add(i,i+6)
    for h in bits(w):
        i,j=E[h]; add(i+6,j+6)
    return g

def extend(g,m):
    n=len(g)
    return [v | (((m>>i)&1)<<n) for i,v in enumerate(g)]+[m]

@lru_cache(None)
def univ(n):
    return (1<<(1<<n))-1

@lru_cache(None)
def col(n,i):
    d=1<<i
    return (((1<<d)-1)<<d)*(univ(n)//((1<<(2*d))-1))

@lru_cache(40000)
def cube(n,s,x):
    z=univ(n)
    for i in bits(s):
        if x>>i&1: z &= col(n,i)
        else: z &= ~col(n,i)
    return z

@lru_cache(None)
def subs(n,k):
    out=[]
    local=list(combinations(range(k),2))
    for u in combinations(range(n),k):
        lift=[mask(u[i] for i in bits(x)) for x in range(1<<k)]
        pairs=[(u[i],1<<u[j]) for i,j in local]
        out.append((pairs,lift))
    return out

def pattern(g,pairs):
    return sum(1<<j for j,(v,b) in enumerate(pairs) if g[v]&b)

bad4=defaultdict(lambda:defaultdict(set))
bad5=defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(e)) for e in zip(p,p[1:])}
    h=mask(i for i,e in enumerate(combinations(range(5),2)) if e in ed)
    bad5[h].add(mask(i for i in range(5) if (i,5) in ed))
    if (4,5) in ed:
        h=mask(i for i,e in enumerate(F) if e in ed)
        x=mask(i for i in range(4) if (i,4) in ed)
        y=mask(i for i in range(4) if (i,5) in ed)
        bad4[h][x].add(y)

def legal(g):
    n=len(g)
    z=univ(n)^cube(n,63,0)
    for pairs,lift in subs(n,5):
        for u in bad5.get(pattern(g,pairs),()):
            z &= ~cube(n,lift[-1],lift[u])
    return z

@lru_cache(None)
def matches(k,s,x):
    return tuple(v for v in range(1<<k) if v&s==x)

def space(g,z):
    n=len(g); k=n//2; low=(1<<k)-1
    full=mask(range(n)) | (z<<n)
    adj=[(m | (1<<i)) | ((z & col(n,i))<<n) for i,m in enumerate(g)]
    adj += [0]*(1<<n)
    # For two adjacent new vertices X,Y all possible new obstructions
    # involving both are exactly the induced paths on X,Y and four old vertices.
    bylow=[{} for _ in range(1<<k)]
    for pairs,lift in subs(n,4):
        s=lift[-1]; lo=s&low; hi=s>>k
        for x,ys in bad4.get(pattern(g,pairs),{}).items():
            v=lift[x]; bad=0
            for y in ys: bad |= cube(n,s,lift[y])
            bad &= z
            if not bad: continue
            key=hi,v>>k
            for q in matches(k,lo,v&low):
                d=bylow[q]; d[key]=d.get(key,0)|bad
    for q,d in enumerate(bylow):
        bad=[0]*(1<<(n-k))
        for (s,v),forbid in d.items():
            for h in matches(n-k,s,v): bad[h] |= forbid
        for h,forbid in enumerate(bad):
            m=(h<<k)|q
            if z>>m&1:
                assert not (forbid>>m&1) # adjacent true twins never create an induced P6
                adj[n+m]=m | ((z & ~forbid)<<n)
    return full,adj

def neighborhood(adj,full):
    @lru_cache(None)
    def N(t):
        y=0
        for v in bits(t):
            y |= adj[v]
            if y==full: break
        return y
    return N

def positions(g,z):
    n=len(g); vg=(1<<n)-1
    cops=list(combinations_with_replacement(range(n),3))
    closed=[m | (1<<i) for i,m in enumerate(g)]
    t0=[]
    for i,j,k in cops:
        s=(1<<i)|(1<<j)|(1<<k)
        cover=closed[i]|closed[j]|closed[k]
        t0.append((vg & ~cover) | ((z & cube(n,s,0))<<n))
    return cops,t0

def moves(g,cops):
    near=[list(bits(m | (1<<i))) for i,m in enumerate(g)]
    idx={p:j for j,p in enumerate(cops)}
    return [tuple(sorted({idx[tuple(sorted((u,v,w)))]
                          for u,v,w in product(near[i],near[j],near[k])}))
            for i,j,k in cops]

def analyze(g,z):
    full,adj=space(g,z)
    N=neighborhood(adj,full)
    cops,t=positions(g,z)
    idx={p:j for j,p in enumerate(cops)}
    ci=[idx[0,1,i] for i in range(2,6)]
    di=[idx[a,i,j] for a in range(2) for i,j in combinations(range(2,6),2)]
    # First screen is necessary only: replies here need not coexist yet.
    reverse=full
    for c in ci: reverse &= N(t[c])
    forward=full
    for d in di: forward &= N(t[d]&reverse)
    root2=[t[c]&forward for c in ci]
    if any(not r for r in root2):
        return root2,('switch',cops[ci[root2.index(0)]],2),None
    nxt=moves(g,cops)
    depth=0
    while True:
        if 0 in t:
            return root2,('named',cops[t.index(0)],depth),None
        reach=[N(s) for s in t]
        out=[]
        for j,s in enumerate(t):
            for d in nxt[j]:
                s &= reach[d]
                if not s: break
            out.append(s)
        if out==t:
            return root2,('fixed',None,depth),[t[c] for c in ci]
        t=out; depth+=1
'''

prior='/tmp/biclique24-705ygs5p.pickle'
with open(prior,'rb') as f: rows,seed_paths=pickle.load(f)
work=tempfile.mkdtemp(prefix='b24-switch-')
module=os.path.join(work,'engine.py')
with open(module,'w') as f: f.write(source)
exec(compile(source,module,'exec'))
print("work",work,flush=True)
todo=[r for r in rows if r[5]=='open']
counts=Counter()
results={}
start=time.monotonic()
for ix,(a,b,w,o,z,_,_) in enumerate(todo):
    g=graph(a,b,w)
    if ix==0:
        assert legal(g)==z
        # Independent direct check of two-type compatibility at spread-out indices.
        full,ad=space(g,z); zz=list(bits(z))
        for x in zz[::max(1,len(zz)//11)]:
            zy=legal(extend(g,x))
            for y in zz[::max(1,len(zz)//83)]:
                assert bool(ad[12+x]>>(12+y)&1)==bool(zy>>(y+4096)&1)
    r2,why,fixed=analyze(g,z)
    results[a,b,w]=(r2,why,fixed)
    counts[why[0]]+=1
    if (ix+1)%40==0: print("processed",ix+1,dict(counts),flush=True)
    if time.monotonic()-start>252: break
dest=os.path.join(work,'screen.pickle')
with open(dest,'wb') as f: pickle.dump(results,f,protocol=5)
print("processed/total",len(results),len(todo),"seconds",round(time.monotonic()-start,1))
print("outcomes/round",dict(Counter((v[1][0],v[1][2]) for v in results.values())))
print("nonempty four roots after two switches",sum(all(v[0]) for v in results.values()))
print("named fixed by shore",dict(Counter(k[:2] for k,v in results.items() if v[2] is not None)))
for label in ('switch','named','fixed'):
    print(label,"example",next(((k,v[1],[x.bit_count() for x in v[0]],
        None if v[2] is None else [x.bit_count() for x in v[2]])
        for k,v in results.items() if v[1][0]==label),None))
```
