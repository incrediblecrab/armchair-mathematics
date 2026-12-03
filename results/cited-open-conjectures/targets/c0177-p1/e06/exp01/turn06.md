```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter, deque
from functools import lru_cache
from random import Random
from pysat.solvers import Solver

# Promote a triple-shared triangle to the pair-template of turn 4:
# designate one anchor as facing its D port. No two designated anchors
# may be adjacent on a core, and the core C must not be a designated anchor.
A,B,C,D=range(4)
lim=(1,1,2,3)

def edge(g,i,j):
    assert i!=j and j not in g[i]
    g[i].add(j); g[j].add(i)

def near(g):
    out=[]
    for i in range(len(g)):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        out.extend((i,j,d) for j,d in ds.items() if j>i)
    return out

def module(g,typ,U):
    p=len(g); k=4 if typ=='X' else 3
    g.extend(set() for _ in range(k))
    for a,b in ([(0,2),(0,3),(1,2),(1,3),(2,3)] if typ=='X'
                else [(0,1),(1,2),(2,0)]):
        edge(g,p+a,p+b)
    for h,u in enumerate(U): edge(g,u,p+h)

def valid(s,pairs):
    return all(s[i]!=s[j] or d>lim[s[i]] for i,j,d in pairs)

states=((A,0),(B,0),(A,1),(B,1),(C,0))
tab={}; stats=Counter()
for t,h in [('S',1),('T',2),('X',2),('Y',3)]:
    for inp in product(states,repeat=h):
        if t=='Y' and inp[2][0]==C: continue
        g=[set() for _ in inp]; s=[a for a,m in inp]
        for j,(a,m) in enumerate(inp):
            if m:
                g.append(set()); edge(g,j,len(g)-1); s.append(C)
        module(g,t,range(h)); pairs=near(g)
        choices=((A,B,C),(A,B,C),(D,))+(((A,B),) if t=='X' else ())
        ext=next((x for x in product(*choices) if valid(s+list(x),pairs)),None)
        bad=(h>=2 and inp[0][1] and inp[1][1] and
             ((inp[0][0]==inp[1][0])==(t!='X')))
        assert (ext is None)==bool(bad),(t,inp,ext)
        tab[t,inp]=ext; stats[t,ext is not None]+=1
print("exact local table including designated D ports",sorted(stats.items()),flush=True)

def construct(rows,blocks,ports):
    n=sum(map(len,rows)); g=[set() for _ in range(n)]
    assert sorted(u for row in rows for u in row)==list(range(n))
    assert sorted(u for t,U in blocks for u in U)==list(range(n))
    assert all(len(set(U)&set(row))<=1 for t,U in blocks for row in rows)
    designated=set(ports)
    par=list(range(n)); forest=[[] for _ in range(n)]
    def root(u):
        while par[u]!=u:
            par[u]=par[par[u]]; u=par[u]
        return u
    def join(u,v,d):
        a,b=root(u),root(v); assert a!=b
        par[a]=b; forest[u].append((v,d)); forest[v].append((u,d))
    bs=[]
    for t,U in blocks:
        if t=='Y':
            P=designated.intersection(U); assert len(P)==1
            U=tuple(v for v in U if v not in P)+(P.pop(),)
        else: assert designated.isdisjoint(U)
        bs.append((t,U))
        if len(U)>=2: join(U[0],U[1],int(t!='X'))
    chosen=[]
    for row in rows:
        k=len(row); assert k>=3 and k%2
        for i,u in enumerate(row):
            edge(g,u,row[i-1])
            assert u not in designated or row[i-1] not in designated
        # At most floor(k/2) forbidden neighbour pairs from path endpoints,
        # and at most floor(k/2) excluded C locations from designated ports.
        i=next(i for i,u in enumerate(row) if u not in designated
               and root(row[i-1])!=root(row[(i+1)%k]))
        chosen.append(i); join(row[i-1],row[(i+1)%k],1)
    sign={}
    for i in range(n):
        if i in sign: continue
        sign[i]=0; q=[i]
        while q:
            u=q.pop()
            for v,d in forest[u]:
                if v in sign: assert sign[v]==sign[u]^d
                else: sign[v]=sign[u]^d; q.append(v)
    s=[None]*n; marked=set()
    for row,i in zip(rows,chosen):
        k=len(row); s[row[i]]=C
        for j in range(1,k):
            s[row[(i+j)%k]]=sign[row[(i+1)%k]]^((j-1)%2)
        assert s[row[i-1]]==sign[row[i-1]]
        marked.update((row[i-1],row[(i+1)%k]))
    for t,U in bs:
        ext=tab[t,tuple((s[u],int(u in marked)) for u in U)]
        assert ext is not None
        module(g,t,U); s.extend(ext)
    assert max(map(len,g))<=3 and valid(s,near(g))
    return ''.join('ABCD'[x] for x in s)

def canon(c):
    j=c.index(min(c)); p=tuple(c[j:]+c[:j])
    return min(p,(p[0],)+p[:0:-1])

def layouts(n):
    a=tuple(range(n))
    cyc=[(0,)+p for p in permutations(range(1,n)) if p[0]<p[-1]]
    seen=set()
    for b,c in combinations_with_replacement(cyc,2):
        if (b,c) in seen: continue
        rows=(a,b,c)
        for t,ref in enumerate(rows):
            u,v=[rows[j] for j in range(3) if j!=t]
            for s in (-1,1):
                for h in range(n):
                    f={x:(s*i+h)%n for i,x in enumerate(ref)}
                    seen.add(tuple(sorted((canon(tuple(f[x] for x in u)),
                                           canon(tuple(f[x] for x in v))))))
        yield rows

for n in (3,5,7):
    blocks=[('Y',(j,n+j,2*n+j)) for j in range(n)]
    hist=Counter(); worst=None
    for ords in layouts(n):
        rows=[tuple(r*n+j for j in row) for r,row in enumerate(ords)]
        # For each possible subset assigned to each of the first two rows,
        # the remaining columns are forced to choose the third row.
        full=(1<<n)-1; ind=[]
        for row in ords:
            es=[(1<<j)|(1<<row[i-1]) for i,j in enumerate(row)]
            ind.append([m for m in range(1<<n) if all(m&e!=e for e in es)])
        last=set(ind[2]); total=0; pick=None
        for a in ind[0]:
            for b in ind[1]:
                if a&b: continue
                c=full^a^b
                if c in last:
                    total+=1
                    if pick is None: pick=(a,b,c)
        assert pick
        ports=[r*n+j for r,m in enumerate(pick) for j in range(n) if m>>j&1]
        w=construct(rows,blocks,ports)
        hist[total]+=1
        if worst is None or total<worst[0]: worst=(total,ords,ports,w)
    print("triple-only",n,"layouts",sum(hist.values()),"independent port transversal counts range",
          min(hist),max(hist),"number attaining min",hist[min(hist)],"min example",worst,flush=True)

# Meshulam's edge-deletion/explosion lower bound for an independent
# transversal. Test its component recurrence exactly. For a path choose
# an endpoint edge: deleting leaves an isolated vertex, exploding removes
# at most three. For a cycle deletion yields a path; explosion removes
# four vertices (three on a triangle).
inf=float('inf')
@lru_cache(None)
def path(n):
    if n==0: return 0
    if n==1: return inf
    return 1+path(max(n-3,0))
def cyc(n): return min(path(n),1+path(max(n-4,0)))
for n in range(1,151):
    assert path(n)*3>=n
    if n>=3: assert cyc(n)*3>=n-int(n%3==1)
print("cycle edge-game bounds for odd n=3..21",
      [(n,cyc(n)) for n in range(3,22,2)],flush=True)

# Dense cubic mixtures with many C7 and C13 rows, the adverse cycle lengths
# for the ordinary edge-game Hall bound. Each row bundle has three rows.
# Rewire columns across bundles preserving all row degrees and ensuring
# three distinct rows at a triple. Then optionally split triples into a
# diamond/triangle pair plus a singleton.
rng=Random(261033803)
for lengths in [(7,)*6,(7,)*12,(7,13,7,13,7,13),(3,5,7,9,11,13,15,17,19)]:
    hist=Counter(); firstfailure=None
    for trial in range(120):
        # Initially build triples on greedily chosen highest residual degrees.
        rows=[]; base=0; rowid=[]
        for i,k in enumerate(lengths):
            rows.append(tuple(range(base,base+k))); rowid += [i]*k; base+=k
        pool=[rng.sample(row,len(row)) for row in rows]; cols=[]
        while any(pool):
            ix=sorted(range(len(rows)),key=lambda i:(len(pool[i]),rng.random()),reverse=True)[:3]
            assert all(pool[i] for i in ix)
            cols.append([pool[i].pop() for i in ix])
        for z in range(12*len(cols)):
            a,b=rng.sample(cols,2); i=rng.randrange(3); j=rng.randrange(3)
            if (all(rowid[a[i]]!=rowid[v] for h,v in enumerate(b) if h!=j)
                and all(rowid[b[j]]!=rowid[v] for h,v in enumerate(a) if h!=i)):
                a[i],b[j]=b[j],a[i]
        blocks=[]
        for U in cols:
            if trial%3 and rng.randrange(5)==0:
                blocks.extend([(rng.choice(('T','X')),tuple(U[:2])),('S',(U[2],))])
            else: blocks.append(('Y',tuple(U)))
        clauses=[[u+1 for u in U] for t,U in blocks if t=='Y']
        clauses.extend([-u-1,-row[i-1]-1] for row in rows for i,u in enumerate(row))
        with Solver(name='g4',bootstrap_with=clauses) as H:
            ok=H.solve()
            if ok:
                M=set(H.get_model())
                ports=[next(u for u in U if u+1 in M) for t,U in blocks if t=='Y']
                construct(rows,blocks,ports)
        hist[ok]+=1
        if not ok and firstfailure is None: firstfailure=(rows,blocks)
    print("mixed port-template",lengths,sorted(hist.items()),"first failure",firstfailure,flush=True)
```
