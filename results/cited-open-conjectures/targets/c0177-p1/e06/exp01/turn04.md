```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, deque
from random import Random

# Try to eliminate an infinite overlap family, not just small cycle lengths.
# Core vertices are partitioned into singleton and paired attachments.
# Pair type T shares one triangle; pair type X shares a diamond's centre edge.
# Template: one C per odd core, D on a non-port of every satellite module.
# A low anchor is "marked" exactly when it neighbours the core C.
A,B,C,D = range(4)
limits = (1,1,2,3)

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

def valid(pairs,colors):
    return all(colors[i]!=colors[j] or d>limits[colors[i]] for i,j,d in pairs)

def add(g,i,j):
    assert i!=j and j not in g[i]
    g[i].add(j); g[j].add(i)

def module(g,anchors,typ):
    n=len(g); k=4 if typ=='X' else 3
    g.extend(set() for _ in range(k))
    edges=((0,2),(0,3),(1,2),(1,3),(2,3)) if typ=='X' else ((0,1),(1,2),(2,0))
    for a,b in edges: add(g,n+a,n+b)
    for t,u in enumerate(anchors): add(g,u,n+t)
    return tuple(range(n,n+k))

# Local proxy adds a C neighbour for each marked anchor. Internal C's of
# different modules are always at distance >=3, internal D's >=5:
# they exit via distinct anchors, and D is never on an attachment port.
states=((A,False),(B,False),(A,True),(B,True),(C,False))
table={}; counts=Counter()
for typ in ('S','T','X'):
    h=1 if typ=='S' else 2
    for inp in product(states,repeat=h):
        g=[set() for _ in inp]; cols=[a for a,m in inp]
        for j,(a,m) in enumerate(inp):
            if m:
                g.append(set()); add(g,j,len(g)-1); cols.append(C)
        vs=module(g,range(h),typ); pairs=near(g)
        # Fix D at internal index 2; restrict the other diamond centre to low.
        choices=([A,B,C],[A,B,C],[D])+(([A,B],) if typ=='X' else ())
        ok=next((x for x in product(*choices) if valid(pairs,cols+list(x))),None)
        table[typ,inp]=ok
        bad=(h==2 and all(m for a,m in inp)
             and ((inp[0][0]==inp[1][0]) == (typ=='T')))
        assert (ok is None)==bad, (typ,inp,ok)
        counts[typ,ok is not None]+=1
print("exact local table sizes (type,extendible)",sorted(counts.items()),flush=True)
print("entire forbidden table",[(t,i) for (t,i),v in table.items() if v is None],flush=True)

# Choose the single C in each row. Begin with all paired-attachment edges.
# For each row add ONE edge joining the two neighbours of its chosen C.
# Keep this graph a forest of paths. Before processing a row its vertices
# have degree <=1, hence pairs already connected form a partial matching.
# The possible neighbour pairs of an odd cycle form another odd cycle;
# no matching contains all of them. Thus the greedy step works at ANY size.
@lru_cache(None)
def path_match_hist(rest, n):
    if not rest: return Counter({0:1})
    i,*tail=rest; result=path_match_hist(tuple(tail),n).copy()
    for j in tail:
        delta=int((j-i)%n in (2,n-2))
        for k,m in path_match_hist(tuple(v for v in tail if v!=j),n).items():
            result[k+delta]+=m
    return result

for n in (3,5,7,9,11,13,15):
    h=path_match_hist(tuple(range(n)),n)
    assert max(h)==n//2
    print("row",n,"endpoint partial matchings",sum(h.values()),
          "minimum cycle-breaking choices",n-max(h),flush=True)

def construct(rows,blocks):
    N=sum(map(len,rows))
    assert sorted(u for row in rows for u in row)==list(range(N))
    assert sorted(u for t,vs in blocks for u in vs)==list(range(N))
    g=[set() for _ in range(N)]
    forest=[[] for _ in range(N)]
    par=list(range(N))
    def root(i):
        while i!=par[i]:
            par[i]=par[par[i]]; i=par[i]
        return i
    def join(u,v,sign):
        a,b=root(u),root(v); assert a!=b
        par[a]=b; forest[u].append((v,sign)); forest[v].append((u,sign))
    for t,vs in blocks:
        if len(vs)==2: join(*vs,int(t=='T'))
    chosen=[]
    for row in rows:
        n=len(row); assert n>=3 and n%2==1
        for i,u in enumerate(row): add(g,u,row[i-1])
        i=next(i for i in range(n) if root(row[i-1])!=root(row[(i+1)%n]))
        chosen.append(i); join(row[i-1],row[(i+1)%n],1)
    # Satisfy all forest parities; only the marked vertices' signs will
    # actually be used. Matching edges impose equality for X, inequality for T.
    sign={}
    for i in range(N):
        if i in sign: continue
        sign[i]=0; q=[i]
        while q:
            u=q.pop()
            for v,d in forest[u]:
                if v in sign: assert sign[v]==sign[u]^d
                else: sign[v]=sign[u]^d; q.append(v)
    colors=[None]*N; marked=set()
    for row,i in zip(rows,chosen):
        n=len(row); colors[row[i]]=C
        first=sign[row[(i+1)%n]]
        for k in range(1,n): colors[row[(i+k)%n]]=first^((k-1)%2)
        assert colors[row[i-1]]==sign[row[i-1]]
        marked.update([row[i-1],row[(i+1)%n]])
    for t,vs in blocks:
        ext=table[t,tuple((colors[u],u in marked) for u in vs)]
        assert ext is not None
        module(g,vs,t); colors.extend(ext)
    assert max(map(len,g))<=3 and valid(near(g),colors)
    return ''.join('ABCD'[c] for c in colors)

# Exact cross-check: all labelled partial matchings for two triangular rows
# and for rows of lengths 3 and 5, allowing same-row matches as a stress test.
def blocklists(rest):
    if not rest:
        yield (); return
    a,*tail=rest
    for seq in blocklists(tail): yield (('S',(a,)),)+seq
    for b in tail:
        for seq in blocklists([i for i in tail if i!=b]):
            for typ in ('T','X'): yield ((typ,(a,b)),)+seq

for n in (3,5):
    rows=[tuple(range(3)),tuple(range(3,3+n))]
    k=0
    for seq in blocklists(list(range(3+n))):
        if not any(len(vs)==2 and vs[0]<3<=vs[1] for t,vs in seq): continue
        construct(rows,seq); k+=1
    print("full-distance witnesses, connected labelled mixed pair/single layouts",(3,n),k,flush=True)

# Rebuild the hardest all-diamond pentagon pairing from turn 1.
rows=[tuple(range(5)),tuple(range(5,10))]
blocks=[('X',(i,5+(2*i)%5)) for i in range(5)]
print("double pentagon all diamonds",blocks,"template witness",construct(rows,blocks),flush=True)

rng=Random(261033803)
for lengths in [(5,)*6,(3,5,7,9,11),(15,)*7,(31,33,35,37)]:
    rows=[]; base=0
    for n in lengths:
        rows.append(tuple(range(base,base+n))); base+=n
    for trial in range(80):
        perm=list(range(base)); rng.shuffle(perm); blocks=[]
        while perm:
            a=perm.pop()
            if perm and rng.randrange(8):
                blocks.append((rng.choice(('T','X')),(a,perm.pop())))
            else: blocks.append(('S',(a,)))
        construct(rows,blocks)
    print("larger distance-checked layouts",lengths,80,flush=True)
```
