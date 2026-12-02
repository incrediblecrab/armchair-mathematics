```python
from itertools import combinations
from collections import defaultdict, Counter
import networkx as nx

def connected_cores(n):
    # Number vertices in discovery order while exposing adjacency rows.
    # An edge may lead to any discovered later vertex or to the next new one.
    rem = [3] * n
    edges = []
    def visit(i, hi, lo):
        if i == n:
            yield tuple(edges)
            return
        if i > hi:
            return
        if not rem[i]:
            yield from visit(i+1, hi, i+2)
            return
        for j in range(lo, min(n-1, hi+1)+1):
            if rem[j] == 0:
                continue
            rem[i] -= 1
            rem[j] -= 1
            edges.append((i,j))
            yield from visit(i, max(hi,j), j)
            edges.pop()
            rem[j] += 1
            rem[i] += 1
    eq = nx.algorithms.isomorphism.categorical_edge_match("w", 1)
    reps = defaultdict(list)
    result = []
    for E in visit(0,0,1):
        g = nx.Graph()
        for (u,v), w in Counter(E).items():
            g.add_edge(u,v,w=w)
        key = (len(g.edges), sum(nx.triangles(g).values()),
               tuple(sorted(dict(nx.all_pairs_shortest_path_length(g))[0].values())) if False else
               tuple(sorted(sum(d.values()) for _,d in nx.all_pairs_shortest_path_length(g))))
        if any(nx.is_isomorphic(g,h,edge_match=eq) for h in reps[key]):
            continue
        reps[key].append(g)
        result.append(E)
    return sorted(result)

L = [(u,v) for u in range(3) for v in range(3,6) if (u,v)!=(0,3)] + [(0,6),(6,3)]
caps = {}
for p in range(2):
    caps[p] = []
    for z in range(128):
        c = [(z>>v)&1 for v in range(7)] + [p]
        same = [0]*8
        for u,v in L+[(6,7)]:
            if c[u]==c[v]:
                same[u]+=1
                same[v]+=1
        if max(same[:7])<=1:
            assert c[6]!=p and 2*sum(c[:7])-7==1-2*p
            caps[p].append(c[:7])
    assert len(caps[p])==2

def make_graph(n,E,f):
    edges,starts,N=[],{},n
    for i,(u,v) in enumerate(E):
        if not (f>>i)&1:
            edges.append((u,v))
        else:
            starts[i]=N
            edges.extend([(u,N),(v,N),(N,N+7)])
            edges.extend((N+1+a,N+1+b) for a,b in L)
            N+=8
    return N,edges,starts

def validate(n,E,f,z,mono,owner):
    N,edges,starts=make_graph(n,E,f)
    assert len(set(tuple(sorted(e)) for e in edges))==len(edges)
    c=[(z>>v)&1 for v in range(n)]
    for i,start in starts.items():
        assert start==len(c)
        u,v=E[i]
        p=1-c[u] if mono>>i&1 else c[owner[i]]
        c.extend([p]+caps[p][0])
    deg,same=[0]*N,[0]*N
    for u,v in edges:
        assert u!=v
        deg[u]+=1
        deg[v]+=1
        if c[u]==c[v]:
            same[u]+=1
            same[v]+=1
    assert min(deg)==max(deg)==3 and max(same)<=1
    assert 2*sum(c)-N==2*z.bit_count()-n

def slot_owner(E,ep,mono,hard):
    occ=0
    a=mono&hard
    while a:
        b=a&-a
        e=ep[b.bit_length()-1]
        if occ&e:
            return None
        occ|=e
        a-=b
    owner={}
    def augment(i,seen):
        for v in E[i]:
            if (occ>>v)&1 or v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v],seen):
                owner[v]=i
                return True
        return False
    a=hard&~mono
    while a:
        b=a&-a
        if not augment(b.bit_length()-1,set()):
            return None
        a-=b
    return {i:v for v,i in owner.items()}

def scan(n,E):
    m=len(E)
    full=(1<<(1<<m))-1
    zero=[full//((1<<(1<<i))+1) for i in range(m)]
    one=[full^a for a in zero]
    legal=full
    for i,j in combinations(range(m),2):
        if E[i]==E[j]:
            legal &= one[i]|one[j]
    ep=[(1<<u)|(1<<v) for u,v in E]
    yes=[]
    for d in (0,2):
        C=[]
        for B in combinations(range(n),(n+d)//2):
            if d==0 and 0 not in B:
                continue
            z=sum(1<<v for v in B)
            mono=sum(1<<i for i,(u,v) in enumerate(E) if not (((z>>u)^(z>>v))&1))
            C.append((z,mono))
        todo=legal
        ok=0
        while todo:
            b=todo&-todo
            f=b.bit_length()-1
            for z,mono in C:
                hard=f^mono
                owner=slot_owner(E,ep,mono,hard)
                if owner is None:
                    continue
                validate(n,E,f,z,mono,owner)
                for i in range(m):
                    bit=1<<i
                    if not hard&bit:
                        o=slot_owner(E,ep,mono,hard|bit)
                        if o is not None:
                            hard|=bit
                            owner=o
                cube=todo
                for i in range(m):
                    if not (hard>>i)&1:
                        cube &= one[i] if (mono>>i)&1 else zero[i]
                assert cube&b
                ok|=cube
                todo^=cube
                break
            else:
                todo^=b
        yes.append(ok)
    A,B=yes
    neither=legal&~(A|B)
    if neither:
        f=(neither&-neither).bit_length()-1
        N,edges,_=make_graph(n,E,f)
        print("SURVIVOR: H,F,N,expanded edges",E,f,N,edges,flush=True)
    return tuple(x.bit_count() for x in (legal,A&~B,B&~A,A&B,neither))

small=[len(connected_cores(n)) for n in (2,4,6)]
assert small==[1,2,6],small
cores8=connected_cores(8)
print("order-8 isomorphism classes",len(cores8),flush=True)
total=[0]*5
for run,E in enumerate(cores8[:20],10):
    row=scan(8,E)
    total=[a+b for a,b in zip(total,row)]
    print(run," ".join(str(u)+str(v) for u,v in E),row,flush=True)
print("order-8 tested totals [legal, only zero, only magnitude two, both, neither]",total)
```
