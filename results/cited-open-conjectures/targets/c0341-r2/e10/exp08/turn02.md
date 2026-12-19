```python
from itertools import permutations, product
from collections import Counter, deque
from functools import lru_cache

# Rebuild A(2,3) and independently check the disk decomposition.
def edge(a,b):
    return tuple(sorted((a,b)))
A = {edge(i,(i+1)%22) for i in range(22)}
for i in range(1,4):
    for x in (-i,1-i):
        A.add(edge(x%22,(x+5*i+1)%22))
A.remove(edge(20,9))
rim = [19,20,21,5,6,7,8,9,10,11,12,13]
def path_edges(p):
    return {edge(a,b) for a,b in zip(p,p[1:])}
assert A == (path_edges(rim+rim[:1]) | {edge(21,10)} |
             path_edges([21,0,6]) | path_edges([13,14,20]) |
             path_edges([0,1,2,3,4,5]) | path_edges([14,15,16,17,18,19]))
# Away from the two five-edge paths, fold 0 onto 5 and 14 onto 19.
# No cycle of length <=5 uses a five-edge path, since its ends are distinct.
# In a target with a closed five-walk at each vertex, both paths extend.
# Thus the sole additional coloring constraint is the rim diameter.

E = [edge(v,v^(1<<i)) for v in range(8) for i in range(3) if not v&(1<<i)]
S = set()
where = {}
for i,(u,v) in enumerate(E):
    p = [u,8+2*i,9+2*i,v]
    where[u,v],where[v,u] = p,p[::-1]
    S |= path_edges(p)
faces = []
for i in range(3):
    a,b = [1<<j for j in range(3) if j!=i]
    for v in (0,1<<i):
        c = [v,v^a,v^a^b,v^b,v]
        faces.append(sum((where[u,w][:-1] for u,w in zip(c,c[1:])),[]))
D = [[edge(f[i],f[i+6]) for i in range(6)] for f in faces]
lookup = {e:(f,j) for f,d in enumerate(D) for j,e in enumerate(d)}
assert len(lookup)==36 and not S.intersection(lookup)

actions = []
for perm in permutations(range(3)):
    for flip in range(8):
        g = [flip^sum(((v>>i)&1)<<perm[i] for i in range(3)) for v in range(8)]
        for u,v in E:
            g.extend(where[g[u],g[v]][1:3])
        actions.append([[lookup[edge(g[a],g[b])] for a,b in d] for d in D])
def orbit(x):
    ans = set()
    for act in actions:
        y = [None]*6
        for f,j in enumerate(x):
            h,t = act[f][j]
            y[h] = t
        ans.add(tuple(y))
    return ans

def oddg(adj):
    best = 100
    for v in range(len(adj)):
        dist = [-1]*(2*len(adj))
        dist[2*v] = 0
        Q = deque([2*v])
        while Q:
            x = Q.popleft()
            if dist[x]+1>=best: continue
            for z in adj[x//2]:
                y = 2*z+1-(x&1)
                if dist[y]<0:
                    dist[y]=dist[x]+1
                    if y==2*v+1: best=dist[y]
                    else: Q.append(y)
    return best

def target(colors,adjacent):
    nb = [sum(1<<j for j,b in enumerate(colors) if adjacent(a,b)) for a in colors]
    @lru_cache(None)
    def reach(m):
        return 0 if not m else nb[(m&-m).bit_length()-1] | reach(m&(m-1))
    # Verify a closed walk of length five is available for each folded path.
    for i in range(len(nb)):
        m = 1<<i
        for _ in range(5): m=reach(m)
        assert m&(1<<i)
    return nb,reach
C5 = target(list(range(5)),lambda a,b:(a-b)%5 in (1,4))
P = target([i for i in range(32) if i.bit_count()==2],lambda a,b:not(a&b))

def hom(adj,T):
    nb,reach = T
    dom = [(1<<len(nb))-1]*len(adj)
    # Both targets are arc-transitive.
    u,v = 0,adj[0][0]
    dom[u],dom[v] = 1, nb[0]&-nb[0]
    def dfs(d,Q):
        while Q:
            x=Q.pop()
            allow=reach(d[x])
            for z in adj[x]:
                t=d[z]&allow
                if not t: return None
                if t!=d[z]:
                    d[z]=t
                    Q.append(z)
        x=min((i for i,m in enumerate(d) if m&(m-1)),
              key=lambda i:(d[i].bit_count(),-len(adj[i])),default=-1)
        if x<0: return [m.bit_length()-1 for m in d]
        m=d[x]
        while m:
            t=m&-m
            d1=d[:]; d1[x]=t
            sol=dfs(d1,[x])
            if sol is not None: return sol
            m-=t
        return None
    sol=dfs(dom,[u,v])
    if sol is not None:
        assert all(nb[sol[u]]&(1<<sol[v]) for u in range(len(adj)) for v in adj[u])
    return sol is not None

seen=set()
classes=Counter()
instances=Counter()
examples={}
for x in product(range(6),repeat=6):
    if x in seen: continue
    o=orbit(x)
    assert seen.isdisjoint(o)
    seen.update(o)
    edges=S|{D[i][j] for i,j in enumerate(x)}
    assert len(edges)==42
    adj=[[] for _ in range(32)]
    for a,b in sorted(edges):
        adj[a].append(b); adj[b].append(a)
    og=oddg(adj)
    kind=("reject" if og<7 else "C5" if hom(adj,C5)
          else "Petersen" if hom(adj,P) else "needs fractional LP")
    key=(og,kind)
    classes[key]+=1; instances[key]+=len(o)
    examples.setdefault(key,x)
assert len(seen)==6**6
print("k=2 diameter assemblies: (reduced odd girth, target), orbits, labeled, first")
for key in sorted(classes):
    print(key,classes[key],instances[key],examples[key])
print("The full disk has a 7-cycle through its five-edge path; its odd girth is min(reduced odd girth,7).")
```
