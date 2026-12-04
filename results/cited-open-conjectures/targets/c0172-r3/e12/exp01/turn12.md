```python
from itertools import product, combinations
from collections import Counter
from random import Random
from pysat.solvers import Solver

# Independent check on actual disks: no transfer states or inferred supplies.
# W steps cross weak-dual edges; B steps cross cut vertices via bridges or triangles.
def core(kind, word, branch):
    walk = [0, 1, 2, 3]
    links = [tuple(walk)]
    tri = []
    n = 4
    if kind == "W":
        x, y = 2, 3
        for b in word:
            z = n; n += 1
            q = walk.index(x) + 1
            assert walk[q % len(walk)] == y
            walk[q:q] = [z]
            tri.append((x, z, y))
            if b: x = z
            else: y = z
        q = walk.index(x) + 1
        walk[q:q] = [n, n+1]
        links.append((x, n, n+1, y)); n += 2
    else:
        x = 2
        for b in word:
            q = walk.index(x) + 1
            if b:
                walk[q:q] = [n, n+1, x]
                tri.append((x, n, n+1))
                x = n+1; n += 2
            else:
                walk[q:q] = [n, x]
                x = n; n += 1
        q = walk.index(x) + 1
        walk[q:q] = [n, n+1, n+2, x]
        links.append((x, n, n+1, n+2)); n += 3
    if branch:
        # A triangle pendant at 0, with a further bridge at its second corner.
        q = walk.index(0)+1
        walk[q:q] = [n, n+1, n+2, n+1, 0]
        tri.append((0,n,n+1)); n += 3
    hubs = (n,n+1)
    for h,cycle in zip(hubs,links):
        for i,v in enumerate(cycle):
            tri.append((h,v,cycle[(i+1)%len(cycle)]))
    return walk, tri, hubs

def disk(walk, tri, hubs, runs):
    tri = tri.copy()
    rim0 = hubs[1]+1
    m = sum(runs)
    if m < 4: return
    N = rim0+m
    r = 0
    for j,u in enumerate(walk):
        for _ in range(runs[j]):
            z=(r+1)%m
            tri.append((u,rim0+r,rim0+z)); r=z
        tri.append((u,walk[(j+1)%len(walk)],rim0+r))
    assert r == 0
    faces = {tuple(sorted(T)) for T in tri}
    if len(faces)!=len(tri): return
    incidence=Counter(e for T in faces for e in combinations(T,2))
    bd={tuple(sorted((rim0+i,rim0+(i+1)%m))) for i in range(m)}
    if any(v != (1 if e in bd else 2) for e,v in incidence.items()): return
    if set(e for e in incidence if min(e)>=rim0)!=bd: return
    if N-len(incidence)+len(faces)!=1: return
    adj=[set() for _ in range(N)]
    for x,y in incidence: adj[x].add(y); adj[y].add(x)
    # Reject all nonfacial triangles, pinched vertex links and wrong hidden sets.
    if sum(len(adj[x]&adj[y]) for x,y in incidence)!=3*len(faces): return
    vlinks=[{} for _ in adj]
    for T in faces:
        for i,u in enumerate(T):
            a,b=T[(i+1)%3],T[(i+2)%3]
            vlinks[u].setdefault(a,set()).add(b); vlinks[u].setdefault(b,set()).add(a)
    for u,L in enumerate(vlinks):
        if not L: return
        stack=[next(iter(L))]; seen=set(stack)
        while stack:
            for v in L[stack.pop()]-seen: seen.add(v); stack.append(v)
        if seen!=adj[u]: return
        degs=Counter(map(len,L.values()))
        if degs[1]!=(2 if u>=rim0 else 0) or degs[1]+degs[2]!=len(L): return
    hidden=[i for i in range(rim0) if not any(j>=rim0 for j in adj[i])]
    assert hidden==list(hubs) and hubs[1] not in adj[hubs[0]]
    return adj

def audit(adj,hubs):
    def lit(u,c): return 4*u+c+1
    with Solver(name="g4") as s:
        for u,A in enumerate(adj):
            s.add_clause([lit(u,c) for c in range(4)])
            for c,d in combinations(range(4),2):
                s.add_clause([-lit(u,c),-lit(u,d)])
            # Not all neighbor colors lie in ANY set of demand-1 colors.
            k=min(3,len(A))
            if k:
                for P in combinations(range(4),k-1):
                    s.add_clause([lit(v,c) for v in sorted(A) for c in range(4) if c not in P])
        ans=[]
        for h in (0,1):
            if not s.solve(assumptions=[lit(hubs[0],0),lit(hubs[1],h)]):
                ans.append(None); continue
            pos={x for x in s.get_model() if x>0}
            col=[next(c for c in range(4) if lit(u,c) in pos) for u in range(len(adj))]
            seen=[len({col[v] for v in A}) for A in adj]
            assert sum(max(0,min(3,len(A))-b) for A,b in zip(adj,seen))==0
            ans.append((''.join(map(str,col)),dict(sorted(Counter(seen).items()))))
        return ans

rng=Random(40612)
stats=Counter(); rejected=Counter(); bounds={}; examples={}; misses=[]
for kind in ("W","B"):
    for n in range(5):
        for word in product((0,1),repeat=n):
            for branch in (False,True):
                walk,tri,hubs=core(kind,word,branch)
                for k in range(12):
                    runs=([1]*len(walk) if k==0 else [3]*len(walk) if k==1 else
                          [rng.randrange(4) for _ in walk])
                    adj=disk(walk,tri,hubs,runs)
                    if adj is None:
                        rejected[kind]+=1
                        continue
                    a,b=audit(adj,hubs)
                    label=(kind, bool(a), bool(b))
                    stats[label]+=1
                    N=len(adj)
                    lo,hi=bounds.get(kind,(N,N)); bounds[kind]=(min(lo,N),max(hi,N))
                    if not a or not b:
                        misses.append((kind,word,branch,runs,a,b))
                    if word==(0,1,1) and branch and k>=2 and 0 in runs and kind not in examples:
                        examples[kind]=(walk,word,branch,runs,hubs,N,a,b)
print("actual disks by chain / equal hubs SAT / distinct hubs SAT:",dict(stats))
print("orders:",bounds,"rejected before SAT:",dict(rejected))
for kind,x in examples.items(): print("explicit original-neighborhood audit",kind,x)
if misses: print("first pin failure (not an unrestricted counterexample):",misses[0])
```
