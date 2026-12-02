```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc

# Run 30: Petersen core, with the outer pentagon first, then inner, then spokes.
n = 10
E = ([(i,(i+1)%5) for i in range(5)] +
     [(5+i,5+(i+2)%5) for i in range(5)] + [(i,5+i) for i in range(5)])
m = len(E)
endbits = [(1<<u)|(1<<v) for u,v in E]
allm = (1<<m)-1
universe = (1<<(1<<m))-1
zeros = [universe//((1<<(1<<i))+1) for i in range(m)]
ones = [universe ^ a for a in zeros]

def fit(mono, hard):
    used = 0
    a = hard & mono
    while a:
        b = a & -a
        e = endbits[b.bit_length()-1]
        if e & used:
            return False
        used |= e
        a -= b
    owner = {}
    def place(i, seen):
        for v in E[i]:
            if (used>>v)&1 or v in seen:
                continue
            seen.add(v)
            if v not in owner or place(owner[v], seen):
                owner[v] = i
                return True
        return False
    a = hard & ~mono
    while a:
        b = a & -a
        if not place(b.bit_length()-1, set()):
            return False
        a -= b
    return True

def search(d):
    colors = []
    for B in combinations(range(n),(n+d)//2):
        if not d and 0 not in B:
            continue
        z = sum(1<<v for v in B)
        mono = sum(1<<i for i,(u,v) in enumerate(E) if not (((z>>u)^(z>>v))&1))
        colors.append(mono)
    todo, yes, cubes = universe, 0, 0
    while todo:
        b = todo & -todo
        f = b.bit_length()-1
        for mono in colors:
            hard = f ^ mono
            if not fit(mono, hard):
                continue
            for i in range(m):
                h = hard | (1<<i)
                if h != hard and fit(mono,h):
                    hard = h
            cube = todo
            fixed = allm ^ hard
            while fixed:
                bit = fixed & -fixed
                i = bit.bit_length()-1
                cube &= ones[i] if mono & bit else zeros[i]
                fixed -= bit
            assert cube & b
            todo ^= cube
            yes |= cube
            cubes += 1
            break
        else:
            todo ^= b
    print("D",d,"witness cubes",cubes,"covered",yes.bit_count(),flush=True)
    return yes

A, B = search(0), search(2)
groups = (A&~B,B&~A,A&B,universe&~(A|B))
print("run 30 [only zero, only magnitude two, both, neither]",[x.bit_count() for x in groups],flush=True)

def members(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits -= b

L = [(u,v) for u in range(3) for v in range(3,6) if (u,v)!=(0,3)] + [(0,6),(6,3)]
def graph(f):
    N, edges = n, []
    for i,(u,v) in enumerate(E):
        if (f>>i)&1:
            edges.extend([(u,N),(v,N),(N,N+7)])
            edges.extend((N+1+a,N+1+b) for a,b in L)
            N += 8
        else:
            edges.append((u,v))
    return N,edges

def direct(f,d):
    N, edges = graph(f)
    adj = [set() for _ in range(N)]
    for u,v in edges:
        assert u!=v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(s)==3 for s in adj)
    clauses = []
    for v,s in enumerate(adj):
        for x,y in combinations(sorted(s),2):
            t = [v+1,x+1,y+1]
            clauses.extend([t,[-q for q in t]])
    k=(N+d)//2
    card=CardEnc.equals(list(range(1,N+1)),bound=k,top_id=N)
    with Solver(name="g4",bootstrap_with=clauses+card.clauses) as solver:
        if not solver.solve():
            return False
        black={v for v,w in enumerate(solver.get_model()[:N]) if w>0}
        assert len(black)==k
        assert all(sum((u in black)==(v in black) for u in adj[v])<=1 for v in range(N))
        return True

checks = {0, allm}
for j,g in enumerate(groups):
    if not g:
        continue
    fs=list(members(g))
    checks.update([fs[0],fs[-1]])
    if j in (0,1,3):
        print("category",j,"counts by |F|",sorted(Counter(f.bit_count() for f in fs).items()),
              "first mask",hex(fs[0]),flush=True)
    if j==3:
        print("SURVIVOR: H edges, mask, expanded (N,edges)",E,fs[0],graph(fs[0]),flush=True)
for f in sorted(checks):
    expected=tuple(bool((S>>f)&1) for S in (A,B))
    assert tuple(direct(f,d) for d in (0,2))==expected
    print("original triple clauses at F =",hex(f),"(zero,+2)",expected,flush=True)
```
