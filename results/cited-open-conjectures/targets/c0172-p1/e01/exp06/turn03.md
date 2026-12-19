```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Minisat22

# Verify the two-profile certificate directly on whole tiles, without
# splitting into half-relations, pruning, or computing reachable supports.
C = range(4)
cells = [(d,k,g) for d in range(2) for k in range(3)
         for g in range(1 << (k+2))]

def tile(top, bottom):
    adj = [set() for _ in range(6)]  # L=(0,1,2), R=(3,4,5)
    def new():
        adj.append(set())
        return len(adj)-1
    def triangle(vs):
        for u,v in combinations(vs,2):
            adj[u].add(v)
            adj[v].add(u)
    for row,(d,k,g) in [(0,top),(2,bottom)]:
        u,v = row,row+3
        path = [u] + [new() for _ in range(k)] + [v]
        apex = [1,4][d]
        faces = [(a,b,apex) for a,b in zip(path,path[1:])]
        faces.append((1,4,[v,u][d]))
        for i,f in enumerate(faces):
            triangle(f + ((new(),) if (g>>i)&1 else ()))
    return adj

# First four inputs = actual left cap colors. Last two = profiles A,B.
# The middle row in A,B is already satisfied; {1} represents its extra
# color beyond the known vertical colors {0,2}, without loss for this test.
incoming = [({c},{c},{c}) for c in C] + [({2},{1},{3}),({3},{1},{2})]
cap_hist = [Counter(),Counter()]
kernel_hist = Counter()
pair_count = 0

def check(adj):
    n = len(adj)
    def color(v,c): return 1+4*v+c  # v=n holds the missing right color
    def saw(v,c): return 1+4*(n+1+v)+c
    inp = [4*(2*n+1)+1+i for i in range(6)]
    out = [inp[-1]+1,inp[-1]+2]
    cnf = []
    for v in range(n+1):
        cnf.append([color(v,c) for c in C])
        for a,b in combinations(C,2):
            cnf.append([-color(v,a),-color(v,b)])
    for i in range(3):
        cnf.append([color(i,i)])
    for a,b in combinations([3,4,5,n],2):
        for c in C:
            cnf.append([-color(a,c),-color(b,c)])
    for v,ne in enumerate(adj):
        for c in C:
            cnf.append([-saw(v,c),*(color(u,c) for u in ne)])
            cnf.extend([[-color(u,c),saw(v,c)] for u in ne])

    def diversity(v,k,guard=(),extra=()):
        for palette in combinations(C,k-1):
            if not any(c not in palette for c in extra):
                cnf.append([*guard,*(saw(v,c) for c in C if c not in palette)])
    for v in range(6,n):
        diversity(v,min(3,len(adj[v])))
    for i,extras in enumerate(incoming):
        for v in range(3):
            diversity(v,3,[-inp[i]],extras[v])
    diversity(4,3)
    for j,(top,bottom) in enumerate([(5,n),(n,5)]):
        for v,target in [(3,top),(5,bottom)]:
            for c in C:
                # A singleton requirement is met if that color is seen OR
                # if this vertex already sees three colors without it.
                diversity(v,3,[-out[j],-color(target,c),saw(v,c)])

    cols = [0,0]
    with Minisat22(bootstrap_with=cnf) as s:
        for i,j in product(range(6),range(2)):
            if not s.solve(assumptions=[inp[i],out[j]]):
                continue
            positive = set(x for x in s.get_model() if x>0)
            phi = [next(c for c in C if color(v,c) in positive) for v in range(n+1)]
            N = [{phi[u] for u in ne} for ne in adj]
            assert phi[:3]==[0,1,2] and len(set(phi[3:6]+[phi[n]]))==4
            assert all(len(N[v])>=min(3,len(adj[v])) for v in range(6,n))
            assert all(len(N[v]|incoming[i][v])>=3 for v in range(3))
            assert len(N[4])>=3
            targets = (phi[5],phi[n]) if j==0 else (phi[n],phi[5])
            assert all(len(N[v])>=3 or c in N[v] for v,c in zip((3,5),targets))
            cols[j] |= 1<<i
    return cols

for t,b in product(cells,repeat=2):
    a,z = check(tile(t,b))
    cap_hist[0][a & 15] += 1
    cap_hist[1][z & 15] += 1
    kernel_hist[(a>>4,z>>4)] += 1
    pair_count += a.bit_count()+z.bit_count()

print("Tiles:",len(cells)**2,"SAT witnesses directly checked:",pair_count)
print("Initial cap masks (bits 0,1,2,3 = top,middle,bottom,missing):")
for j,h in enumerate(cap_hist):
    print("target","AB"[j],sorted(h.items()))
print("Kernel predecessor masks for targets (A,B); bits 0,1 = input A,B:")
print(sorted(kernel_hist.items()))
print("Tiles failing initial inclusion, by target:",[h[0] for h in cap_hist])
print("Tiles failing kernel inclusion:",sum(k for (a,b),k in kernel_hist.items() if not a or not b))
```
