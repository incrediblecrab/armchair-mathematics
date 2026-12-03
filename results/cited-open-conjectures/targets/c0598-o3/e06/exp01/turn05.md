```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

# Start with the (6,6) restricted-game survivor. Its D is a clique, so
# another partition of D is possible. Can a new A guard tie distinct A
# stars together by nonedges, without giving the cops a dominating move?
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

pairs = list(combinations(range(6),2)) + list(combinations(range(6,12),2))
q = len(pairs)
labels = list(range(5)) + list(range(6,11))
A = list(range(q,q+5))
B = list(range(q+5,q+10))
n = q+10
Q = (1<<q)-1
allv = (1<<n)-1
BM = sum(1<<v for v in B)
g = [0]*n
for i,j in combinations(range(n),2):
    if (j<q and not set(pairs[i]).intersection(pairs[j]) or
        i<q<=j and labels[j-q] in pairs[i] or i>=q):
        g[i] |= 1<<j
        g[j] |= 1<<i
N = [v | 1<<i for i,v in enumerate(g)]

# Each entry represents an oriented old induced path, rooted at one end.
# Removing the new vertex from an induced P6 leaves one of the three
# forests P5, P1+P4, P2+P3. Orient each piece toward its attachment.
paths = [[] for _ in range(7)]
def dfs(v, root, used, blocked, avail, k):
    paths[k].append((used,blocked,root))
    if k==6:
        return
    for w in bits(avail & g[v]):
        dfs(w,root,used | 1<<w,blocked | N[w],avail & ~N[v],k+1)
for v in range(n):
    dfs(v,1<<v,1<<v,N[v],allv ^ (1<<v),1)
assert not paths[6]

# Variable i+1 says that the marker is adjacent to old vertex i.
# B is fixed complete. Forbid each exact neighborhood on a five-set
# that would turn its linear forest into an induced P6.
forbidden = set()
def forbid(used, root):
    absent = used ^ root
    if not absent & BM:
        forbidden.add((root & ~BM, absent))
for used,_,root in paths[5]:
    forbid(used,root)
for k in (1,2):
    for used,blocked,root in paths[k]:
        for other,_,end in paths[5-k]:
            if not other & blocked:
                forbid(used | other,root | end)

clauses = [[-1-i for i in bits(yes)] + [1+i for i in bits(no)]
           for yes,no in sorted(forbidden)]
# With marker in A, the cops may open on marker,b,x for any b and any
# old x. Their failure requires a missed vertex in the *same* component Q.
miss = {Q & ~(N[b] | N[x]) for b in B for x in range(n)}
assert 0 not in miss
undominated = [[-1-i for i in bits(s)] for s in miss]
print("base order, induced P5,P6, distinct path clauses, domination clauses",
      n,len(paths[5])//2,len(paths[6])//2,len(clauses),len(undominated),flush=True)

for d in range(1,6):
    # S5 on the first five labels makes the particular d irrelevant.
    units = [[(-1 if j<d else 1)*(1+i)] for j,i in enumerate(A)]
    with Solver(name='g3', bootstrap_with=clauses+units+undominated) as sol:
        counts=Counter()
        examples=[]
        limit=5000
        while sum(counts.values())<limit and sol.solve():
            tab={v for v in sol.get_model() if v>0}
            mask=sum(1<<i for i in range(q) if i+1 in tab)
            left=mask & ((1<<15)-1)
            right=mask>>15
            counts[left.bit_count(),right.bit_count()]+=1
            if len(examples)<3:
                examples.append((hex(left),hex(right)))
            sol.add_clause([(-1 if mask>>i&1 else 1)*(1+i) for i in range(q)])
        done=not sol.solve()
    print("nonneighbors in A",d,"trace census complete",done,
          "labelled nondominating P6-free traces",sum(counts.values()),
          "by bank weights",sorted(counts.items()),"examples",examples,flush=True)
```
