```python
from itertools import combinations
from pysat.solvers import Solver

orders = ((0,6,1,5,2,4,3), (6,0,5,1,4,2,3))

def certificate(F):
    n = len(F)-1
    def blue(i,j):
        i,j = sorted((i,j))
        return F[i] <= j < F[F[F[i]]]
    red = [0,0]
    for s in combinations(range(n),7):
        for k,p in enumerate(orders):
            red[k] += all(not blue(s[x],s[y]) for x,y in zip(p,p[1:]))
    cycles = sum(blue(i,j) and blue(j,k) and blue(k,l) and blue(i,l)
                 for i,j,k,l in combinations(range(n),4))
    return red, cycles

# Check a short exclusion certificate at the target. Each row says that
# F(i)>j forces this red path, thereby proving the next bound F(i)<=j.
n = 21
g = [min(n,x+6) for x in range(n+1)]
def check_path(p, clique=()):
    assert tuple(sorted(p).index(x) for x in p) in orders
    for u,v in zip(p,p[1:]):
        x,y = sorted((u,v))
        assert y >= g[g[g[x]]] or (x in clique and y in clique)
for i,j,p in [(1,4,(20,0,19,1,4,2,3)), (15,18,(0,20,1,18,15,17,16))]:
    check_path(p, range(i,j+1))
    for k in range(i+1):
        g[k] = min(g[k],j)
check_path((0,20,1,19,2,18,3))
print("21-vertex certificate checked: F(1)<=4, F(15)<=18, F^3(3)<=",g[g[g[3]]])

# Is the 20-vertex exclusion sharp? Test 19 first with singleton blocks,
# then, if necessary, with arbitrary nondecreasing vertex cutoffs.
n = 19
pairs = list(combinations(range(n),2))
A = {e:k+1 for k,e in enumerate(pairs)}  # A[i,j] iff F(i)<=j
B = {e:v+len(pairs) for e,v in A.items()}
with Solver(name="cadical153") as solver:
    add = solver.add_clause
    for (i,j),v in A.items():
        if j+1<n: add([-v,A[i,j+1]])
        if i: add([-v,A[i-1,j]])
        if j==i+6: add([v])
        add([-B[i,j],v])
    for i,k,l,j in combinations(range(n),4):
        add([-B[i,j],-A[i,k],-A[k,l],-A[l,j]])
    # B may be a subset of the admissible blue interval. Enlarging it to
    # the full interval cannot create a red path or a blue monotone C4.
    for s in combinations(range(n),7):
        for p in orders:
            add([B[tuple(sorted((s[x],s[y])))] for x,y in zip(p,p[1:])])
    for d in (6,5,4,3,2,1,None):
        assumptions = []
        if d is not None:
            for i in range(n):
                j = min(n-1,i+d-1)
                if i<j: assumptions.append(-A[i,j])
                if i+d+1<n: assumptions.append(A[i,i+d+1])
        sat = solver.solve(assumptions=assumptions)
        print("n=19", "unit blocks d="+str(d) if d else "arbitrary vertex cutoff",
              "SAT" if sat else "UNSAT", flush=True)
        if sat:
            model = set(solver.get_model())
            F = [next((j for j in range(i+1,n) if A[i,j] in model),n)
                 for i in range(n)] + [n]
            counts = certificate(F)
            print("F =", F, "direct (red P7 counts, blue C4 count) =", counts)
            assert counts == ([0,0],0)
            break

F = [min(18,i+6) for i in range(19)]
counts = certificate(F)
print("n=18, d=6, unit widths, all bits zero: direct counts =", counts)
assert counts == ([0,0],0)
```
