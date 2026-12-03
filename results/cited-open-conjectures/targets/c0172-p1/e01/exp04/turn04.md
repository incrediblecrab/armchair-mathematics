```python
from collections import Counter
from itertools import combinations
from pysat.solvers import Solver

# Independent direct check: build ordinary adjacency sets, without transfer states.
# Labels: hub, inner cycle, outer cycle, marked annulus inserts in step order,
# then marked cap inserts in inner-edge order. Uppercase denotes a marked step.
def graph(w, cap=()):
    h, v = w.upper().count("H"), w.upper().count("V")
    X = list(range(1, 1+h))
    O = list(range(1+h, 1+h+v))
    A = [set() for _ in range(1+h+v)]
    def edge(a,b):
        assert a != b
        A[a].add(b)
        A[b].add(a)
    def insert(face):
        a = len(A)
        A.append(set())
        for b in face:
            edge(a,b)
    for i,x in enumerate(X):
        edge(0,x)
        edge(x,X[(i+1)%h])
    for j,o in enumerate(O):
        edge(o,O[(j+1)%v])
    i = j = 0
    cross = set()
    for a in w:
        x,o = X[i],O[j]
        assert (x,o) not in cross
        cross.add((x,o))
        edge(x,o)
        if a.lower() == 'h':
            i = (i+1)%h
            y = X[i]
        else:
            j = (j+1)%v
            y = O[j]
        if a.isupper():
            insert((x,o,y))
    assert i == j == 0
    for i in cap:
        insert((0,X[i],X[(i+1)%h]))
    assert sum(map(len,A))//2 == 3*len(A)-3-v
    return A,X,O

def check(A,col):
    assert len(col) == len(A) and all(1 <= c <= 4 for c in col)
    counts = [len({col[u] for u in nbr}) for nbr in A]
    assert all(t >= min(3,len(nbr)) for t,nbr in zip(counts,A))
    return dict(sorted(Counter(counts).items()))

w = 'HHvv'*6
A,X,O = graph(w,range(12))
colors = [4]+[1,2]*6+[3,3,4,3]*3+[4]*12+[3]*12
print("control explicit witness:",len(A),"vertices; seen-color histogram:",check(A,colors))

def solve(A,X,strong=False,proper=False):
    colors = range(4)
    lit = lambda v,c: 1+4*v+c
    F = [[lit(0,3)]]
    for v,nbr in enumerate(A):
        F.append([lit(v,c) for c in colors])
        for a,b in combinations(colors,2):
            F.append([-lit(v,a),-lit(v,b)])
        # N(v) cannot be contained in any palette of size min(3,deg(v))-1.
        for bad in combinations(colors,min(3,len(nbr))-1):
            F.append([lit(u,c) for u in nbr for c in colors if c not in bad])
        if proper:
            for u in nbr:
                if u<v:
                    for c in colors:
                        F.append([-lit(u,c),-lit(v,c)])
    if strong:
        F += [[lit(X[0],0)],[lit(X[1],1)]]
        for i,x in enumerate(X):
            F.append([-lit(x,3)])
            for c in colors:
                F.append([-lit(x,c),-lit(X[i-1],c)])
        for c in range(3):
            F.append([lit(x,c) for x in X])
    with Solver(name='g3',bootstrap_with=F) as s:
        if not s.solve():
            return None
        M = set(s.get_model())
    col = [next(c+1 for c in colors if lit(v,c) in M) for v in range(len(A))]
    check(A,col)
    if proper:
        assert all(col[v]!=col[u] for v in range(len(A)) for u in A[v])
    if strong:
        assert set(col[x] for x in X)=={1,2,3}
        assert all(col[x]!=col[X[i-1]] for i,x in enumerate(X))
    return col

for k in (2,3,6,9):
    w = 'Hvvv'*k+'Hvv'
    A,X,O = graph(w,range(k+1))
    col = solve(A,X)
    print("one short sector k =",k,"n =",len(A),"weak =",col is not None,
          "proper weak =",solve(A,X,proper=True) is not None,
          "seen histogram =",check(A,col))
    if k==2:
        print("k=2 coloring in label order:",''.join(map(str,col)))

# Every marking on every valid seam-oriented word at these four sizes.
# With the cap empty enforce the stronger cap-proper constraint, then
# actually add all cap inserts (each colored 4) and recheck all neighborhoods.
for h,v in ((3,3),(3,4),(4,3),(4,4)):
    n = h+v
    num = 0
    for middle in combinations(range(1,n-1),h-1):
        H = {0,*middle}
        base = ''.join('h' if i in H else 'v' for i in range(n))
        if base.count('vh') == 0:
            continue
        for mask in range(1<<n):
            w = ''.join(a.upper() if mask>>i & 1 else a for i,a in enumerate(base))
            A,X,O = graph(w)
            col = solve(A,X,strong=True)
            assert col is not None,w
            full,_,_ = graph(w,range(h))
            check(full,col+[4]*h)
            num += 1
    print("cycle sizes",h,v,"marked seam words independently verified:",num,flush=True)
```
