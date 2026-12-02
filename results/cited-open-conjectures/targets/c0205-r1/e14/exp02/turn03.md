```python
from itertools import combinations, combinations_with_replacement, count
from collections import Counter
from pysat.solvers import Glucose3

# Is the six-arc upper bound attained after imposing all 697 deletion checks?
V = range(8)
bits = [tuple(i for i in V if m >> i & 1) for m in range(256)]
cuts = [sum(1 << i for i in s) for k in range(4) for s in combinations(range(16), k)]
assert len(cuts) == 697
types = [(n,c) for n in range(1,14) for c in range(1+n%2)]
shapes = [s for s in combinations_with_replacement(types,4) if sum(n for n,c in s)==16
          and sum(n//2+(n%2)*(1-c) for n,c in s)==8]
def dual(s):
    return tuple(sorted((n,1-c if n%2 else 0) for n,c in s))

def edges(s):
    nxt = [0,0]
    E = []
    for n,c in s:
        path = []
        for j in range(n):
            col = (c+j)%2
            path.append((col,nxt[col]))
            nxt[col] += 1
        for a,b in zip(path,path[1:]):
            E.append((a[1],b[1]) if not a[0] else (b[1],a[1]))
    assert nxt == [8,8] and len(E)==12
    return E

def instance(E,b):
    v = count(1).__next__
    cnf = []
    def exact(lits,n):
        cnf.extend(list(t) for t in combinations(lits,len(lits)-n+1))
        cnf.extend([-a for a in t] for t in combinations(lits,n+1))
    # table[i][j]: 0 absent, -1 fixed heavy arc, positive SAT variable otherwise.
    table = [[0]*16 for _ in range(16)]
    for y,x in E:
        table[8+y][x] = -1
    I = [[v() for y in V] for x in V]
    for x in V:
        table[x][8:] = I[x]
    opts = [[] for _ in E]
    for side in range(2):
        pairs = [(p[side],p[1-side]) for p in E]
        H = [sum(1<<j for i,j in pairs if i==u) for u in V]
        r = [5-h.bit_count() for h in H]
        A = [[v() if i!=j else 0 for j in V] for i in V]
        for i in V:
            for j in V:
                if side:
                    table[j][i] = A[i][j]
                else:
                    table[8+i][8+j] = A[i][j]
            inc = I[i] if side else [I[j][i] for j in V]
            flag = v()
            cnf.extend([[-p,-q] for p,q in combinations(inc,2)])
            cnf.extend([[-p,flag] for p in inc])
            cnf.append([-flag]+inc)
            exact([A[i][j] for j in V if i!=j],r[i])
            exact([A[j][i] for j in V if i!=j]+[flag],4)
        for U in range(1,256):
            union = repeated = 0
            for i in bits[U]:
                repeated |= union & H[i]
                union |= H[i]
            t = 4-union.bit_count()
            outside = bits[255^U]
            if t < 0:
                continue
            if t > len(outside):
                cnf.append([])
                continue
            if t:
                for T in combinations(outside,t-1):
                    cnf.append([A[i][j] for i in bits[U] for j in outside if j not in T])
            marks = [e for e,(i,j) in enumerate(pairs) if U>>i&1 and not (repeated>>j&1)]
            if not marks or any(r[i]>len(bits[U])-1+t for i in bits[U]):
                continue
            for T in combinations(outside,t):
                W = [j for j in outside if j not in T]
                cap = 7-len(bits[U])
                if W and (cap<3 or (cap==3 and len(W)>4)):
                    continue
                p = v()
                cnf.extend([-p,-A[i][j]] for i in bits[U] for j in W)
                for e in marks:
                    opts[e].append(p)
    if sum(bool(o) for o in opts)<b:
        return None
    marks = [v() for _ in E]
    cnf.extend([-p]+o for p,o in zip(marks,opts))
    cnf.extend(list(t) for t in combinations(marks,13-b))
    return cnf,table

def transpose(D):
    return [sum(1<<i for i in range(16) if D[i]>>j&1) for j in range(16)]
def bad(D,DT,s):
    live = 65535^s
    for rev,M in enumerate((D,DT)):
        seen = work = live & -live
        while work:
            u = work & -work
            new = M[u.bit_length()-1] & live & ~seen
            work = (work^u)|new
            seen |= new
        if seen != live:
            return (live^seen,seen) if rev else (seen,live^seen)
    return None

def search(E,b):
    obj = instance(E,b)
    if obj is None:
        return None,0,0
    cnf,table = obj
    rounds = clauses = 0
    with Glucose3(bootstrap_with=cnf) as sol:
        while sol.solve():
            rounds += 1
            pos = {p for p in sol.get_model() if p>0}
            D = [sum(1<<j for j,p in enumerate(row) if p==-1 or p in pos) for row in table]
            DT = transpose(D)
            assert [(u.bit_count(),v.bit_count()) for u,v in zip(D,DT)]==[(4,5)]*8+[(5,4)]*8
            failures = set()
            for s in cuts:
                cut = bad(D,DT,s)
                if cut:
                    L,R = cut
                    clause = tuple(sorted(table[i][j] for i in range(16) if L>>i&1
                                          for j in range(16) if R>>j&1 and table[i][j]))
                    assert -1 not in clause and not pos.intersection(clause)
                    failures.add(clause)
                    if len(failures)>=48:
                        break
            if not failures:
                return D,rounds,clauses
            for clause in sorted(failures):
                sol.add_clause(list(clause))
            clauses += len(failures)
    return None,rounds,clauses

def run():
    leader = ((3,0),(3,0),(3,1),(7,1))
    reps = sorted((s for s in shapes if s<=dual(s)),key=lambda s:(s!=leader,s))
    for b in range(6,-1,-1):
        stats = Counter()
        for shape in reps:
            E = edges(shape)
            D,r,c = search(E,b)
            stats["shapes"] += 1
            stats["joined_models"] += r
            stats["connectivity_clauses"] += c
            if D is None:
                continue
            DT = transpose(D)
            assert all(bad(D,DT,s) is None for s in cuts)
            crit, removable = [],[]
            for y,x in E:
                M = D.copy()
                M[8+y] ^= 1<<x
                MT = transpose(M)
                s = next((s for s in cuts if bad(M,MT,s)),None)
                if s is None:
                    removable.append((8+y,x))
                else:
                    crit.append((8+y,x,[i for i in range(16) if s>>i&1]))
            assert len(crit)==b
            print("sharp strong-realization maximum on four-path shapes:", b)
            print("shape:",shape,"successor masks, X first:",D)
            print("passed deletions:",len(cuts),"critical heavy arcs with separators:",crit)
            print("heavy arcs passing all 697 checks after arc deletion:",removable)
            print("threshold search stats:",dict(stats))
            return
        print("infeasible threshold:",b,dict(stats),flush=True)
run()
```
