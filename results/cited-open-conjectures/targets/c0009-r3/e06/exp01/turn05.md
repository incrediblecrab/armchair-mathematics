```python
from itertools import combinations, permutations, product, pairwise
from functools import cache
from hashlib import sha256
from tempfile import NamedTemporaryFile
from zipfile import ZipFile, ZIP_DEFLATED
from pysat.solvers import Glucose3, Minisat22

sizes = (4,3,4,3,4,3,3)
cls = tuple(c for c,n in enumerate(sizes) for _ in range(n))
V = range(len(cls))
group = [tuple(i for i in V if cls[i] == c) for c in range(7)]
P = (0,7,1,6,2,5,3,4)
Q = tuple(7-i for i in P)

def red(a,b):
    return (a-b) % 7 in (0,1,6)

def path(s,p):
    return all(red(s[i],s[j]) for i,j in pairwise(p))

def perimeter(s):
    a,b,c,d = s
    return not (red(a,b) or red(b,c) or red(c,d) or red(d,a))

var = {p:i for i,p in enumerate(combinations(V,2),1)}
def lt(i,j):
    return var[i,j] if i < j else -var[j,i]

def blocker(seq):
    return [-lt(i,j) for i,j in pairwise(seq)]

base = []
for i,j,k in combinations(V,3):
    a,b,c = lt(i,j),lt(j,k),lt(i,k)
    base.extend(([-a,-b,c],[a,b,-c]))
for g in group:
    base.extend([lt(i,j)] for i,j in pairwise(g))
order_clauses = len(base)

bad8 = {w for w in product(range(3), repeat=8) if path(w,P) or path(w,Q)}
@cache
def table(s):
    n = sum(s)
    out = []
    for A in combinations(range(n),s[0]):
        for B in combinations([i for i in range(n) if i not in A],s[1]):
            w = tuple(0 if i in A else 1 if i in B else 2 for i in range(n))
            if any(v in bad8 for v in combinations(w,8)):
                continue
            if any(perimeter(v) for v in combinations(w,4)):
                continue
            out.append(w)
    return sorted(out)

top = len(var)
for c in range(7):
    t = tuple((c+d)%7 for d in range(3))
    selectors = []
    for w in table(tuple(sizes[x] for x in t)):
        top += 1
        selectors.append(top)
        it = [iter(group[x]) for x in t]
        seq = [next(it[x]) for x in w]
        for i,j in pairwise(seq):
            if cls[i] != cls[j]:
                base.append([-top,lt(i,j)])
    base.append(selectors)
table_clauses = len(base)-order_clauses

# Every order must be blue-safe on its fourteen first/last representatives.
ends = [v for g in group for v in (g[0],g[-1])]
before = len(base)
for seq in permutations(ends,4):
    if perimeter(tuple(cls[i] for i in seq)) and not any(
        cls[i] == cls[j] and i > j for i,j in combinations(seq,2)
    ):
        base.append(blocker(seq))
print("variables, order clauses, table clauses, endpoint perimeter clauses:",
      top, order_clauses, table_clauses, len(base)-before, flush=True)

cuts = []
with Glucose3(bootstrap_with=base) as s:
    while s.solve():
        model = set(s.get_model())
        seq = sorted(V, key=lambda j: sum(lt(i,j) in model for i in V if i != j))
        w = tuple(cls[i] for i in seq)
        bad = next((I for I in combinations(V,4) if perimeter(tuple(w[i] for i in I))), None)
        reason = "blue"
        if bad is None:
            for p,reason in ((P,"ordinary"),(Q,"reflected")):
                bad = next((I for I in combinations(V,8) if path(tuple(w[i] for i in I),p)), None)
                if bad is not None:
                    break
        if bad is None:
            raise AssertionError(("avoiding order",w))
        cut = blocker(tuple(seq[i] for i in bad))
        print("model, violation, sorted positions, comparison clause:",
              ''.join(map(str,w)), reason, bad, cut, flush=True)
        s.add_clause(cut)
        cuts.append(cut)

# Re-solve nonincrementally, then verify every proof addition using only
# unit propagation in a different solver. Keeping deleted clauses is sound for RUP.
cnf = base + sorted(cuts)
with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
    assert not s.solve()
    proof = [line for line in s.get_proof() if not line.startswith("d")]
if not proof or proof[-1].strip() != "0":
    proof.append("0")
with Minisat22(bootstrap_with=cnf) as checker:
    for no,line in enumerate(proof,1):
        nums = list(map(int,line.split()))
        assert nums[-1] == 0
        C = nums[:-1]
        ok,_ = checker.propagate(assumptions=[-x for x in C])
        assert not ok, ("non-RUP addition",no,C)
        checker.add_clause(C)

dimacs = ("p cnf %d %d\n" % (top,len(cnf)) +
          ''.join(' '.join(map(str,C))+' 0\n' for C in cnf)).encode()
drup = ('\n'.join(proof)+'\n').encode()
with NamedTemporaryFile(prefix="c7-p8-c4-",suffix=".zip",delete=False) as f:
    with ZipFile(f,"w",compression=ZIP_DEFLATED) as z:
        z.writestr("order.cnf",dimacs)
        z.writestr("order.drup",drup)
    print("retained CNF and checked proof:",f.name)
print("UNSAT for this blow-up; clauses, verified RUP additions including empty:",
      len(cnf),len(proof))
print("SHA256 CNF:",sha256(dimacs).hexdigest())
print("SHA256 DRUP:",sha256(drup).hexdigest())
```
