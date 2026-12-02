```python
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import Counter
from pysat.solvers import Solver

n, h = 12, 4
N, Q = 1 << n, 1 << h
T = 5*N//8

# Leave 14 fibers mod 16 arbitrary and independently select annuli in
# the other two. Odd dilation normalizes the odd annulus center to 1.
def partition(e):
    C = [(r,h) for r in range(Q) if r not in (1,e%Q)]
    for a in (1,e):
        C.extend(((a ^ (1<<j)) % (2<<j), j+1) for j in range(h,n))
        C.append((a%N,n))
    return sorted(C, key=lambda c:(c[1],c[0]))

def size(C):
    return sum(N >> d for r,d in C)

# The threshold BDD uses integer coset sizes, not floating-point densities.
def bound(s,C):
    m = len(C)
    w = [N>>d for r,d in C]
    rem = [0]*(m+1)
    for i in reversed(range(m)):
        rem[i] = rem[i+1]+w[i]
    true = m+1
    s.add_clause([true])
    top = true
    @lru_cache(None)
    def node(i,b):
        nonlocal top
        if b <= 0: return true
        if b > rem[i]: return -true
        lo,hi = node(i+1,b),node(i+1,b-w[i])
        if lo == hi: return lo
        top += 1
        v = top
        s.add_clause([-v,i+1,lo])
        s.add_clause([-v,-(i+1),hi])
        return v
    s.add_clause([node(0,T+1)])

# Rank-one Smith reduction over Z/(2^n). The current solution coset is
# b + Ht, with H stored by columns; E is its log2 index. A new row has
# pivot gcd 2^g with N, so a compatible depth-d constraint costs
# max(d-g,0) further index bits.
rows = [(0,1),(0,2),(1,2),(0,1,2)]
def congruences(C, first=False):
    def extend(b,H,E,i):
        if i == 4:
            return b if first else 1 << (3*n-E)
        row = rows[i]
        v = sum(b[k] for k in row)
        a = [sum(col[k] for k in row)%N for col in H]
        g = min((t & -t).bit_length()-1 if t else n for t in a)
        p = next((j for j,t in enumerate(a) if t and (t & -t)==1<<g),0)
        total = 0
        for r,d in C:
            if (r-v) % (1<<min(d,g)): continue
            if d <= g:
                B,K,F = b,H,E
            else:
                M = 1<<(d-g)
                inv = pow(a[p]>>g,-1,M)
                t = (((r-v)>>g)*inv)%M
                col = H[p]
                B = tuple((b[k]+t*col[k])%N for k in range(3))
                K = []
                for j in range(3):
                    if j == p:
                        K.append(tuple(M*u%N for u in col))
                    else:
                        q = ((a[j]>>g)*inv)%M
                        K.append(tuple((H[j][k]-q*col[k])%N for k in range(3)))
                F = E+d-g
            z = extend(B,K,F,i+1)
            if first:
                if z is not None: return z
            else:
                total += z
        return None if first else total

    total = 0
    for A,B,D in combinations_with_replacement(C,3):
        triple = (A,B,D)
        b = tuple(r for r,d in triple)
        H = [tuple((1<<d) if k==j else 0 for k in range(3))
             for j,(r,d) in enumerate(triple)]
        z = extend(b,H,sum(d for r,d in triple),0)
        if first:
            if z is not None: return z
        else:
            total += (1,3,6)[len(set(triple))-1]*z
    return None if first else total

assert congruences([(0,0)]) == N**3
equality = [(1,1),(4,3)]
assert size(equality)==T and congruences(equality)==0

def sums(x,y,z):
    return x,y,z,x+y,x+z,y+z,x+y+z

centers = sorted(set(range(0,32,2)) | {N-2,N-4,258,514,1024,2048})
status = Counter()
sample = None
best_stage = -1
for e in centers:
    C = partition(e)
    lab = [0]*N
    for j,(r,d) in enumerate(C,1):
        for u in range(r,N,1<<d):
            assert not lab[u]
            lab[u] = j
    assert all(lab) and size(C)==N
    with Solver(name='g4') as s:
        bound(s,C)
        seen = set()
        def cut(values):
            edge = tuple(sorted({lab[u%N] for u in values}))
            if edge not in seen:
                seen.add(edge)
                s.add_clause([-j for j in edge])
        def record(stage):
            global best_stage,sample
            if stage > best_stage:
                model = set(s.get_model())
                D = [c for j,c in enumerate(C,1) if j in model]
                assert size(D)>T
                best_stage,sample = stage,(e,D)
        for t in range(N):
            cut((t,2*t,3*t))
        if not s.solve():
            status['diagonal suffices'] += 1
            continue
        record(0)
        for t in range(N):
            cut((2*t,3*t,4*t,5*t,7*t))
        if not s.solve():
            status['diagonal + scaled seed witness suffices'] += 1
            continue
        record(1)
        reps = sorted({u for r,d in C for u in (r,(r-(1<<d))%N)})
        for x in reps:
            for y in reps:
                cut(sums(x,x,y))
        if not s.solve():
            status['additional repeated-generator cuts suffice'] += 1
            continue
        record(2)
        for x,y,z in combinations_with_replacement(reps,3):
            cut(sums(x,y,z))
        if not s.solve():
            status['additional representative triples suffice'] += 1
            continue
        record(3)
        while True:
            model = set(s.get_model())
            D = [c for j,c in enumerate(C,1) if j in model]
            w = congruences(D,first=True)
            if w is None:
                count = congruences(D)
                assert size(D)>T and count==0
                print('COUNTEREXAMPLE',n,D,size(D),count,flush=True)
                break
            cut(sums(*w))
            if not s.solve():
                status['additional Smith witness cuts suffice'] += 1
                break

print('n, threshold, even centers:',n,T,centers)
print('exhaustive mask exclusions by first sufficient cut stage:',dict(status))
print('threshold control (cells, size, ordered cubes):',equality,T,0)
if sample:
    e,D = sample
    w = congruences(D,first=True)
    mask = {u for r,d in D for u in range(r,N,1<<d)}
    diag = sum(all(v%N in mask for v in (t,2*t,3*t)) for t in range(N))
    count = congruences(D)
    print('strongest surviving relaxation stage, center:',best_stage,e)
    print('cells (residue, depth):',D)
    print('size, odd elements, diagonals, exact ordered cubes:',size(D),sum(u%2 for u in mask),diag,count)
    print('witness generators, distinct subset sums:',w,sorted({u%N for u in sums(*w)}) if w else None)
```
