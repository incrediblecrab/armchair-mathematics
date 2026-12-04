```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from hashlib import sha256

# Independent arithmetic check: use the Weyl alternant and ordinary
# Kostka numbers, not a ballot-tableau counter or capped counts.
catalog = """
00000.10000.10000 10000.00000.10000 00000.11000.11000 10000.10000.11000
11000.00000.11000 00000.11100.11100 10000.11000.11100 11000.10000.11100
11100.00000.11100 00000.11110.11110 10000.11100.11110 11000.11000.11110
11000.11000.21100 11100.10000.11110 11110.00000.11110 00000.11111.11111
10000.11110.11111 11000.11100.11111 11000.11100.21110 11100.11000.11111
11100.11000.21110 11110.10000.11111 11111.00000.11111 11000.11110.21111
11000.21100.22110 11100.11100.21111 11100.11100.22110 11110.11000.21111
21100.11000.22110 11000.21110.22111 11100.11110.22111 11100.21100.22111
11110.11100.22111 21100.11100.22111 21110.11000.22111 11000.22110.22211
11100.21110.22211 11110.11110.22211 21100.21100.22211 21110.11100.22211
22110.11000.22211 11100.22110.32211 22110.11100.32211 22110.22110.33222
"""
atoms = [tuple(map(int, s.replace(".", ""))) for s in catalog.split()]
N = len(atoms)
assert N == len(set(atoms)) == 44

def flag(p):
    return p[10], (p[:5], p[5:10], tuple(p[10]-x for x in p[10:][::-1]))

def euler(f, g):
    n, A = f
    m, B = g
    return n*m + sum(x*(y-z) for a,b in zip(A,B)
                     for x,y,z in zip(a,b,(m,)+b[:-1]))

F = list(map(flag, atoms))
# Reverse all arrows for an independent traversal of the ear frontier.
E = [[int(i == j)-euler(F[j], F[i]) for j in range(N)] for i in range(N)]
assert all(x in (0,1,2) for a in E for x in a) and all(E[i][i]==0 for i in range(N))
out = [sum(1<<j for j,x in enumerate(a) if x) for a in E]
inc = [sum(1<<j for j in range(N) if E[j][i]) for i in range(N)]
dbl = [sum(1<<j for j,x in enumerate(a) if x==2) for a in E]

def ids(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b

@cache
def rank(S):
    return 1-S.bit_count()+sum((out[i]&S).bit_count()+(dbl[i]&S).bit_count()
                               for i in ids(S))

def ears(S):
    first = last = 0
    for i in ids(S):
        first |= out[i]
        last |= inc[i]
    first &= ~S
    stack = [(i, 1<<i, S|first) for i in ids(first)]
    while stack:
        i,P,blocked = stack.pop()
        if last & (1<<i):
            yield P
        else:
            stack.extend((j,P|(1<<j),blocked|out[i]) for j in ids(out[i]&~blocked))

cycles = set()
for i in range(N):
    root = 1<<i
    for P in ears(root):
        S = root|P
        if all((out[j]&S).bit_count()==1 for j in ids(S)):
            cycles.add(S)
low = {S for S in cycles if rank(S)<=2}
high = cycles-low
stack = list(low)
while stack:
    S = stack.pop()
    for P in ears(S):
        H = S|P
        if rank(H)>=3:
            high.add(H)
        elif H not in low:
            low.add(H)
            stack.append(H)

def minimal(S):
    H = (S-1)&S
    while H:
        if H in high:
            return False
        H = (H-1)&S
    return True

front = {S for S in high if minimal(S)}
print("Reverse traversal: cycles, rank-1, rank-2, minimal rank>=3:",
      len(cycles), sum(rank(S)==1 for S in low), sum(rank(S)==2 for S in low), len(front),
      flush=True)
assert (len(cycles),len(low),len(front)) == (493,4600,25801)

@cache
def boundary(S):
    return tuple(map(sum,zip(*(atoms[i] for i in ids(S)))))

tests = defaultdict(set)
for S in front:
    tests["high"].add(boundary(S))
for S in low:
    p = boundary(S)
    if rank(S)==1:
        for m in (1,2,3):
            tests[f"cycle_times_{m}"].add(tuple(m*x for x in p))
        continue
    tests["rank2"].add(p)
    # A vertex is on the shared return path iff deleting it destroys
    # every directed cycle, including either choice of a parallel arrow.
    D = 0
    for v in ids(S):
        H = S ^ (1<<v)
        while H:
            sources = sum(1<<w for w in ids(H) if not inc[w]&H)
            if not sources:
                break
            H ^= sources
        if H==0:
            D |= 1<<v
    assert D
    tests["double_shared"].add(tuple(x+y for x,y in zip(p,boundary(D))))

@cache
def kostka(shape, weights):
    if not weights:
        return int(not shape)
    if len(shape)>len(weights) or sum(shape)!=sum(weights):
        return 0
    if any(sum(shape[:j])<sum(weights[:j]) for j in range(1,len(weights)+1)):
        return 0
    if len(weights)==1:
        return 1
    # Designate the most frequent letter as the largest, by symmetry.
    # Removing its horizontal strip gives an interlacing partition.
    h = weights[0]
    target = sum(shape)-h
    total = 0
    for rho in product(*(range(y,x+1) for x,y in zip(shape,shape[1:]+(0,)))):
        if sum(rho)==target:
            total += kostka(tuple(x for x in rho if x),weights[1:])
    return total

perms = [(w,(-1)**sum(w[i]>w[j] for i in range(5) for j in range(i+1,5)))
         for w in permutations(range(5))]
@cache
def lr(p):
    a,b,v = p[:5],p[5:10],p[10:]
    if sum(a)<sum(b):
        a,b = b,a
    A = tuple(x+4-i for i,x in enumerate(a))
    V = tuple(x+4-i for i,x in enumerate(v))
    shape = tuple(x for x in b if x)
    ans = 0
    for w,sign in perms:
        if any(V[i]<A[w[i]] for i in range(5)):
            continue
        wt = sorted((V[i]-A[w[i]] for i in range(5)),reverse=True)
        ans += sign*kostka(shape,tuple(x for x in wt if x))
    return ans

assert all(lr(p)==1 for p in atoms)
seed = (4,2,0,0,0,3,2,1,1,0,6,3,2,1,1)
assert lr(seed)==3
expected = {"high":4,"double_shared":4,"cycle_times_1":2,
            "cycle_times_2":3,"cycle_times_3":4,"rank2":3}
for name,ps in sorted(tests.items()):
    hist = Counter(lr(p) for p in ps)
    print(name, "distinct boundaries",len(ps),"uncapped exact histogram",sorted(hist.items()),
          flush=True)
    assert min(hist)>=expected[name]
alltests = sorted(set.union(*tests.values()))
digest = sha256()
for p in alltests:
    digest.update((",".join(map(str,p))+":"+str(lr(p))+"\n").encode("ascii"))
print("All distinct boundary/count records:",len(alltests),"SHA-256:",digest.hexdigest())
```
