```python
from itertools import product, combinations_with_replacement
from collections import Counter
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

F = list(product(range(3), repeat=2))
Z = F[1:]
W = [tuple((a*x+b*y)%3 for x,y in Z) for a,b in F]

# Exactly three terms per coordinate, with completely arbitrary signs and tags.
# Take one projected-zero piece from each coordinate: the entire triple if
# pure in sign, otherwise one opposite pair. Enumerate all coarse profiles.
types = list(product((2,3),range(3)))
extras = list(combinations_with_replacement(range(3),5))
def support(terms):
    A = {(0,0)}
    for l,h in terms:
        A |= {(i+l,(t+h)%3) for i,t in A}
    return A
Q = [support([(1,b) for b in B]) for B in extras]
total = bad = 0
unresolved = Counter()
fail_shapes = Counter()
for I in combinations_with_replacement(range(6),8):
    pieces = [types[j] for j in I]
    A = support(pieces)
    assert any(i==12 for i,h in A)
    for B,E in zip(extras,Q):
        total += 1
        if any((15-i,(-t)%3) in A for i,t in E):
            continue
        bad += 1
        v = sum(l==3 and h!=0 for l,h in pieces)
        fail_shapes[sum(l==2 for l,h in pieces),v] += 1
        if v < 2:
            unresolved[tuple(pieces),B] += 1
print("three terms/coordinate: profiles x extras",total,
      "not settled by eight disjoint pieces alone",bad,
      "by (#mixed coords,#pure triples with nonzero tag)",sorted(fail_shapes.items()),
      "unresolved",len(unresolved),list(unresolved)[:2],flush=True)

# Check the fallback facts without assumptions on orientation or mixture.
# For two pure triples with nonzero total tag, select a word nonzero on both.
# At either coordinate its required 1- or 2-subsets have >=2 different tags;
# their sumset is all F3. Other coordinates can first realize the six nonzero
# entries with 1 or 2 terms each. Each zero entry allows a skip or a piece of
# length 2 or 3. Reach [10,15], then fill with extras of the necessary length.
assert all(any(w[i] and w[j] for w in W) for i in range(8) for j in range(i))
assert all(any(10<=l+i*a+j*b<=15 for i,j in product(range(2),repeat=2))
           for l in range(6,13) for a,b in product((2,3),repeat=2))
assert all(len({sum(t for i,t in enumerate(T) if mask>>i&1)%3
                for mask in range(8) if mask.bit_count()==k}) >= 2
           for T in product(range(3),repeat=3) if sum(T)%3 for k in (1,2))
print("three-per-coordinate fallback checks passed",flush=True)

# Separate exact decision problem for ALL signed multiplicities of total 24:
# is it possible even to omit projected length 12, ignoring the tags?
# Unary variable x[i,j] means >=j copies of signed type i. No count can
# exceed 11 in a 12-free template. Emit one clause per projected 12-pattern.
def var(i,j): return i*11+j
fixed = []
for i in range(16):
    for j in range(2,12):
        fixed.append([-var(i,j),var(i,j-1)])
# GL(2,3) on the indices and global sign reversal move a maximum to type 0.
for i in range(1,16):
    for j in range(1,12):
        fixed.append([-var(i,j),var(0,j)])
fixed.append([var(0,2)])
card = CardEnc.atleast(lits=list(range(1,177)),bound=24,top_id=176,
                      encoding=EncType.seqcounter)
clauses = fixed + card.clauses
opts = [[(p,n,p+n) for p in range(12) for n in range(12)
         if p+n<=12 and (p-n)%3==r] for r in range(3)]
npatterns = 0
def emit(w,i,left,cl):
    global npatterns
    if i==8:
        if left==0:
            clauses.append(cl)
            npatterns+=1
        return
    for p,n,l in opts[w[i]]:
        if l<=left and (i<7 or l==left):
            emit(w,i+1,left-l,cl+([-var(2*i,p)] if p else [])+
                                ([-var(2*i+1,n)] if n else []))
for w in W:
    emit(w,0,12,[])
print("projected length-12 forbidden patterns (counts capped at 11):",npatterns,flush=True)
with Solver(name="cadical195",bootstrap_with=clauses) as sol:
    # Conflict budget bounds a potentially difficult exhaustive search.
    sol.conf_budget(600000)
    ans = sol.solve_limited()
    print("exists 24-term template lacking projected length 12?",ans,flush=True)
    if ans:
        model = set(sol.get_model())
        print("projected 12-free counts (+,-) by coordinate:",
              [tuple(sum(var(2*i+s,j) in model for j in range(1,12))
                     for s in range(2)) for i in range(8)])
    print("SAT statistics",sol.accum_stats())
```
