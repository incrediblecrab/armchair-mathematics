```python
from itertools import product
from math import comb, prod
from functools import lru_cache
from collections import defaultdict
from pysat.solvers import Solver

U, Q = 511, 15
weights = (252, 224, 189, 144, 84)
probes = [s for s in range(512) if s.bit_count() <= 4]

def sub(m):
    t = m
    while True:
        yield t
        if not t:
            return
        t = (t-1) & m

def direct(B):
    B = set(B)
    assert all(not any(y in B for y in sub(x) if y != x) for x in B)
    h, t, exceptional = [0]*5, 0, []
    for s in probes:
        k = s.bit_count()
        if len({x & s for x in B}) == 1 << k:
            h[k] += 1
            if k == 4 and s not in B and (U ^ s) not in B:
                t += 1
                exceptional.append(s)
    return sum(x*y for x,y in zip(weights,h))-252*len(B)-42*t, h, t, exceptional

roots = []
for a in range(3):
    R = (1 << a)-1
    for i in range(a+1):
        for j in range(5-a):
            k = 4-i-j
            if 0 <= k <= 5 and i+j < 4:
                S = ((1<<i)-1) | (((1<<j)-1)<<a) | (((1<<k)-1)<<4)
                roots.append((a,i,j,S))
print("root counts:", [sum(r[0]==a for r in roots) for a in range(3)], flush=True)

# Exhaust all antichains invariant under permutations of each of R, Q\R, [9]\Q.
# Each profile is a Boolean choice of a whole orbit, not a single member.
for a in range(3):
    R = (1<<a)-1
    m = (a,4-a,5)
    prof = list(product(*(range(v+1) for v in m)))
    def profile(x):
        return ((x&R).bit_count(), (x&(Q^R)).bit_count(), (x&(U^Q)).bit_count())
    mult = [prod(comb(v,u) for v,u in zip(m,f)) for f in prof]
    ps = [s for s in prof if sum(s)<=4]
    event = {}
    need = {}
    for s in ps:
        mask = 0
        for z in product(*(range(v+1) for v in s)):
            bit = 1 << len(event)
            event[s,z] = bit
            mask |= bit
        need[s] = mask
    coverage = [sum(b for (s,z),b in event.items()
                    if all(z[l]<=f[l]<=z[l]+m[l]-s[l] for l in range(3))) for f in prof]
    indices = {f:k for k,f in enumerate(prof)}
    pair = {s:(1<<indices[s]) | (1<<indices[tuple(v-u for v,u in zip(m,s))])
            for s in ps if sum(s)==4}
    later = [sum(1<<j for j,g in enumerate(prof) if j>k and
                 not all(u<=v for u,v in zip(f,g)) and not all(u>=v for u,v in zip(f,g)))
             for k,f in enumerate(prof)]
    stats = {(i,j):[0,None] for aa,i,j,S in roots if aa==a}
    total = [0]
    best = [None,None]
    def visit(avail, chosen, seen, size):
        total[0] += 1
        sh = [s for s in ps if seen & need[s] == need[s]]
        exc = [s for s in sh if s in pair and not (chosen & pair[s])]
        if exc:
            value = (sum(weights[sum(s)]*mult[indices[s]] for s in sh)
                     -252*size-42*sum(mult[indices[s]] for s in exc))
            for i,j,k in exc:
                row = stats[i,j]
                row[0] += 1
                if row[1] is None or value < row[1]:
                    row[1] = value
            if best[0] is None or value < best[0]:
                best[:] = value,chosen
        while avail:
            b = avail & -avail
            avail ^= b
            k = b.bit_length()-1
            visit(avail & later[k],chosen|b,seen|coverage[k],size+mult[k])
    visit(sum(1<<k for k,f in enumerate(prof) if f[:2]!=(a,0)),0,0,0)
    print("orbit-union a,total,(i,j):(eligible,min scaled slack):",a,total[0],stats,flush=True)
    if best[0] is not None:
        B = [x for x in range(512) if best[1] >> indices[profile(x)] & 1]
        val,h,t,_ = direct(B)
        assert val == best[0] and all(x&Q != R for x in B)
        print("best direct:", a,len(B),h,t,val,
              "profiles",[f for k,f in enumerate(prof) if best[1]>>k&1],flush=True)

# Unrestricted Boolean feasibility. The same base CNF is used in each root.
# Shattered four-sets cost 42, plus another 42 exactly when represented.
cnf = []
nv = 512
def var():
    global nv
    nv += 1
    return nv
def gate_or(xs):
    y = var()
    cnf.extend([[-x,y] for x in xs])
    cnf.append([-y,*xs])
    return y
def gate_and(xs):
    return -gate_or([-x for x in xs])
@lru_cache(None)
def hit(s,r):
    if s == U:
        return r+1
    b = (U^s) & -(U^s)
    return gate_or([hit(s|b,r),hit(s|b,r|b)])
for x in range(512):
    cnf.extend([[-(x+1),-(y+1)] for y in sub(x) if y!=x])
terms = [(-(x+1),252) for x in range(512)]
shvar = {}
for s in probes:
    h = shvar[s] = gate_and([hit(s,r) for r in sub(s)])
    if s.bit_count() < 4:
        terms.append((h,weights[s.bit_count()]))
    else:
        p = gate_or([s+1,(U^s)+1])
        terms.extend([(h,42),(gate_and([h,p]),42)])

# Exact unsigned bit-heap adder; literals may be signed.
cols = defaultdict(list)
for x,w in terms:
    for j in range(w.bit_length()):
        if w>>j & 1:
            cols[j].append(x)
def add(xs):
    y,c = var(),var()
    for vals in product((0,1), repeat=len(xs)):
        prefix = [-x if b else x for x,b in zip(xs,vals)]
        cnf.append(prefix+[y if sum(vals)%2 else -y])
    if len(xs)==3:
        a,b,d = xs
        for p,q in ((a,b),(a,d),(b,d)):
            cnf.extend([[-p,-q,c],[p,q,-c]])
    else:
        a,b = xs
        cnf.extend([[-a,-b,c],[a,-c],[b,-c]])
    return y,c
digits = {}
j = 0
while j <= max(cols):
    col = cols[j]
    while len(col)>1:
        xs = [col.pop() for _ in range(min(3,len(col)))]
        y,c = add(xs)
        col.append(y)
        cols[j+1].append(c)
    if col:
        digits[j] = col[0]
    j += 1
limit = 252*512-1
for j,y in digits.items():
    if not (limit>>j & 1):
        cnf.append([-y]+[-z for k,z in digits.items() if k>j and limit>>k&1])
print("unrestricted CNF variables,clauses:",nv,len(cnf),flush=True)
with Solver(name="g4",bootstrap_with=cnf) as solver:
    for a,i,j,S in roots:
        R = (1<<a)-1
        assumptions = [-hit(Q,R),-(S+1),-((U^S)+1),shvar[S]]
        solver.conf_budget(350)
        result = solver.solve_limited(assumptions=assumptions)
        if result is True:
            pos = set(v for v in solver.get_model() if v>0)
            B = [x for x in range(512) if x+1 in pos]
            val,h,t,exc = direct(B)
            assert val<0 and S in exc and all(x&Q!=R for x in B)
            print("COUNTEREXAMPLE TO CREDIT:",(a,i,j),B,len(B),h,t,val,flush=True)
            break
        print("unrestricted root",(a,i,j),
              "UNKNOWN" if result is None else "UNSAT awaiting proof check",flush=True)
```
