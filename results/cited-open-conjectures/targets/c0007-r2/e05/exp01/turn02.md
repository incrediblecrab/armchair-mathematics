```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

n = 25
V = range(1, n + 1)
p = IDPool()
C = []
E = {ij: p.id() for ij in combinations(V, 2)}
F = p.id()
C.append([-F])

def gate(op, *xs):
    if op == 'or':
        xs = tuple(x for x in xs if x != F)
        if not xs: return F
    elif F in xs:
        return F
    if len(xs) == 1: return xs[0]
    z = p.id()
    if op == 'or':
        C.append([-z, *xs])
        C.extend([[z, -x] for x in xs])
    else:
        C.append([z, *(-x for x in xs)])
        C.extend([[-z, x] for x in xs])
    return z

def atmost(xs, k):
    if len(xs) > k:
        C.extend(CardEnc.atmost(xs, bound=k, vpool=p).clauses)

def exactly(xs, k):
    atmost(xs, k)
    atmost([-x for x in xs], len(xs)-k)

# Exact middle-edge obstruction, in O(n^2) gates.
L, R, U, S = {}, {}, {}, {}
for j in V:
    t = F
    for i in range(1,j):
        L[i,j], t = t, gate('or', t, E[i,j])
for i in V:
    t = F
    for j in range(i+1,n+1):
        R[i,j], t = t, gate('or', t, E[i,j])
for i in V:
    t = F
    for j in range(n,i,-1):
        U[i,j], t = t, gate('or', t, gate('and', E[i,j], L[i,j]))
for j in V:
    t = F
    for i in range(j-1,0,-1):
        S[i,j], t = t, gate('or', t, gate('and', E[i,j], R[i,j]))
for ij,x in E.items():
    C.append([-x,-U[ij],-S[ij]])

# Peel either endpoint of the remaining forbidden path. The outer sweeps
# alternate min-in-column / max-in-row; the inner sweeps alternate
# min-in-row / max-in-column, independently of the outer sweeps.
# For EVERY four-letter schedule the 90 slots partition the blue edges
# if there is no AP6. Thus each schedule separately has <=1 vacancy.
slots = {}
def rec(A, word='', prior=F):
    if len(word) == 4:
        C.extend([[-x] for x in A.values()])
        return
    for h in 'OI':
        w = word+h
        odd = word.count(h)%2 == 0
        col = odd if h=='O' else not odd
        groups = {}
        for ij in A:
            groups.setdefault(ij[int(col)], []).append(ij)
        B, T = {}, {}
        for v, pairs in sorted(groups.items()):
            prev = F
            for ij in sorted(pairs, reverse=not odd):
                if prev != F:
                    B[ij] = gate('and', prev, A[ij])
                prev = gate('or', prev, A[ij])
            T[v] = prev
        assert len(T) == n-len(w)
        slots[w] = T
        missing = [-x for x in T.values()]
        atmost(missing + ([prior] if prior != F else []), 1)
        rec(B, w, gate('or', prior, *missing))
rec(E)

# Blue degree = 7 + deficit; the sum of deficits is 3 or 5. Encode the
# small global deficit too, not just 25 independent degree bounds.
D = []
for i in V:
    xs = [x for ij,x in E.items() if i in ij]
    extra = [p.id() for _ in range(5)]
    # deg(i) + (5 - number of true extras) = 12.
    exactly(xs + [-v for v in extra], 12)
    C.extend([[-b,a] for a,b in zip(extra,extra[1:])])
    D.extend(extra)
atmost(D,5)
mode211 = p.id()
k0 = len(C)
atmost(D,3)
for c in C[k0:]: c.append(-mode211)
C.extend([[E[ij] for ij in combinations(q,2)] for q in combinations(V,5)])

def templates():
    ans = []
    perms = list(permutations(range(4)))
    maps = [[sum((1<<perm[j]) for j in range(4) if m&(1<<j))
             for m in range(16)] for perm in perms]
    heavy = [i for i in range(1,16) if i.bit_count()>1]
    for sizes in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        singles = tuple(1<<j for j in range(4) for _ in range(sizes[j]))
        orbit = set()
        for H in combinations_with_replacement(heavy,21-len(singles)):
            if any(sum(bool(m&(1<<j)) for m in H)!=7-sizes[j] for j in range(4)):
                continue
            orbit.add(min(tuple(sorted(t[m] for m in singles+H)) for t in maps))
        ans.extend(sorted(orbit))
    return ans

ss = templates()
assert len(ss)==18
assert [''.join('%x'%m for m in ss[i]) for i in (7,11,15)] == [
    '111122223444458889ace','11112222344445889aacc','111122223444568889acc']

def add_template(seq):
    # One type at each position. Four root flags plus four incidence bits
    # suffice to channel all root-to-outsider edge colours.
    M = Counter(seq+(16,17,18,19))
    Y = {(i,t):p.id() for i in V for t in M}
    for i in V: exactly([Y[i,t] for t in M],1)
    for t,k in M.items(): exactly([Y[i,t] for i in V],k)
    bit = {(i,j):gate('or',*(Y[i,t] for t in M if t<16 and t&(1<<j)))
           for i in V for j in range(4)}
    for (i,j),x in E.items():
        for h in range(4):
            for a,b in [(i,j),(j,i)]:
                y,z = Y[a,16+h],bit[b,h]
                C.extend([[-y,-z,x],[-y,z,-x]])
            C.append([-Y[i,1<<h],-Y[j,1<<h],x])

outer = {(r,v):x for r in range(1,5) for v,x in slots['O'*r].items()}
inner = {(r,v):x for r in range(1,5) for v,x in slots['I'*r].items()}
def assumptions(T,key):
    return [(-x if k==key else x) for k,x in T.items()]

def verify(model, e, tid):
    pos = set(x for x in model if x>0)
    B = {ij for ij,x in E.items() if x in pos}
    mask = sum(1<<k for k,ij in enumerate(E) if ij not in B)
    K = sum(all(ij not in B for ij in combinations(q,2)) for q in combinations(V,5))
    P = sum(all(ij in B for ij in ((a,f),(b,f),(b,h),(c,h),(c,d)))
            for a,b,c,d,h,f in combinations(V,6))
    assert mask.bit_count()==e and K==P==0
    print('VERIFIED',e,tid,hex(mask),'red K5:',K,'blue AP6:',P,flush=True)
    raise SystemExit

base_len = len(C)
start = monotonic()
print('mixed-sweep base',p.top,base_len,flush=True)
# First find certifiably impossible slot PAIRS by unit propagation without
# template restrictions. A UP rejection needs no learned clauses to replay.
pairs = {}
with Glucose4(bootstrap_with=C) as sol:
    count = Counter()
    for ko in outer:
        a = [mode211]+assumptions(outer,ko)
        if not sol.propagate(assumptions=a)[0]:
            count['outer UP']+=1
            pairs[ko]=[]
            continue
        survive = [ki for ki in inner if sol.propagate(assumptions=a+assumptions(inner,ki))[0]]
        pairs[ko] = survive
        count['paired UP'] += len(inner)-len(survive)
        count['paired open'] += len(survive)
    print('template-independent 211',dict(count),flush=True)
    print('nonempty outer branches: (round,position): number of inner holes',
          {k:len(v) for k,v in pairs.items() if v},flush=True)
    print('210 all-full UP-consistent:',
          sol.propagate(assumptions=[-mode211]+assumptions(outer,None)+assumptions(inner,None))[0],
          flush=True)

for e,tids in [(211,[7,11,15]),(210,[3,4,7,8,9,11,14,15])]:
    for tid in tids:
        del C[base_len:]
        add_template(ss[tid])
        with Glucose4(bootstrap_with=C) as sol:
            tally = Counter()
            closed = []
            jobs = sorted((ko for ko in pairs if pairs[ko]),
                          key=lambda k:(len(pairs[k]),k)) if e==211 else [None]
            deadline = min(start+278, monotonic()+(36 if e==211 else 16))
            for ko in jobs:
                a = [mode211 if e==211 else -mode211]+assumptions(outer,ko)
                if e==210: a += assumptions(inner,None)
                if e==211 and len(pairs[ko])==1:
                    a += assumptions(inner,pairs[ko][0])
                sol.conf_budget(1400 if e==211 else 19000)
                ans = sol.solve_limited(assumptions=a)
                tally[str(ans)]+=1
                if ans is False: closed.append(ko)
                if ans is True: verify(sol.get_model(),e,tid)
                if monotonic()>deadline: break
            print('e,template',e,tid,'statuses',dict(tally),'UNSAT outer labels',closed,
                  'conflicts',sol.accum_stats()['conflicts'],'sec',round(monotonic()-start,1),flush=True)
        if monotonic()>start+278: break
    if monotonic()>start+278: break
```
