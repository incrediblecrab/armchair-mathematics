```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def canonical(words):
    return tuple(sorted(min(w, w[::-1]) for w in words))

def marked_paths():
    out = set()
    for a in range(1, 15):
        for b in range(a, 16-a):
            c = 16-a-b
            if c < b:
                continue
            for starts in product(range(2), repeat=3):
                ws = tuple(''.join('rc'[(s+j)%2] for j in range(n))
                           for s,n in zip(starts,(a,b,c)))
                if sum(w.count('r') for w in ws) != 8:
                    continue
                for i,w in enumerate(ws):
                    for j,ch in enumerate(w):
                        if ch != 'r':
                            continue
                        for k,v in enumerate(ws):
                            for l,dh in enumerate(v):
                                if dh != 'c' or (i == k and abs(j-l) == 1):
                                    continue
                                t = [list(p) for p in ws]
                                t[i][j],t[k][l] = 'R','C'
                                out.add(canonical(tuple(map(''.join,t))))
    return sorted(out)

pc = int.bit_count
def prepare(words):
    cnt = [0,0]
    g = [None,None]
    E = []
    for w in words:
        seq = []
        for ch in w:
            side = int(ch.lower() == 'c')
            if ch.isupper():
                g[side] = cnt[side]
            seq.append(cnt[side])
            cnt[side] += 1
        for j,(a,b) in enumerate(zip(seq,seq[1:])):
            E.append((a,b) if w[j].lower() == 'r' else (b,a))
    fixed = E+[tuple(g),(8,8),(9,9)]
    opts = []
    supported = 0
    for side in range(2):
        es = [(b,a) for a,b in E] if side else E
        B = [0]*8
        for r,c in es+[(g[side],g[1-side])]:
            B[r] |= 1<<c
        for U in range(1,256):
            I = tuple(i for i in range(8) if U>>i&1)
            union = unique = 0
            for i in I:
                unique = (unique & ~B[i]) | (B[i] & ~union)
                union |= B[i]
            p = len(I)+3-pc(union)
            d = [5-pc(B[i]) for i in I]
            if not max(max(d),len(I)-int(g[side] in I)) <= p <= 7:
                continue
            if sum(d) > 4*p-max(0,p-5):
                continue
            hits = sum(1<<j for j,(r,c) in enumerate(es) if r in I and unique>>c&1)
            if hits:
                opts.append((side,I,p,hits))
                supported |= hits
    return words,E,g,fixed,opts,pc(supported)

pop = np.array([pc(i) for i in range(1<<15)], dtype=np.int16)
tested = (pop >= 1) & (pop <= 12)
def expansion(rows):
    N = np.zeros(1<<15, dtype=np.int32)
    for i,m in enumerate(rows):
        b = 1<<i
        N[b:2*b] = N[:b] | m
    bad = np.flatnonzero(tested & (pop[N] < pop+3))
    return N,bad

def certificate(rows,match,E):
    inv = [match.index(c) for c in range(15)]
    D = [sum(1<<inv[c] for c in range(15) if c != match[r] and m>>c&1)
         for r,m in enumerate(rows)]
    H = [(r,inv[c]) for r,c in E]
    assert H == [(r,inv[c]) for r,c in E if r != inv[c]]
    indeg = [sum(m>>i&1 for m in D) for i in range(15)]
    assert set(H) == {(r,v) for r in range(15) for v in range(15)
                      if D[r]>>v&1 and pc(D[r])>3 and indeg[v]>3}
    assert not any(pc(m)==indeg[i]==3 for i,m in enumerate(D))
    def reach(A,r,allowed):
        seen = front = 1<<r
        while front:
            x = front & -front
            new = A[x.bit_length()-1] & allowed & ~seen
            front = (front^x) | new
            seen |= new
        return seen
    T = [sum(1<<r for r,m in enumerate(D) if m>>v&1) for v in range(15)]
    checks = Counter()
    seps = {}
    for size in range(3):
        for S in combinations(range(15),size):
            allowed = 32767 ^ sum(1<<i for i in S)
            r = (allowed & -allowed).bit_length()-1
            assert reach(D,r,allowed) == reach(T,r,allowed) == allowed
            checks[size] += 1
            if size == 2:
                for r,v in H:
                    if (r,v) in seps or r in S or v in S:
                        continue
                    A = D.copy()
                    A[r] ^= 1<<v
                    if not reach(A,r,allowed)>>v & 1:
                        seps[r,v] = S
    return D,dict(checks),seps

def solve(data,target,deadline):
    words,E,g,fixed,opts,upper = data
    pool = IDPool()
    C = []
    B = {(r,c):pool.id() for r in range(15) for c in range(15)
         if (r<8) != (c<8)}
    def exact(lits,n):
        C.extend(CardEnc.equals(lits=lits,bound=n,vpool=pool).clauses)
    for i in range(15):
        exact([v for (r,c),v in B.items() if r==i],
              (5 if i<8 else 4)-sum(r==i for r,c in fixed))
        exact([v for (r,c),v in B.items() if c==i],
              (5 if i<8 else 4)-sum(c==i for r,c in fixed))
    M = {(r,c):pool.id() for r,c in B if r != g[0] and c != g[1]}
    for e,v in M.items():
        C.append([-v,B[e]])
    for i in range(15):
        groups = []
        if i != g[0]:
            groups.append([v for (r,c),v in M.items() if r==i])
        if i != g[1]:
            groups.append([v for (r,c),v in M.items() if c==i])
        for group in groups:
            C.append(group)
            C.extend([-v,-w] for v,w in combinations(group,2))
    hits = [[] for _ in E]
    for side,I,p,mask in opts:
        w = pool.id()
        for j in range(13):
            if mask>>j&1:
                hits[j].append(w)
        if p < 7:
            used = []
            for l in range(8,15):
                z = pool.id()
                used.append(z)
                for i in I:
                    C.append([-B[(l,i) if side else (i,l)],z])
            C.extend([-w]+[-z for z in group] for group in combinations(used,p+1))
    flags = []
    for group in hits:
        if group:
            f = pool.id()
            flags.append(f)
            C.append([-f]+group)
    C.extend(CardEnc.atleast(lits=flags,bound=target,vpool=pool).clauses)
    rounds = 0
    with Solver(name='g4',bootstrap_with=C) as s:
        while monotonic()<deadline:
            s.conf_budget(30000)
            res = s.solve_limited()
            if res is None:
                continue
            if not res:
                return 'unsat',rounds,None
            rounds += 1
            true = set(v for v in s.get_model() if v>0)
            rows = [0]*15
            for r,c in fixed+[e for e,v in B.items() if v in true]:
                rows[r] |= 1<<c
            N,bad = expansion(rows)
            if not len(bad):
                mat = dict([tuple(g)]+[e for e,v in M.items() if v in true])
                match = [mat[r] for r in range(15)]
                D,checks,seps = certificate(rows,match,E)
                assert len(seps) >= target
                return 'sat',rounds,(words,rows,match,D,checks,seps)
            cuts = set()
            for u in bad:
                U,nb = int(u),int(N[u])
                cuts.add(tuple(v for (r,c),v in B.items() if U>>r&1 and not nb>>c&1))
                if len(cuts) == 50:
                    break
            for cut in sorted(cuts):
                s.add_clause(cut)
    return 'unknown',rounds,None

deadline = monotonic()+235
cases = [prepare(w) for w in marked_paths()]
assert len(cases)==1062 and max(d[-1] for d in cases)==4
print("exact expansion sets per accepted matrix:",int(tested.sum()),flush=True)
for target in (4,3,2,1):
    stats = Counter()
    rounds = 0
    found = None
    eligible = sorted((d for d in cases if d[-1]>=target),
                      key=lambda d:(len(d[-2]),d[0]))
    for d in eligible:
        if monotonic()>=deadline:
            break
        status,n,found = solve(d,target,deadline)
        stats[status] += 1
        rounds += n
        if found:
            break
    print("target, eligible, outcomes, matrix models:",target,len(eligible),dict(stats),rounds,
          flush=True)
    if found:
        for label,value in zip(("marked paths","augmented row masks","matched columns by row",
                                "digraph successor masks","strong deletion checks by size",
                                "critical heavy arc -> separator"),found):
            print(label,value,flush=True)
        break
    if monotonic()>=deadline:
        break
```
