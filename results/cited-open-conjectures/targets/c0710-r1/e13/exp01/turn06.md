```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver

F = 2047
best = [0,888,1806,914,1108,684,1992,358,734,1460,408,1594,1250]
def norm(x):
    return x ^ F if x & 1 else x
def rot(x, j):
    return ((x << j) | (x >> (11-j))) & F
mask = sum(1 << i for i in (1,3,4,5,9))
pal = [0] + [norm(rot(mask,j)) for j in range(11)]

cuts = [s for s in range(2048) if s.bit_count() in (4,5)]
M = len(cuts)
U = (1 << M)-1
# Low half: small side; high half: large side. Four-column sides
# necessarily have >=2 colliding pairs in every 13-row completion.
forced = sum(1 << j for j,s in enumerate(cuts) if s.bit_count() == 4)
edges = {}
for d in range(0,2048,2):
    b = 0
    for j,s in enumerate(cuts):
        t = F ^ s
        if d & s in (0,s):
            b |= 1 << j
        if d & t in (0,t):
            b |= 1 << (M+j)
    edges[d] = b

def add(a,b,t):
    return a|t, b|(a&t)
def invalid(b):
    return bool(b & (b>>M))
def stats(rows):
    a,b = 0,forced
    for x,y in combinations(rows,2):
        a,b = add(a,b,edges[x^y])
    return a,b

for tag,rows in [('Paley',pal),('defect-four',best)]:
    dist = Counter(min((x^y).bit_count(),11-(x^y).bit_count())
                   for x,y in combinations(rows,2))
    ortho = [0]*(len(rows)+1)
    for k in range(2,len(rows)+1):
        ortho[k] = sum(all((x^y).bit_count() in (5,6)
                           for x,y in combinations(z,2)) for z in combinations(rows,k))
    a,b = stats(rows)
    bad = b & (b>>M)
    print(tag,"folded distances",sorted(dist.items()),"orthogonal cliques",
          [(k,n) for k,n in enumerate(ortho) if n],
          "violating small sides", [s for j,s in enumerate(cuts) if bad>>j&1])

# Full compatibility graph for extensions of a seed. Membership of a
# k-clique is necessary but not sufficient; check each proposed clique
# on all cuts and learn a clause from two colliding pairs on each side.
def complete(seed, until):
    a,b = stats(seed)
    if invalid(b):
        return "invalid",0,0,None
    cand,incs = [],[]
    for x in range(0,2048,2):
        if x in seed:
            continue
        p,q = 0,0
        for y in seed:
            p,q = add(p,q,edges[x^y])
        if not invalid(b|q|(a&p)):
            cand.append(x)
            incs.append((p,q))
    k,n = 13-len(seed),len(cand)
    if n < k:
        return "too few",n,0,None
    from pysat.card import CardEnc,EncType
    cards = CardEnc.equals(range(1,n+1),bound=k,encoding=EncType.seqcounter)
    with Solver(name='g4', bootstrap_with=cards.clauses) as sat:
        for i,(p,q) in enumerate(incs):
            aa,bb = a|p,b|q|(a&p)
            for j in range(i):
                t,w = incs[j]
                if invalid(bb|w|(aa&t)|((aa|t)&edges[cand[i]^cand[j]])):
                    sat.add_clause([-i-1,-j-1])
        calls = 0
        while monotonic()<until:
            sat.conf_budget(3000)
            res = sat.solve_limited()
            if res is None:
                continue
            if res is False:
                return "restricted UNSAT",n,calls,None
            ids = [v for v in sat.get_model() if 1<=v<=n]
            rows = seed+[cand[i-1] for i in ids]
            assert len(rows)==13
            _,bb = stats(rows)
            bad = bb & (bb>>M)
            if not bad:
                return "SAT",n,calls,rows
            calls += 1
            es = [(x^y, frozenset(ids[i-len(seed)] for i in (u,v) if i>=len(seed)))
                  for (u,x),(v,y) in combinations(enumerate(rows),2)]
            learned = set()
            while bad:
                bit = bad & -bad
                bad ^= bit
                s = cuts[bit.bit_length()-1]
                supp = set()
                for t in (s,F^s):
                    if t.bit_count()==4:
                        continue
                    e = [vs for d,vs in es if d&t in (0,t)]
                    supp.update(min((p|q for p,q in combinations(e,2)),key=len))
                cl = tuple(sorted(supp))
                assert len(cl)>=3
                if cl not in learned:
                    learned.add(cl)
                    sat.add_clause([-v for v in cl])
        return "cutoff",n,calls,None

# The affine group j -> a*j+b, a a quadratic residue, preserves
# the seed construction. Use only its explicitly verified symmetries.
autos = []
for a in (1,3,4,5,9):
    for b in range(11):
        def move(w):
            return norm(sum(((w>>j)&1) << ((a*j+b)%11) for j in range(11)))
        pm = [pal.index(move(x)) for x in pal]
        assert len(set(pm))==12
        autos.append(pm)
end = monotonic()+228
witness = None
for source,rr,ks in [('Paley',pal,[10,9,8,7]),('defect-four',best,[10,9,8])]:
    for k in ks:
        seen = set()
        seeds = []
        for inds in combinations(range(len(rr)),k):
            if inds in seen:
                continue
            if source=='Paley':
                seen.update(tuple(sorted(pm[i] for i in inds)) for pm in autos)
            seeds.append([rr[i] for i in inds])
        tally = Counter()
        calls = 0
        maxcand = 0
        for seed in seeds:
            if monotonic()>=end:
                break
            status,n,c,witness = complete(seed,min(end,monotonic()+3.5))
            tally[status] += 1
            calls += c
            maxcand = max(maxcand,n)
            if witness is not None:
                break
        print(source,k,"seeds",len(seeds),"results",sorted(tally.items()),
              "max candidates",maxcand,"lazy SAT models rejected",calls,flush=True)
        if witness is not None or monotonic()>=end:
            break
    if witness is not None or monotonic()>=end:
        break
if witness is not None:
    h = Counter()
    for s in range(0,2048,2):
        def count(t):
            bins = Counter(min(x&t,(~x)&t) for x in witness)
            return sum(comb(n,2) for n in bins.values())
        h[min(count(s),count(F^s))] += 1
    assert len(witness)==13 and max(h)<=1 and sum(h.values())==1024
    print("WITNESS:",witness,"independent histogram",sorted(h.items()))
else:
    print("No unrestricted certificate obtained by these fixed-row searches.")
```
