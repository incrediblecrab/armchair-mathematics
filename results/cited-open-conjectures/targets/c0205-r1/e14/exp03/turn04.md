```python
from itertools import product, combinations
from collections import Counter
from hashlib import sha256
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Glucose3, Minisat22

def marked_orbits():
    ans = set()
    for a in range(1,15):
        for b in range(a,16-a):
            c = 16-a-b
            if c < b:
                continue
            for starts in product(range(2),repeat=3):
                paths = [''.join('rc'[(s+j)%2] for j in range(n))
                         for s,n in zip(starts,(a,b,c))]
                if sum(p.count('r') for p in paths) != 8:
                    continue
                rows = [(i,j) for i,p in enumerate(paths) for j,ch in enumerate(p) if ch=='r']
                cols = [(i,j) for i,p in enumerate(paths) for j,ch in enumerate(p) if ch=='c']
                for (i,j),(k,l) in product(rows,cols):
                    if i==k and abs(j-l)==1:
                        continue
                    w = list(map(list,paths))
                    w[i][j],w[k][l] = 'R','C'
                    ans.add(tuple(sorted(min(t,t[::-1]) for t in map(''.join,w))))
    return sorted(ans)

def profile(words):
    E, g, n = [], [None,None], [0,0]
    for w in words:
        seq = []
        for ch in w:
            side = int(ch.lower()=='c')
            if ch.isupper():
                g[side] = n[side]
            seq.append(n[side])
            n[side] += 1
        for j,(r,c) in enumerate(zip(seq,seq[1:])):
            E.append((r,c) if w[j].lower()=='r' else (c,r))
    assert n==[8,8] and tuple(g) not in E and len(set(E))==13
    fixed = E+[tuple(g),(8,8),(9,9)]
    opts, eligible = [], set()
    for side in range(2):
        es = [e[::-1] if side else e for e in E]
        high = [set() for _ in range(8)]
        for r,c in es+[(g[side],g[1-side])]:
            high[r].add(c)
        for size in range(1,9):
            for U in combinations(range(8),size):
                H = Counter(c for r in U for c in high[r])
                p = size+3-len(H)
                margins = [5-len(high[r]) for r in U]
                if not max(max(margins),size-int(g[side] in U)) <= p <= 7:
                    continue
                if sum(margins) > min(4*p,3*p+5):
                    continue
                hits = [j for j,(r,c) in enumerate(es) if r in U and H[c]==1]
                if hits:
                    opts.append((side,U,p,hits))
                    eligible.update(hits)
    return fixed,g,opts,len(eligible)

def formula(fixed,g,opts):
    P, C = IDPool(), []
    entries = {(r,c):P.id() for r in range(15) for c in range(15) if (r<8)!=(c<8)}
    def equal(vs,b):
        C.extend(CardEnc.equals(lits=vs,bound=b,vpool=P).clauses)
    for i in range(15):
        for d in (0,1):
            equal([v for e,v in entries.items() if e[d]==i],
                  (5 if i<8 else 4)-sum(e[d]==i for e in fixed))
    M = {e:P.id() for e in entries if e[0]!=g[0] and e[1]!=g[1]}
    for e,v in M.items():
        C.append([-v,entries[e]])
    for d in range(2):
        for i in range(15):
            if i!=g[d]:
                vs = [v for e,v in M.items() if e[d]==i]
                C.append(vs)
                C.extend([-v,-w] for v,w in combinations(vs,2))
    hits = [[] for _ in range(13)]
    for side,U,p,es in opts:
        w = P.id()
        for j in es:
            hits[j].append(w)
        if p<7:
            used = [P.id() for _ in range(7)]
            for j,z in enumerate(used,8):
                for i in U:
                    C.append([-entries[(j,i) if side else (i,j)],z])
            C.extend([-w]+[-z for z in G] for G in combinations(used,p+1))
    flags = []
    for group in hits:
        if group:
            f = P.id()
            C.append([-f]+group)
            flags.append(f)
    C.extend(CardEnc.atleast(lits=flags,bound=3,vpool=P).clauses)
    return C,entries

pop = np.array([i.bit_count() for i in range(32768)],dtype=np.int16)
sizes = (pop>=1)&(pop<=12)
def unions(rows):
    nb = np.zeros(32768,dtype=np.int32)
    for i,m in enumerate(rows):
        nb[1<<i:2<<i] = nb[:1<<i] | m
    return nb

def refutation(C,entries,fixed):
    # Generate only clauses with explicit Hall-expansion witnesses U,W.
    cuts = []
    rounds = 0
    with Glucose4(bootstrap_with=C) as s:
        while s.solve():
            rounds += 1
            model = set(s.get_model())
            rows = [0]*15
            for r,c in fixed+[e for e,v in entries.items() if v in model]:
                rows[r] |= 1<<c
            nb = unions(rows)
            bad = np.flatnonzero(sizes & (pop[nb]<pop+3))
            assert len(bad), "matrix attained three"
            distinct = {}
            for u in bad:
                U,W = int(u),int(nb[u])
                clause = tuple(v for (r,c),v in entries.items() if U>>r&1 and not W>>c&1)
                distinct[clause] = (U,W)
                if len(distinct)==50:
                    break
            for clause,(U,W) in sorted(distinct.items()):
                s.add_clause(clause)
                cuts.append((U,W,clause))
    # Rebuild every expansion clause from its witness, without relying
    # on the model, then obtain a non-incremental proof of the final CNF.
    cnf = list(C)
    for U,W,clause in cuts:
        assert 1<=U.bit_count()<=12 and W.bit_count()<=U.bit_count()+2
        assert all(not(U>>r&1) or W>>c&1 for r,c in fixed)
        assert set(clause)=={v for (r,c),v in entries.items() if U>>r&1 and not W>>c&1}
        cnf.append(list(clause))
    with Glucose3(bootstrap_with=cnf,with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    # Check reverse unit propagation using a separate engine. Omitting
    # proof deletions only retains previously established consequences.
    verified = 0
    with Minisat22() as verifier:
        consistent = True
        for clause in cnf:
            if not verifier.add_clause(clause,no_return=False):
                consistent = False
                break
        for line in proof:
            if not consistent:
                break
            if line.startswith('d'):
                continue
            nums = list(map(int,line.split()))
            assert nums[-1]==0
            learnt = nums[:-1]
            assert not verifier.propagate(assumptions=[-x for x in learnt])[0]
            verified += 1
            consistent = verifier.add_clause(learnt,no_return=False)
        assert not consistent, "proof did not reach a root contradiction"
    return rounds,len(cuts),verified,sha256(('\n'.join(proof)+'\n').encode()).hexdigest()

stats = Counter()
manifest = sha256()
for words in marked_orbits():
    fixed,g,opts,n = profile(words)
    stats['orbits'] += 1
    if n<3:
        stats['excluded by local bound'] += 1
        continue
    C,entries = formula(fixed,g,opts)
    rounds,cuts,verified,ph = refutation(C,entries,fixed)
    stats['checked unsat'] += 1
    stats['matrix models'] += rounds
    stats['verified expansion clauses'] += cuts
    stats['verified RUP additions'] += verified
    manifest.update((repr((words,rounds,cuts,verified,ph))+'\n').encode())
print("target three:",dict(stats),"proof manifest:",manifest.hexdigest(),flush=True)

# Independently extract the separators by the requested matching formula.
rows = [25091,25606,10764,16922,7440,28768,7552,7552,353,664,150,156,105,99,101]
m = [13,10,9,1,12,14,11,8,6,7,4,2,3,0,5]
assert sorted(m)==list(range(15)) and all(rows[r]>>m[r]&1 for r in range(15))
D = [sum(1<<j for j in range(15) if j!=i and rows[i]>>m[j]&1) for i in range(15)]
indeg = [sum(x>>j&1 for x in D) for j in range(15)]
heavy = [(i,j) for i,x in enumerate(D) for j in range(15)
         if x>>j&1 and x.bit_count()>3 and indeg[j]>3]
nb = unions(rows)
assert not np.any(sizes & (pop[nb]<pop+3))
tight = np.flatnonzero(sizes & (pop[nb]==pop+3))
crit = {}
for i,j in heavy:
    for u in tight:
        U = int(u)
        if not(U>>i&1) or U>>j&1 or int(nb[U^(1<<i)])>>m[j]&1:
            continue
        S = tuple(r for r in range(15) if r!=j and not(U>>r&1) and int(nb[U])>>m[r]&1)
        assert len(S)==2
        L = tuple(r for r in range(15) if U>>r&1)
        R = set(range(15)).difference(L,S)
        assert [(a,b) for a in L for b in R if D[a]>>b&1]==[(i,j)]
        crit[i,j] = (L,S)
        break
print("degree pairs (out,in):",dict(Counter((x.bit_count(),y) for x,y in zip(D,indeg))))
print("heavy edges:",heavy,"tight-U witness (L,S) for each critical one:",crit)
```
