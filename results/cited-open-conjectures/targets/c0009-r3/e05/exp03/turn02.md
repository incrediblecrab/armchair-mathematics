```python
from itertools import combinations, product
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def run(m):
    pool = IDPool()
    pairs = list(combinations(range(11), 2))
    x = {(e,s): pool.id() for e in pairs for s in (0,1)}
    p = {e: pool.id() for e in pairs}
    T = pool.id()
    f = [[T]]
    def edge(i,j):
        a,b = sorted((min(i,21-i), min(j,21-j)))
        return T if a == b else x[(a,b), int((i<11) != (j<11))]
    for e in pairs:
        a,b = x[e,0],x[e,1]
        f.extend([[-a,p[e]],[-b,p[e]],[a,b,-p[e]]])
    # Generate triangle constraints from the actual 22-vertex graph.
    for i,j,k in combinations(range(22),3):
        f.append([-edge(i,j),-edge(j,k),-edge(i,k)])
    sq = [(0,3),(3,6),(6,9),(0,9)]
    f.extend([[p[e]] for e in sq])
    f.extend([[-p[(0,6)]],[-p[(3,9)]]])
    for signs in product(range(2),repeat=4):
        if sum(signs)%2 == 0:
            f.append([-x[e,s] for e,s in zip(sq,signs)])
    for i in range(11):
        for nine in combinations([p[e] for e in pairs if i in e],9):
            f.append([-v for v in nine])
    f.extend(CardEnc.equals([-p[e] for e in pairs], bound=55-m,
                            vpool=pool, encoding=EncType.seqcounter).clauses)

    # H[k,i,j]: some ordinary k-path starts at i with all others in (i,j].
    # If its second vertex is j, reflect the suffix about the host midpoint.
    H = {}
    for k in range(2,11):
        for i in range(23-k):
            for j in range(i+k-1,22):
                v = -T if k==10 else pool.id()
                H[k,i,j] = v
                if k<10 and j>i+k-1:
                    f.append([-H[k,i,j-1],v])
                suffix = T if k==2 else H[k-1,21-j,20-i]
                f.append([edge(i,j),-suffix,v])

    # Independent capacity check: peel NEAREST neighbors, towards the
    # diagonal, rather than the previous run's farthest, outward peels.
    extra = []
    def conj(a,b):
        if a == -T or b == -T or a == -b: return -T
        if a == T or a == b: return b
        if b == T: return a
        z = pool.id()
        extra.extend([[-z,a],[-z,b],[z,-a,-b]])
        return z
    alive = {(i,j):-edge(i,j) for i,j in combinations(range(22),2)}
    empty = []
    for r in range(8):
        if r%2==0:
            scans = [[(i,j) for i in range(j-r-1,-1,-1)]
                     for j in range(r+1,22)]
        else:
            scans = [[(i,j) for j in range(i+r+1,22)]
                     for i in range(21-r)]
        nxt = {}
        for scan in scans:
            seen = -T
            for i,j in scan:
                a = alive[i,j]
                if r==7:
                    extra.append([-a,-seen])
                elif j-i>r+1:
                    nxt[i,j] = conj(a,seen)
                seen = -conj(-seen,-a)
            empty.append(-seen)
        alive = nxt
    assert len(empty)==140
    extra.extend(CardEnc.atmost(empty,bound=2*m-80,vpool=pool,
                                encoding=EncType.seqcounter).clauses)

    started = monotonic()
    with Solver(name='g4', bootstrap_with=f, with_proof=True) as s:
        inward = False
        while monotonic()-started < 63:
            if not inward and monotonic()-started > 7:
                s.append_formula(extra)
                inward = True
            s.conf_budget(1800)
            ans = s.solve_limited()
            if ans is None:
                continue
            if ans:
                pos = set(v for v in s.get_model() if v>0)
                word = ''.join('0' if x[e,0] in pos else
                               '1' if x[e,1] in pos else '.' for e in pairs)
                rank = (0,9,1,8,2,7,3,6,4,5)
                counts = [0,0]
                for S in combinations(range(22),10):
                    for t,order in enumerate((rank,rank[::-1])):
                        # Reflect ranks, not path traversal.
                        q = rank if t==0 else tuple(9-z for z in rank)
                        counts[t] += all(edge(S[a],S[b]) not in pos
                                         for a,b in zip(q,q[1:]))
                tri = sum(all(edge(a,b) in pos for a,b in combinations(S,2))
                          for S in combinations(range(22),3))
                print("SAT", m, word, "triangles",tri,"paths",counts,flush=True)
                return
            proof = s.get_proof()
            print("UNSAT",m,"inward bound used",inward,
                  "proof lines",len(proof),"solve seconds",round(monotonic()-started,2),
                  flush=True)
            break
        else:
            print("UNKNOWN",m,s.accum_stats(),flush=True)
            return
    original = f+extra if inward else f
    digest = sha256(''.join(' '.join(map(str,c))+' 0\n' for c in original)
                    .encode()).hexdigest()
    # Ignore deletions: a RUP addition stays RUP in the stronger database.
    with Solver(name='m22', bootstrap_with=original) as chk:
        added = 0
        for line in proof:
            if line.startswith('d'): continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            ok,_ = chk.propagate(assumptions=[-z for z in c])
            if ok:
                print("unverified non-RUP step",m,added,"clause",c[:12],flush=True)
                return
            added += 1
            if not c or not chk.add_clause(c,no_return=False):
                print("VERIFIED by unit propagation",m,"RUP additions",added,
                      "base clauses",len(original),"CNF body SHA256",digest,
                      flush=True)
                return
        print("proof ended without verified contradiction",m,flush=True)

for m in (40,41,42):
    run(m)
```
