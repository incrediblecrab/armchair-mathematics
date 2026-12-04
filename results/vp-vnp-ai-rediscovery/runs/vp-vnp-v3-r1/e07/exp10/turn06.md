```python
from collections import Counter, defaultdict
from itertools import permutations, product

def matching_projection(n, clauses, allow_disabled):
    # Literal integers are signed, starting at 1. Each exact-one list has
    # distinct occurrence vertices, even when a variable occurs twice.
    E = [[i, -i] for i in range(1, n + 1)]
    label = {i: 1 << (i-1) for i in range(1, n+1)}
    nextvar = n+1
    for j, clause in enumerate(clauses):
        rows = [r for r in product((0,1), repeat=len(clause))
                if any(r) or allow_disabled]
        ids = list(range(nextvar, nextvar+len(rows)))
        nextvar += len(rows)
        E.append(ids)
        if allow_disabled:
            label[ids[0]] = 1 << (n+j)
        for k, lit in enumerate(clause):
            E.append([-lit] + [v for v,r in zip(ids,rows) if r[k]])
    K = sum(map(len,E))
    occ = defaultdict(list)
    triples = []
    pos = 0
    for clause in E:
        for j, lit in enumerate(clause):
            i = pos+j
            occ[abs(lit)].append((i,lit))
            triples.append((K+pos,K+pos,2*i+1,0))
            if j:
                for h in (i-1,i):
                    triples.append((K+i,K+i,2*h,0))
        pos += len(clause)
    for v, O in occ.items():
        for j,(i,lit) in enumerate(O):
            triples.append((i,i,2*i+int(lit<0),label.get(v,0) if j==0 else 0))
            triples.append((i,O[(j+1)%len(O)][0],2*i+int(lit>0),0))
    assert len(triples) == 5*K-2*len(E)
    assert len({(a,b,c) for a,b,c,_ in triples}) == len(triples)
    return 2*K, triples

def matching_monomials(M, triples):
    # Exact-cover enumeration, with integer multiplicities (not just parity).
    incident = [0]*(3*M)
    covers, labels = [], []
    for row,(a,b,c,w) in enumerate(triples):
        vs = (a,M+b,2*M+c)
        covers.append(sum(1<<v for v in vs))
        labels.append(w)
        for v in vs:
            incident[v] |= 1<<row
    conflicts = [incident[a] | incident[M+b] | incident[2*M+c]
                 for a,b,c,_ in triples]
    out = Counter()
    def solve(free, active, tags):
        if not free:
            out[tags] += 1
            return
        scan = free
        best = len(triples)+1
        while scan:
            bit = scan & -scan
            scan -= bit
            cand = incident[bit.bit_length()-1] & active
            size = cand.bit_count()
            if size < best:
                if not size: return
                best, choices = size, cand
                if size == 1: break
        while choices:
            bit = choices & -choices
            choices -= bit
            r = bit.bit_length()-1
            assert not (tags & labels[r])
            solve(free ^ covers[r], active & ~conflicts[r], tags | labels[r])
    solve((1<<(3*M))-1,(1<<len(triples))-1,0)
    return out

def expected(n, clauses, allow_disabled):
    out = Counter()
    for x in range(1<<n):
        bad = [j for j,c in enumerate(clauses) if not any(
            bool(x & (1<<(abs(l)-1))) == (l>0) for l in c)]
        if allow_disabled or not bad:
            out[x | sum(1<<(n+j) for j in bad)] += 1
    return out

n = 3
lits = (-3,-2,-1,1,2,3)
cases = [[c] for c in product(lits,repeat=3)]
cases += [[], [(1,2,3),(-1,-2,-3)], [(1,1,1),(-1,-1,-1)],
          [(1,-2,3),(1,-2,3)]]
for C in cases:
    for d in (False,True):
        assert matching_monomials(*matching_projection(n,C,d)) == expected(n,C,d), (C,d)
print("Tagged projection, exact integer coefficients:", 2*len(cases), "instances passed")

m = 3
S = Counter()
for s in permutations(range(m)):
    for f in product(range(m), repeat=m):
        if sum(1<<k for k in f) == (1<<m)-1:
            S[tuple((s[j],j,f[j]) for j in range(m))] += 1
assert len(S) == 36 and set(S.values()) == {1}
print("3x3x3 pencil: 36 distinct monomials of coefficient one")
```
