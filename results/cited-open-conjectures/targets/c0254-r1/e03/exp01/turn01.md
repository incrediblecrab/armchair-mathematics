```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, factorial, prod
from collections import defaultdict, Counter
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
pairs = tuple(combinations(range(4), 2))
others = [tuple(j for j in range(4) if j != i) for i in range(4)]

@lru_cache(None)
def row_templates(n):
    # External stubs have labels 0,1,2. A chord endpoint stores 3 + the
    # clockwise distance to its mate, so reflection reverses that distance.
    word = [-1] * n
    seen, groups = set(), defaultdict(list)

    def visit():
        try:
            u = word.index(-1)
        except ValueError:
            w = tuple(word)
            if w in seen:
                return
            rev = tuple(x if x < 3 else 3+n-(x-3) for x in reversed(w))
            orbit = {t[i:] + t[:i] for t in (w, rev) for i in range(n)}
            seen.update(orbit)
            stubs = tuple(tuple(i for i, x in enumerate(w) if x == j)
                          for j in range(3))
            chords = tuple((i, (i+x-3) % n) for i, x in enumerate(w)
                           if x >= 3 and i < (i+x-3) % n)
            assert 2*len(chords) + sum(map(len, stubs)) == n
            groups[tuple(map(len, stubs))].append((stubs, chords, len(orbit)))
            return
        for j in range(3):
            word[u] = j
            visit()
        for v in range(u+2, n):
            if word[v] == -1 and v-u != n-1:
                word[u], word[v] = 3+v-u, 3+n-v+u
                visit()
                word[v] = -1
        word[u] = -1

    visit()
    return groups

def independent_connected_count(lengths):
    # Inclusion-exclusion on forbidden cycle edges, followed by extracting
    # the connected component of the lowest-numbered row.
    @lru_cache(None)
    def all_count(S):
        poly = [1]
        for i in S:
            n = lengths[i]
            q = [n*comb(n-k, k)//(n-k) for k in range(n//2+1)]
            r = [0]*(len(poly)+len(q)-1)
            for a,x in enumerate(poly):
                for b,y in enumerate(q):
                    r[a+b] += x*y
            poly = r
        n = sum(lengths[i] for i in S)
        if n % 2:
            return 0
        return sum((-1)**k * x * prod(range(1, n-2*k, 2))
                   for k,x in enumerate(poly))

    @lru_cache(None)
    def connected(S):
        ans = all_count(S)
        for k in range(len(S)-1):
            for t in combinations(S[1:], k):
                T = (S[0],) + t
                ans -= connected(T) * all_count(tuple(i for i in S if i not in T))
        return ans
    return connected(tuple(range(4)))

def matrices(lengths):
    keys = [sorted(row_templates(l)) for l in lengths]
    relabel = [p for p in permutations(range(4))
               if tuple(lengths[i] for i in p) == lengths]
    seen, result = set(), []

    def visit(K):
        i = len(K)
        if i < 4:
            for k in keys[i]:
                if all(k[others[i].index(j)] == K[j][others[j].index(i)]
                       for j in range(i)):
                    visit(K+(k,))
            return
        a = [[0]*4 for _ in range(4)]
        for i in range(4):
            for j,x in zip(others[i], K[i]):
                a[i][j] = x
        reached = {0}
        for _ in range(3):
            reached |= {v for u in reached for v in range(4) if a[u][v]}
        sig = tuple(a[i][j] for i,j in pairs)
        if len(reached) != 4 or sig in seen:
            return
        orbit = {tuple(a[p[i]][p[j]] for i,j in pairs) for p in relabel}
        seen.update(orbit)
        result.append((K, sig, len(orbit)))

    visit(())
    return result

@lru_cache(None)
def perms(k):
    return tuple(permutations(range(k)))

@lru_cache(maxsize=2048)
def incidence(k, stride, total):
    # Bit h is set iff completion h selects endpoint pair (i,j).
    f = factorial(k)
    unit = (1 << stride)-1
    repeat = ((1 << total)-1) // ((1 << (stride*f))-1)
    masks = [[0]*k for _ in range(k)]
    for h,p in enumerate(perms(k)):
        block = unit << (stride*h)
        for i,j in enumerate(p):
            masks[i][j] |= block
    return tuple(tuple(x*repeat for x in row) for row in masks)

def investigate(lengths, deadline):
    n = sum(lengths)
    offsets = [sum(lengths[:i]) for i in range(4)]
    cycles = [(off+j, off+(j+1)%l) for off,l in zip(offsets,lengths)
              for j in range(l)]
    row_words = []
    for off,l in zip(offsets,lengths):
        full, words = (1 << l)-1, []
        for m in range(1 << l):
            left = ((m << 1) & full) | (m >> (l-1))
            right = (m >> 1) | ((m & 1) << (l-1))
            el, er = full ^ (m ^ left), full ^ (m ^ right)
            if not (el & er):
                words.append((m << off, (el | er) << off))
        row_words.append(words)

    colors, saturated = [], []
    for ws in product(*row_words):
        m = sum(x for x,s in ws)
        d = 2*m.bit_count()-n
        if d == 2 or (d == 0 and m & 1):
            colors.append(m)
            saturated.append(sum(s for x,s in ws))
    C, S = np.array(colors, dtype=np.uint32), np.array(saturated, dtype=np.uint32)
    full = (1 << len(colors))-1
    good = {}
    for u,v in combinations(range(n),2):
        ok = (((C >> u) ^ (C >> v)) | ~((S >> u) | (S >> v))) & 1
        good[u,v] = int.from_bytes(np.packbits(ok, bitorder="little").tobytes(),
                                   "little")

    rows = []
    for i,(l,off) in enumerate(zip(lengths,offsets)):
        table = defaultdict(list)
        for k,templates in row_templates(l).items():
            for st,ch,mult in templates:
                ports = [() for _ in range(4)]
                for j,t in zip(others[i],st):
                    ports[j] = tuple(off+x for x in t)
                edges = tuple((off+x,off+y) for x,y in ch)
                valid = full
                for e in edges:
                    valid &= good[e]
                table[k].append((ports,edges,mult,valid))
        rows.append(table)

    classes = matrices(lengths)
    total_lab = total_templates = raw = 0
    for K,sig,mult in classes:
        rr = [rows[i][k] for i,k in enumerate(K)]
        f = prod(factorial(x) for x in sig)
        cnt = prod(map(len,rr))
        total_templates += cnt
        raw += cnt*f
        total_lab += mult*f*prod(sum(t[2] for t in r) for r in rr)
    independent = independent_connected_count(lengths)
    assert total_lab == independent
    print("SCOPE", lengths, "row-valid target masks modulo reversal", len(colors),
          "connected labeled matchings", total_lab, "multiplicity matrices",
          len(classes), "templates", total_templates, "template completions", raw,
          flush=True)

    @lru_cache(None)
    def universal(A,B):
        g = full
        for u in A:
            for v in B:
                g &= good[u,v]
        return g

    def independently_check(M):
        from pysat.solvers import Solver
        from pysat.card import CardEnc
        edges = [tuple(sorted(e)) for e in cycles+M]
        adj = [set() for _ in range(n)]
        assert len(edges) == len(set(edges)) == 3*n//2
        for u,v in edges:
            assert u != v
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(a)==3 for a in adj)
        reached = {0}
        for _ in range(n):
            reached |= set().union(*(adj[u] for u in reached))
        assert len(reached)==n
        clauses = []
        for v in range(n):
            for u,w in combinations(adj[v],2):
                t = [u+1,v+1,w+1]
                clauses.extend([t,[-x for x in t]])
        lits = list(range(1,n+1))
        lo = CardEnc.atleast(lits=lits,bound=n//2-1,top_id=n)
        hi = CardEnc.atmost(lits=lits,bound=n//2+1,top_id=lo.nv)
        with Solver(bootstrap_with=clauses+lo.clauses+hi.clauses) as solver:
            assert not solver.solve()
        support = Counter()
        for ws in product(*row_words):
            m = sum(x for x,s in ws)
            if all(sum(((m>>v) ^ (m>>u)) & 1 for u in adj[v]) >= 2
                   for v in range(n)):
                support[2*m.bit_count()-n] += 1
        assert not any(support[d] for d in (-2,0,2))
        print("COUNTEREXAMPLE", lengths, "matching", M,
              "unrestricted exact D histogram", sorted(support.items()),
              "triple/cardinality CNF UNSAT", flush=True)

    known = 0
    witnesses = []
    tested = covered = done = max_rounds = rounds = 0
    for mi,(K,sig,mult) in enumerate(classes):
        rr = [rows[i][k] for i,k in enumerate(K)]
        for T in product(*rr):
            if monotonic() >= deadline:
                print("PARTIAL", lengths, "completed templates", done, "/",
                      total_templates, "labeled matchings covered", covered,
                      "witnesses",len(witnesses),"matrix index",mi,flush=True)
                universal.cache_clear()
                return
            base = T[0][3] & T[1][3] & T[2][3] & T[3][3]
            bundles, fixed = [], []
            for (i,j),k in zip(pairs,sig):
                if not k:
                    continue
                A,B = T[i][0][j],T[j][0][i]
                if k == 1:
                    fixed.append((A[0],B[0]))
                    base &= good[A[0],B[0]]
                else:
                    bundles.append((k,A,B,universal(A,B)))
            bundles.sort(key=lambda t:-t[0])
            total, spec = 1,[]
            for k,A,B,g in bundles:
                spec.append((k,A,B,g,total))
                total *= factorial(k)
            remaining = (1 << total)-1
            r = 0
            while remaining:
                idx = (remaining & -remaining).bit_length()-1
                valid = base
                selected = []
                for k,A,B,g,stride in spec:
                    p = perms(k)[(idx//stride)%factorial(k)]
                    for a,b in zip(A,p):
                        e = (a,B[b])
                        selected.append(e)
                        valid &= good[e]
                if not valid:
                    M = [e for t in T for e in t[1]] + fixed + selected
                    independently_check(M)
                    return
                # Lazy separation: a matching goes to the coloring oracle as
                # a new candidate only if it invalidates every saved witness.
                old = valid & known
                pool = old or valid
                for k,A,B,g,stride in spec:
                    p = pool & g
                    if p:
                        pool = p
                bit = pool & -pool
                w = bit.bit_length()-1
                if not old:
                    known |= bit
                    witnesses.append(colors[w])
                    tested += 1
                m,s = colors[w],saturated[w]
                blockers = 0
                for k,A,B,g,stride in spec:
                    if g & bit:
                        continue
                    inc = incidence(k,stride,total)
                    for ai,a in enumerate(A):
                        for bi,b in enumerate(B):
                            if not (((m>>a)^(m>>b))&1) and (((s>>a)|(s>>b))&1):
                                blockers |= inc[ai][bi]
                assert not ((blockers >> idx) & 1)
                remaining &= blockers
                r += 1
            covered += mult*prod(t[2] for t in T)*total
            done += 1
            rounds += r
            max_rounds = max(max_rounds,r)
    assert covered == independent and done == total_templates
    digest = sha256(b"".join(m.to_bytes(4,"little") for m in witnesses)).hexdigest()
    print("MATCHING SEARCH UNSAT", lengths, "connected labeled matchings covered",
          covered, "new candidate/witness pairs", tested, "witness D histogram",
          sorted(Counter(2*m.bit_count()-n for m in witnesses).items()),
          "template blocker rounds",rounds,"max in one template",max_rounds,
          "ordered witness-mask SHA256",digest,"elapsed",round(monotonic()-start,2),
          flush=True)
    universal.cache_clear()

investigate((5,5,5,7), start+130)
investigate((5,5,7,7), start+280)
```
