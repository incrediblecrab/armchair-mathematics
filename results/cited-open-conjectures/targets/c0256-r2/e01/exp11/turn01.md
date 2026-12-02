```python
from itertools import combinations_with_replacement as cwr
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

N = 64
T = 5*N//8 + 1
# By Proposition 2, a violation has at most floor(N/3) odd elements.
emin = T - N//3

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m

def sums(x, y, z, n):
    return (x, y, z, (x+y)%n, (x+z)%n, (y+z)%n, (x+y+z)%n)

def at_least(n, k):
    if k <= 0:
        return []
    return CardEnc.atleast(list(range(1, n+1)), bound=k,
                           top_id=n, encoding=EncType.seqcounter).clauses

def even_orbits():
    n = N//2
    edges = {mask(sums(x,y,z,n)) for x,y,z in cwr(range(n),3)}
    clauses = [[-i-1 for i in bits(m)] for m in edges] + at_least(n, emin)
    orbits = Counter()
    with Solver(name='g4', bootstrap_with=clauses) as sol:
        while sol.solve():
            model = {l for l in sol.get_model() if 1 <= l <= n}
            e = mask(l-1 for l in model)
            rep = min(mask((u*x)%n for x in bits(e)) for u in range(1,n,2))
            orbits[rep] += 1
            sol.add_clause([-i if i in model else i for i in range(1,n+1)])
    return orbits

def catalog(q):
    M = N//q
    tab = {}
    if q == 8:
        tab[0] = ('empty',)
        for H in range(1,M+1):
            for d in range(1,M+1):
                for L in range(1, min(d,M-d*(H-1))+1):
                    for s in range(1,M,2):
                        for a in range(M):
                            b = mask((a+s*(i+d*j))%M for i in range(L) for j in range(H))
                            assert b.bit_count() == L*H
                            tab.setdefault(b,(a,s,L,d,H))
    else:
        for Q in range(1,M+1):
            if M%Q:
                continue
            H = M//Q
            for a in range(1,M,2):
                for b in range(1,max(2,H),2):
                    for t in range(M):
                        coord = [(i,j,(t+a*i+Q*b*j)%M) for i in range(Q) for j in range(H)]
                        assert len({v for _,_,v in coord}) == M
                        for L in range(Q+1):
                            for K in range(H+1):
                                keep = mask(v for i,j,v in coord if i>=L or (i<L and j>=K))
                                assert keep.bit_count() == M-L*K
                                tab.setdefault(keep,(t,a,b,Q,H,L,K))
    return tab

# Assign all seven residues exactly, including carries and repeated generators.
# Store their required memberships separately in the even and odd layers.
mixed = set()
for x,y,z in cwr(range(N),3):
    if not ((x|y|z)&1):
        continue
    ss = sums(x,y,z,N)
    mixed.add((mask(v//2 for v in ss if not v%2),
               mask(v//2 for v in ss if v%2)))

orbits = even_orbits()
print("N, target, minimum even size:",N,T,emin)
print("even cores by size (actual sets, unit orbits):",
      [(k,sum(w for e,w in orbits.items() if e.bit_count()==k),
        sum(e.bit_count()==k for e in orbits))
       for k in sorted({e.bit_count() for e in orbits})],flush=True)

for q in (8,16):
    M = N//q
    tab = catalog(q)
    def fiber(layer,r):
        return mask(j for j in range(M) if layer >> ((r+q*j)//2) & 1)
    # Exact truth table on each odd lane; even lanes are checked directly.
    shape_clauses = []
    for r in range(1,q,2):
        vs = [1+(r+q*j)//2 for j in range(M)]
        for m in range(1<<M):
            if m not in tab:
                shape_clauses.append([-v if m>>j&1 else v for j,v in enumerate(vs)])
    hist = Counter()
    best = None
    for e,w in orbits.items():
        # Odd-unit multiplication permutes lanes and preserves both box catalogs.
        if any(fiber(e,r) not in tab for r in range(0,q,2)):
            continue
        bad = {o for f,o in mixed if f & ~e == 0}
        clauses = shape_clauses + [[-v-1 for v in bits(o)] for o in bad]
        lo,hi,win = 0,N//2,0
        while lo < hi:
            k = (lo+hi+1)//2
            with Solver(name='g4',bootstrap_with=clauses+at_least(N//2,k)) as sol:
                if sol.solve():
                    win = mask(l-1 for l in sol.get_model() if 1<=l<=N//2)
                    lo = win.bit_count()
                else:
                    hi = k-1
        total = e.bit_count()+lo
        hist[(e.bit_count(),lo)] += w
        if best is None or total > best[0]:
            best = (total,e,win)
    print("lane modulus, fiber catalog by area:",q,sorted(Counter(m.bit_count() for m in tab).items()))
    print("(even size, exact maximum odd extension) -> number of even cores:",sorted(hist.items()))
    if best:
        total,e,o = best
        A = {2*i for i in bits(e)} | {2*i+1 for i in bits(o)}
        count = sum(all(v in A for v in sums(x,y,z,N)) for x,y,z in cwr(sorted(A),3))
        assert len(A)==total and count==0
        print("best among relevant cores: size, unordered cube witnesses, A =",total,count,sorted(A))
        if total >= T:
            print("COUNTEREXAMPLE PARAMETERS in residue order:",
                  [tab[fiber(o if r%2 else e,r)] for r in range(q)])
    print(flush=True)
```
