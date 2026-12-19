```python
from collections import Counter, defaultdict
from itertools import combinations

# Uniform check for the same three-cut top. A zero flag uses at most one
# absolute coordinate h>6 in its head: its sixth weight is one reflection
# move from omega_6. Also mark L, the largest unused coordinate (the only
# tail entry whose sign may be negative). The last marked coordinate is n.
#
# For an individual left reflection, mark its two endpoints as well.
# Within each remaining gap, all ordinary coordinates form an unchanged
# positive increasing run in both windows. Keeping one per nonempty run
# preserves minimality, inversion of the reflection root, and all three
# weight differences (hence support, degree and equality of escape labels).
#
# Before choosing the reflection, cap each ordinary gap at 5: at most two
# endpoints and three nonempty intervening runs have to be realized.
# Every endpoint/emptiness pattern in a longer gap occurs at size 5 and
# conversely. There are at most two gaps, hence model rank <= 6+2+2*5=18.
# Odd ranks here model signed windows u, not the assertion that w0=-Id.
# Reversal by w0 works in either parity, conjugating reflection labels.

def models(n, totals, signatures):
    cuts = (2, 4, 6)
    I = tuple(range(1, n+1))
    T = [(p,q,c) for p,q in combinations(I,2) for c in (1,-1)]
    refs = {}
    for p,q,c in T:
        f = list(range(n+1))
        f[p],f[q] = c*q,c*p
        refs[p,q,c] = tuple(f + [-x for x in f[:0:-1]])
    O = [frozenset(I[:k]) for k in cuts]
    move = []
    for F in O:
        D = {}
        for t,f in refs.items():
            G = frozenset(f[z] for z in F)
            if G != F:
                assert G not in D
                D[G] = t
        move.append(D)

    def positive(v):
        E = set()
        for k,F,D in zip(cuts,O,move):
            G = frozenset(v[:k])
            if G == F:
                return False
            if G in D:
                E.add(D[G])
        return len(E) < 3

    key = lambda z: z if z > 0 else 2*n+1+z
    def minimal(v):
        return (all(key(v[i]) < key(v[i+1]) for i in (0,2,4))
                and all(0 < v[i] < abs(v[i+1]) for i in range(6,n-1)))

    for H,t6 in move[2].items():
        occupied = {abs(z) for z in H}
        extra = occupied - set(I[:6])
        assert len(extra) <= 1
        tail = sorted(set(I) - occupied)
        L = tail[-1]
        marks = sorted(extra | {L})
        assert L > 6 and marks[-1] == n
        gaps = tuple(b-a-1 for a,b in zip([6]+marks, marks))
        if max(gaps) > 5:
            continue
        kind = 'no h' if not extra else ('h<L' if min(extra)<L else 'L<h')
        shape = (kind,gaps)
        if sum(z<0 for z in H) % 2:
            tail[-1] = -L
        for G,t4 in move[1].items():
            if not G < H or t4 == t6:
                continue
            for F,t2 in move[0].items():
                if not F < G or t2 in (t4,t6):
                    continue
                head = tuple(z for B in (F,G-F,H-G) for z in sorted(B,key=key))
                u = head+tuple(tail)
                assert minimal(u) and not positive(u)
                inv = {abs(z):(i if z>0 else -i) for i,z in enumerate(u,1)}
                unrestricted = 0
                eligible = []
                for (p,q,c),f in refs.items():
                    ip,iq = inv[p],inv[q]
                    inverted = ip < 0 if abs(ip)<abs(iq) else c*iq > 0
                    if not inverted:
                        continue
                    v = tuple(f[z] for z in u)
                    if positive(v):
                        unrestricted += 1
                        if minimal(v):
                            eligible.append((p,q,c))
                ct = totals[shape]
                ct['zero'] += 1
                # By the ordinary finite-type Lookup theorem, a zero base
                # is decisive iff it has an unrestricted positive product.
                ct['decisive'] += bool(unrestricted)
                ct['surviving'] += bool(eligible)
                if unrestricted and not eligible:
                    print("FAILED MODEL", n, u, shape, flush=True)
                if not extra:
                    signatures[head].add(tuple(sorted(eligible)))

totals = defaultdict(Counter)
signatures = defaultdict(set)
for n in range(8,19):
    models(n, totals, signatures)

summary = Counter((kind, s['zero'], s['decisive'], s['surviving'])
                  for (kind,gaps),s in totals.items())
print("Shape multiplicities: (kind, zero bases, decisive, surviving) -> shapes")
for k,v in sorted(summary.items()):
    print(k,v)
print("Total model shapes:",len(totals))
print("Total model bases:",sum(c['zero'] for c in totals.values()))
print("No-tail heads:",len(signatures))
print("Distinct eligible-label lists per no-tail head:",
      sorted(Counter(len(A) for A in signatures.values()).items()))
all_lists = [ls for A in signatures.values() for ls in A]
print("No-tail eligible-list sizes:",sorted(Counter(map(len,all_lists)).items()))
print("Greatest coordinate among no-tail eligible positive labels:",
      max((q for ls in all_lists for p,q,c in ls),default=0))
```
