```python
from collections import Counter
from functools import cache
from itertools import product

# (u,v,A,B,C,D) acts by (r,s) -> (u+A*r+B*s, v+C*r+D*s).
# s0(r,s)=(1-r,s), s1(r,s)=(s,r), s2(r,s)=(r,-s); J={s1,s2}.
e = (0, 0, 1, 0, 0, 1)

def right(g, k):
    u,v,A,B,C,D = g
    if k == "0":
        return (u+A,v+C,-A,B,-C,D)
    if k == "1":
        return (u,v,B,A,D,C)
    return (u,v,A,-B,C,-D)

def evaluate(s):
    g = e
    for k in s:
        g = right(g, k)
    return g

orbits = {}
for a in range(2, 7):
    for b in range(1, a):
        orbits[a,b] = sorted({(i*r,j*s) for r,s in [(a,b),(b,a)]
                              for i,j in product([-1,1], repeat=2)})
matrices = {(i,0,0,j) for i,j in product([-1,1], repeat=2)}
matrices |= {(0,i,j,0) for i,j in product([-1,1], repeat=2)}
needed = {n+p for orbit in orbits.values() for n in orbit for p in matrices}

# Breadth-first search gives exact lengths and one reduced word per element.
word = {e:""}
front = [e]
while needed:
    nxt = []
    for g in front:
        for k in "012":
            h = right(g,k)
            if h not in word:
                word[h] = word[g]+k
                nxt.append(h)
                needed.discard(h)
    front = nxt
L = {g:len(s) for g,s in word.items()}
lift = {}
for g in word:
    if all(L.get(right(g,k), L[g]+1) < L[g] for k in "12"):
        assert g[:2] not in lift
        lift[g[:2]] = g

@cache
def ideal(g):
    F = {e}
    for k in word[g]:
        F |= {right(y,k) for y in F}
    return frozenset(F)

@cache
def quotient(g):
    F = ideal(g)
    Q = frozenset(y[:2] for y in F)
    assert len(F) == 8*len(Q) and all(lift[n] in F for n in Q)
    return Q

@cache
def down(g):
    s = word[g]
    ends = frozenset(evaluate(s[:i]+s[i+1:]) for i in range(len(s)))
    assert len(ends) == L[g] and all(L[y] < L[g] for y in ends)
    return ends

def lines(n):
    r,s = n
    return (s,r,r-s,r+s)  # horizontal, vertical, slope +1, slope -1

def reflection_between(g,h):
    u,v,A,B,C,D = g
    r,s,E,F,G,H = h
    # Finite part of h*g^{-1}; its reflecting normal must parallel h(0)-g(0).
    R = (E*A+F*B,E*C+F*D,G*A+H*B,G*C+H*D)
    dr,ds = r-u,s-v
    return ((R == (-1,0,0,1) and ds == 0) or
            (R == (1,0,0,-1) and dr == 0) or
            (R == (0,-1,-1,0) and dr == ds) or
            (R == (0,1,1,0) and dr == -ds))

def subword_positions(lo,hi):
    s = word[hi]
    pos = []
    for i in reversed(range(len(s))):
        h = right(lo,s[i])
        if L.get(h,L[lo]+1) < L[lo]:
            pos.append(i+1)
            lo = h
    assert lo == e
    return pos[::-1]

stats = Counter()
by_a = {}
best = {}
lengths = []
for (a,b), orbit in orbits.items():
    spherical = max(orbit,key=lambda n:L[lift[n]])
    assert sum(L[lift[n]] == L[lift[spherical]] for n in orbit) == 1
    for eta in orbit:
        if eta == spherical:
            continue
        w = lift[eta]
        F, Q = ideal(w), quotient(w)
        lengths.append(L[w])
        M = {lift[n] for n in Q}
        freq = [Counter(lines(n)[j] for n in Q) for j in range(4)]
        counts = {n:tuple(freq[j][k]-1 for j,k in enumerate(lines(n))) for n in Q}
        q = {n:sum(c)+4-L[w] for n,c in counts.items()}
        assert min(q.values()) >= 0 and q[eta] == 0

        # Independent check from the full interval: delete each letter of a
        # reduced word to obtain all downward reflection endpoints, not just covers.
        up_degree = Counter()
        actual_up = {g:set() for g in M}
        for h in F:
            for g in down(h) & M:
                up_degree[g] += 1
                if h in M:
                    actual_up[g].add(h[:2])
        assert all(q[n] == L[lift[n]]+up_degree[lift[n]]-L[w] for n in Q)

        row = Counter(tops=1, pairs=len(Q))
        positive = [m for m in Q if q[m] > 0]
        for n in sorted(Q):
            x = lift[n]
            if any(q[m] > q[n] and n in quotient(lift[m]) for m in positive):
                row["x_with_defect_increase_above"] += 1
            if q[n] != 0:
                continue
            row["zero_x"] += 1
            U = {m for m in Q if L[lift[m]] > L[x]
                 and reflection_between(x,lift[m])}
            assert U == actual_up[x]
            Z = {m for m in positive if n in quotient(lift[m])}
            if not Z:
                continue
            row["zero_x_with_positive_above"] += 1
            good = {m for m in U if q[m] > 0}
            if good:
                row["detected_by_lift_neighbor"] += 1
                if not any(L[lift[m]] == L[x]+1 for m in good):
                    row["detected_only_by_noncover"] += 1
            else:
                row["counterexamples"] += 1
            kind = "detected example" if good else "counterexample"
            zeta = min(Z-U or Z, key=lambda m:(L[lift[m]],m))
            key = (L[w],len(U),L[lift[zeta]]-L[x],eta,n,zeta)
            if kind not in best or key < best[kind][0]:
                best[kind] = (key,(a,b,eta,n,zeta,sorted(U),counts,q))
        stats.update(row)
        by_a.setdefault(a,Counter()).update(row)

cols = ["tops","pairs","zero_x","x_with_defect_increase_above",
        "zero_x_with_positive_above","detected_by_lift_neighbor",
        "detected_only_by_noncover","counterexamples"]
print("columns:", *cols)
for a,row in sorted(by_a.items()):
    print("a =",a,*(row[k] for k in cols))
print("total:",*(stats[k] for k in cols),"top length range:",min(lengths),max(lengths))
assert stats["tops"] == 105

kind = "counterexample" if "counterexample" in best else "detected example"
if kind in best:
    _,(a,b,eta,n,zeta,U,counts,q) = best[kind]
    w,x,z = lift[eta],lift[n],lift[zeta]
    print(kind,"(a,b) =", (a,b))
    for label,m in [("w",eta),("x",n),("z",zeta)]+[("upward maximal neighbor",m) for m in U]:
        g = lift[m]
        print(label,"map =",g,"word =",word[g],"length =",L[g],
              "line counts =",counts[m],"degree =",sum(counts[m])+4,"defect =",q[m])
    print("1-based subword positions: x in z",subword_positions(x,z),
          "; z in w",subword_positions(z,w))
    print("Q by second coordinate (first coordinates listed):")
    Q = quotient(w)
    for s in sorted({s for r,s in Q}):
        print(s,sorted(r for r,t in Q if t == s))
```
