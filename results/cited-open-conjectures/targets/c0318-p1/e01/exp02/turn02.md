```python
from math import comb
from collections import Counter

generators = {
    10: [73,145,592,648],
    11: [41,69,73,74,81,137,265,321,328,521,577,584,1096],
    12: [133,137,145,146,148,161,164,641,644,656,1045,1153,1154,1156,1160,1168,1184,2180,2192],
}

def cat(j):
    return comb(2*j,j)//(j+1)

def check(n, G):
    full = (1<<n)-1
    sep = [a for a in range(full+1)
           if not a & (((a<<1)&full) | (a>>(n-1)))]
    A = [a for a in sep if a.bit_count() >= 3]
    w = {a:sum((-1)**((b^a).bit_count())*cat(n-b.bit_count()-2)
               for b in sep if a&b == a) for a in A}
    A = [a for a in A if w[a]>0]
    pairs = [(1<<i) | (1<<((i+2)%n)) for i in range(n)]
    F = [a for a in A if any(a&g == g for g in G)]
    assert all(a&b for a in F for b in F)
    assert all(any(a&p == p for a in F) for p in pairs)
    bysize = Counter()
    for a in F:
        bysize[a.bit_count()] += w[a]
    target = sum(bysize.values())

    # Enumerate only the trace M on inclusion-maximal separated masks.
    # In an optimal family we can add every eligible superset of a member.
    # Thus every selected A intersects every member of M, and every maximal
    # superset of A belongs to M. These two tests give an upper envelope.
    H = [h for h in A if not any(h!=b and h&b==h for b in A)]
    H.sort(key=lambda h: (-sum(not h&b for b in H0),h)) if False else None
    def pack(seq, pred):
        return sum(1<<j for j,a in enumerate(seq) if pred(a))
    def bits(s):
        while s:
            b = s & -s
            yield b.bit_length()-1
            s ^= b
    groups = [pack(H, lambda h: h&p==p) for p in pairs]
    meetH = [pack(H, lambda h: bool(h&a)) for a in H]
    meetA = [pack(A, lambda b: bool(b&a)) for a in H]
    outsideDown = [pack(A, lambda b: b&a!=b) for a in H]
    strata = [(v,pack(A,lambda a: w[a]==v)) for v in sorted(set(w.values())) if v]
    def weight(P):
        return sum(v*(P&s).bit_count() for v,s in strata)

    traces = larger = above_star = max_envelope = 0
    hard = set()
    def visit(M,R,P):
        nonlocal traces, larger, above_star, max_envelope
        if any(not (M|R)&s for s in groups):
            return
        if not R:
            traces += 1
            u = weight(P)
            max_envelope = max(max_envelope,u)
            above_star += u > cat(n-3)
            if u > target:
                larger += 1
                hard.add(P)
            return
        b = R & -R
        j = b.bit_length()-1
        visit(M, R^b, P & outsideDown[j])
        visit(M|b, (R^b)&meetH[j], P & meetA[j])
    visit(0,(1<<len(H))-1,(1<<len(A))-1)
    print("n",n,"maximal masks",len(H),"feasible traces",traces,
          "largest envelope weight",max_envelope,"traces above star",above_star,
          "traces above candidate",larger,"candidate by layer",dict(sorted(bysize.items())),
          flush=True)

    # Exact upper certificate, with no Talbot bound or symmetry reduction.
    # On a disjoint pair, at least one endpoint must be excluded. In an
    # upward-closed optimum, excluding it excludes all its subsets as well.
    down = [pack(A,lambda b: b&a==b) for a in A]
    disj = [pack(A,lambda b: not a&b) for a in A]
    nodes = 0
    def certify(P):
        nonlocal nodes
        nodes += 1
        if weight(P) <= target:
            return
        edge, score = None, -1
        for i in bits(P):
            neighbors = P & disj[i]
            if not neighbors:
                continue
            j = max(bits(neighbors),key=lambda j:(down[j]&P).bit_count())
            x,y = (down[i]&P).bit_count(),(down[j]&P).bit_count()
            s = (min(x,y)<<10) + max(x,y)
            if s > score:
                score,edge = s,(i,j)
        assert edge is not None, ("larger clique", [A[i] for i in bits(P)])
        for i in edge:
            certify(P & ~down[i])
    for P in sorted(hard):
        certify(P)
    print("CERTIFIED",n,"exact optimum",target,"star",cat(n-3),
          "post-envelope proof nodes",nodes,flush=True)

for n,G in generators.items():
    check(n,G)
```
