```python
from collections import Counter
from time import monotonic

N, K = 256, 161
end = monotonic() + 260

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def necklaces(h, m):
    # A maximum row of weight m has h-m holes. Consecutive holes have
    # gaps 3-d, d in {0,1,2}, and sum(d)=3*(h-m)-h. Place a short gap
    # first; quotient by translation only, not by arbitrary permutation.
    holes, total = h-m, 3*(h-m)-h
    F = (1 << h)-1
    assert total > 0
    out = set()
    def visit(i, pos, rem, holeset):
        if not rem:
            for j in range(i, holes):
                holeset |= 1 << (pos + 3*(j-i))
            assert pos + 3*(holes-i) == h
            M = F ^ holeset
            MM = M | M << h
            out.add(min((MM >> s) & F for s in range(h)))
            return
        if i == holes:
            return
        for d in range(max(int(i == 0), rem-2*(holes-i-1), 0), min(2,rem)+1):
            visit(i+1, pos+3-d, rem-d, holeset | (1 << pos))
    visit(0,0,total,0)
    return sorted(out)

def check(h, m):
    # H=<t>, |H|=h, t,2t selected. In coordinates kt let B=A intersect H.
    # Choose any fullest H-coset M. All rows avoid 111 along t, including B.
    # B has at least k points regardless of which coset furnished M.
    k = K-(N//h-1)*m
    F = (1 << h)-1
    def rot(p,x):
        return ((p | (p << h)) >> (x % h)) & F
    half = {x:sum(1 << i for i in range(h) if not (i & (x & -x)))
            for x in range(1,h)}
    rows = necklaces(h,m)
    print("order",h,"max row",m,"core minimum",k,
          "translation classes",len(rows),flush=True)
    stats = Counter()
    unresolved = []
    for M in rows:
        if monotonic() >= end:
            break
        assert M.bit_count() == m and not M & rot(M,1) & rot(M,2)
        R = [0]*h
        for x in range(1,h):
            X = M & rot(M,x)
            if 2*X.bit_count() > h:
                R[x] = F
            else:
                for a in bits(X):
                    R[x] |= rot(X,a)
            # If x,y,x+y are all in B, y cannot be in R[x]=X-X:
            # otherwise M contains a translate of {0,x,y,x+y}.
        nodes = 0
        def search(Q,P):
            # Q mandatory, P possible. Return False ONLY with an exhaustive
            # exclusion. None means node budget exhausted, not infeasibility.
            nonlocal nodes
            nodes += 1
            if nodes > 1800 or monotonic() >= end:
                return None
            while True:
                if Q & ~P or P.bit_count() < k:
                    return False
                old = P
                for x in bits(Q):
                    P &= ~(R[x] & rot(Q,x))
                    P &= ~rot(R[x] & Q,-x)
                if Q & ~P or P.bit_count() < k:
                    return False
                pp = P.bit_count()
                for x in bits(P):
                    E = P & rot(P,x)
                    bad = E & R[x]
                    # If x is selected, at least 2k-h origins y of selected
                    # pairs (y,y+x) are needed, none in R[x].
                    if ((E & ~bad).bit_count() < 2*k-h
                        or Q & rot(Q,x) & bad):
                        P &= ~(1 << x)
                        continue
                    # Each matching of forbidden pairs requires that many
                    # omissions from P. Alternating origins give a matching;
                    # greedily augment it using unused opposite-parity edges.
                    for H in (half[x], F ^ half[x]):
                        J = bad & H
                        used = J | rot(J,-x)
                        J2 = bad & ~H & ~used & ~rot(used,x)
                        if pp-J.bit_count()-J2.bit_count() < k:
                            P &= ~(1 << x)
                            break
                if P == old:
                    break
            if Q & ~P or P.bit_count() < k:
                return False
            for z in bits(Q):
                D = Q & rot(Q,z)
                if any(D & rot(D,u) for u in bits(D)):
                    return False
            if Q.bit_count() >= k:
                return True
            if P.bit_count() == k:
                return search(P,P)
            free = P & ~Q
            # Split on a vertex with many forbidden pairs in the residual core.
            x = max(bits(free), key=lambda x:(P & rot(P,x) & R[x]).bit_count())
            b = 1 << x
            a = search(Q|b,P)
            if a is True:
                return True
            c = search(Q,P^b)
            return c if c is True or a is False else None

        # No information from the preceding order-32 run is needed here.
        ans = search(6, F & ~9)  # 1,2 in B; 0,3 outside B
        stats[{False:"excluded",True:"relaxation feasible",None:"budget"}[ans]] += 1
        stats["nodes"] += nodes
        if ans is not False and len(unresolved)<3:
            unresolved.append(hex(M))
    done = sum(stats[s] for s in ("excluded","relaxation feasible","budget"))
    print("processed",done,"of",len(rows),dict(stats),
          "unresolved maximum-row examples",unresolved,flush=True)

# For order 64, 41 and 42 exhaust all possible maximum row sizes.
# For order 128, 84 and 85 cover the two densest possibilities only.
for h,m in ((64,42),(64,41),(128,85),(128,84)):
    if monotonic() < end:
        check(h,m)
```
