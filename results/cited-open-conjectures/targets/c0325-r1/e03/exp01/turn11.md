```python
from itertools import combinations, product
from collections import Counter
from time import monotonic

# Exhaust the three-carrier subfamily of the same star-cover hypothesis.
# A mask records which of three covering projective lines contain a point.
# On the open part of each carrier, multiplicities 0,1,2 mean 0,1,>=2.
# All tests below depend only on whether a count is zero, one, or at least two.
def carrier_search():
    stats = Counter()
    survivors = Counter()
    for concurrent in (False, True):
        vertices = (7,) if concurrent else (3, 5, 6)
        for pm in (1,) + tuple(m for m in vertices if m & 1):
            # Choose carrier 0 through the singleton; by independence it
            # contains no blue after a possible global color interchange.
            for vals in product(range(3), repeat=len(vertices) - int(pm in vertices)):
                at = dict(zip((m for m in vertices if m != pm), vals))
                if any(c == 2 and m & 1 for m,c in at.items()):
                    continue
                for r0,r1,b1,r2,b2 in product(range(3), repeat=5):
                    P = [(pm, 0)]
                    P += [(m,c) for m,c in at.items() if c]
                    P += [(1,1)]*r0 + [(2,1)]*r1 + [(2,2)]*b1
                    P += [(4,1)]*r2 + [(4,2)]*b2
                    count = Counter(c for m,c in P)
                    if min(count[1],count[2]) < 2:
                        continue
                    stats['patterns'] += 1
                    # If one color is collinear, unsafety forces the entire
                    # other color onto that line, violating niceness there.
                    if any(all(m & h for m,k in P if k == c)
                           for c in (1,2) for h in (1,2,4)):
                        continue
                    ok = True
                    for h in (1,2,4):
                        cc = Counter(k for m,k in P if m & h)
                        if sum(cc.values()) >= 2 and (len(cc) != 2 or min(cc.values()) != 1):
                            ok = False
                            break
                    if not ok:
                        continue
                    stats['carrier_nice'] += 1

                    # A transversal not equal to a carrier can contain a
                    # triple only at points with pairwise disjoint masks.
                    def possible(i,j,k):
                        a,b,c = P[i][0],P[j][0],P[k][0]
                        return bool(a & b & c) or not ((a & b) | (a & c) | (b & c))
                    for i,(m,c) in enumerate(P):
                        if not c:
                            continue
                        opp = [j for j,(_,d) in enumerate(P) if d == 3-c]
                        if not any(possible(i,j,k) for j,k in combinations(opp,2)):
                            ok = False
                            break
                    if not ok:
                        continue
                    stats['potential_unsafe'] += 1
                    for i,j in combinations(range(len(P)),2):
                        if P[i][1] == P[j][1] and not any(
                            P[k][1] != P[i][1] and possible(i,j,k) for k in range(len(P))
                        ):
                            ok = False
                            break
                    if not ok:
                        continue
                    sig = (pm,tuple(sorted(at.items())),(r0,r1,b1,r2,b2))
                    survivors[concurrent,sig] += 1
    print("CARRIER_ABSTRACTION",dict(stats))
    for k,v in sorted(survivors.items()):
        print("POSSIBLE_PATTERN",k,v)
    return survivors

patterns = carrier_search()
for (_, (pm,at,mults)) in patterns:
    assert pm == 1 and not any(c for m,c in at)
    assert mults in ((1,1,2,1,2),(2,1,2,1,2))

# The only remaining pattern has A={p}+t reds, B={r_B}+blue,
# C={r_C}+blue. Each blue of C is unsafe precisely on a transversal
# through r_B and an A-red. Conversely each pair (r_B,A-red) requires
# a C-blue. Uniqueness of joining lines makes this a bijection, hence
# |C|=|A|; interchanging B,C gives |B|=|A|. In particular t>=2.
# Every B-C pair now requires a point of A: red/red needs p, either
# mixed pair has the preceding bijection, and blue/blue needs p or red.
# For fixed B, distinct C give distinct A. Since the sizes agree, all
# cross-carrier lines form a Latin square of order q=t+1.

def latin(q):
    allbits=(1<<q)-1
    square=[list(range(q))]+[[i]+[-1]*(q-1) for i in range(1,q)]
    cols=[allbits]+[1<<i for i in range(1,q)]
    def visit(i,j,row):
        if i==q:
            yield square
            return
        avail=allbits & ~(cols[j]|row)
        while avail:
            h=avail&-avail
            avail-=h
            square[i][j]=h.bit_length()-1
            cols[j]^=h
            if j+1==q:
                yield from visit(i+1,1,1<<(i+1))
            else:
                yield from visit(i,j+1,row|h)
            cols[j]^=h
    yield from visit(1,1,2)

def verify(q,T):
    p=0
    block=[0]+[1]*(q-1)+[1]+[2]*(q-1)+[1]+[2]*(q-1)
    L=[tuple(range(u,u+q)) for u in (0,q,2*q)]
    L += [(i,q+j,2*q+T[i][j]) for i in range(q) for j in range(q)]
    edges=set()
    bad=set()
    hist=Counter()
    for l in L:
        hist[len(l)]+=1
        for e in combinations(l,2):
            assert e not in edges
            edges.add(e)
        cc=Counter(block[i] for i in l)
        assert len(cc)==2 and min(cc.values())==1
        for i in l:
            if any(k!=block[i] and num>=2 for k,num in cc.items()):
                bad.add(i)
    assert len(edges)==3*q*(3*q-1)//2
    assert bad.issuperset(range(1,3*q))
    return hist,sum((3-k)*v for k,v in hist.items())

for q in range(3,7):
    n=0
    for sq in latin(q):
        hist,mel=verify(q,sq)
        assert mel==3*(3-q)<3
        n+=1
    print("NET_ORDER",q,"reduced_exact_covers",n,"line_counts",dict(hist),
          "Melchior_LHS",mel,flush=True)
```
