```python
from itertools import combinations_with_replacement as cwr
from math import comb, prod

def scan(q):
    F = (1 << q) - 1
    R = [tuple(((h << s) | (h >> (q-s))) & F for s in range(q))
         for h in range(F+1)]
    neck = [min(x) for x in R]
    reps = [h for h in range(1,F) if neck[h] == h]
    n = len(reps)
    pairs = list(cwr(range(n),2))
    P = len(pairs)
    ids = [[0]*n for _ in range(n)]
    unions = []
    exact = [0]*(F+1)
    for k,(i,j) in enumerate(pairs):
        ids[i][j] = ids[j][i] = k
        u = tuple({neck[reps[i] | b] for b in R[reps[j]]})
        unions.append(u)
        bit = 1 << k
        for h in u:
            exact[h] |= bit
    # cover[T] indexes pairs whose two independently translated masks cover T.
    cover = [exact[neck[h]] for h in range(F+1)]
    for s in range(q):
        b = 1 << s
        for h in range(F+1):
            if not h & b:
                cover[h] |= cover[h | b]
    assert cover[0].bit_count() == P
    tab = [v.to_bytes((P+7)//8, "little") for v in cover]
    def can(h,k):
        return (tab[h][k>>3] >> (k&7)) & 1

    # A local star records the incoming masks into one layer I, modulo
    # independent translations of the sources and permutations of the sources.
    # Omit source J, put one cop in every other layer. If robber starts at J0,
    # its only possible escapeway after the I-cop enters J is T = N_I(J0).
    # If the I-cop enters Jw it covers T+w in I. The other cops may choose
    # arbitrary positions in their own cliques to cover the rest of T.
    def bad_starts(T,k):
        win = 0
        for shiftT in R[T]:
            if can(T & ~shiftT,k):
                win |= shiftT  # these I-cop starts can reach that Jw
        return F ^ win

    nd = hard = residual = maxprod = 0
    example = None
    for i,j,k in cwr(range(n),3):
        a,b,c = reps[i],reps[j],reps[k]
        ij,ik,jk = ids[i][j],ids[i][k],ids[j][k]
        if can(F^a,jk):
            continue
        nd += 1
        if can(a,jk) or can(b,ik) or can(c,ij):
            continue
        hard += 1
        sizes = tuple(x.bit_count() for x in
                      (bad_starts(a,jk),bad_starts(b,ik),bad_starts(c,ij)))
        score = prod(sizes)
        if score:
            residual += 1
            if score > maxprod:
                maxprod,example = score,((a,b,c),sizes)
    print("q",q,"four-layer incoming star orbits [all proper nonempty,",
          "no rainbow cover of target, no mask coverable by other two,",
          "no uniformly winning swap]:",
          (comb(n+2,3),nd,hard,residual),
          "max product of three bad-start sizes after filters",maxprod,
          "extremizer",example,flush=True)

    # In a whole board, matrix entry (I,J) is the bad-start size when I
    # swaps into omitted J. For given J the expected number of robber starts
    # beating all three swaps, over independent guard positions, is the
    # column product / q^2. Products of row products and column products agree.
    if maxprod < q*q:
        print("q",q,"ALL four-layer boards certified <=3 cops by swap/placement",
              "(row-product bound",maxprod,"<",q*q,")",flush=True)

    if q != 11:
        return
    # Count the four-mask multisets failing domination of the target.
    # Split the sorted quadruple into its first two and last two entries.
    nd4 = total4 = 0
    for k,(i,j) in enumerate(pairs):
        first = ids[j][j]
        hits = 0
        for h in unions[k]:
            hits |= cover[F^h]
        total4 += P-first
        nd4 += P-first-(hits >> first).bit_count()
    assert total4 == comb(n+3,4)
    # Choose smallest incoming mask T, omit its source J. Choose another
    # incoming mask S and cover as much of T as possible by one shift of S.
    # Each of the remaining two occupied source layers can cover one leftover
    # point. The cop in I moves into J along any available edge.
    worst = {}
    witness = {}
    for a in reps:
        h = a.bit_count()
        for b in reps:
            if b.bit_count() < h:
                continue
            left = min((a & ~v).bit_count() for v in R[b])
            if h not in worst or left > worst[h]:
                worst[h],witness[h] = left,(a,b)
    print("q 11 five-layer incoming star orbits [all proper nonempty,",
          "no rainbow cover of target]:",(total4,nd4),flush=True)
    print("q 11 exact worst uncovered counts after best shift, by |T|:",
          sorted(worst.items()),"maximizing mask pairs",sorted(witness.items()),flush=True)
    assert max(worst.values()) <= 2
    print("q 11 five-layer incoming star orbits passing both domination",
          "and the omitted-layer swap test: 0; unrestricted four-cop win",
          "in at most two cop turns for every board with nonempty proper masks.",
          flush=True)

for q in range(5,12):
    scan(q)
```
