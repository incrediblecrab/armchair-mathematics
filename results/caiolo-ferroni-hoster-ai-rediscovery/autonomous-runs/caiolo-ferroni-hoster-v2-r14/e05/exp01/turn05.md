```python
from collections import Counter
from fractions import Fraction
from itertools import combinations

# Independent audit at the sparse end, including the first nontrivial
# example of the weighted-mean inequality. Encode a+omega*b as a+32*b.
def omega(x):
    a, b = x % 32, x // 32
    return b + 32*(a ^ b)

def norm(x):
    return min(x, omega(x), x ^ omega(x))

def orth(x, y):
    a,b,c,d = x % 32, x // 32, y % 32, y // 32
    return (((a & c) ^ (b & d)).bit_count() % 2 == 0 and
            ((a & d) ^ (b & c) ^ (b & d)).bit_count() % 2 == 0)

pts = sorted({norm(x) for x in range(1,1024)})
idx = {x:i for i,x in enumerate(pts)}
def bits(xs):
    return sum(1 << idx[x] for x in xs)

def line(x,y):
    return bits({x,y,norm(x ^ y),norm(x ^ omega(y)),norm(x ^ y ^ omega(y))})

H = [bits(p for p in pts if orth(p,w)) for w in pts]
L = set()
F = set()
for i,j in combinations(range(len(pts)),2):
    L.add(line(pts[i],pts[j]))
    F.add(H[i] & H[j])
assert (len(L),len(F),len(set(H))) == (5797,5797,341)
binary = bits(range(1,32))
assert Counter((l & binary).bit_count() for l in L) == {0:3472,1:2170,3:155}
assert Counter((f & binary).bit_count() for f in F) == {1:3472,3:2170,7:155}

def audit(owners):
    E = binary
    for a,b in owners:
        E |= line(a,b)
    # Intersections of traces of ambient hyperplanes are precisely the
    # closed sets of the restriction; repeated traces are identified.
    flats = {E}
    for h in set(h & E for h in H):
        flats.update([s & h for s in flats])
    flats = sorted(flats,key=lambda s:(s.bit_count(),s))
    N = len(flats)
    top = N-1
    low = [[i for i in range(j) if flats[i] & s == flats[i]]
           for j,s in enumerate(flats)]
    up = [[] for _ in flats]
    rank = []
    for j,row in enumerate(low):
        rank.append(max((rank[i]+1 for i in row),default=0))
        for i in row:
            up[i].append(j)
    assert rank[top] == 5
    mu = [{} for _ in flats]
    chow = [None]*N
    mu[top][top] = 1
    chow[top] = [1]
    for s in reversed(range(top)):
        row = mu[s]
        row[s] = 1
        poly = [0]*(5-rank[s])
        for t in up[s]:
            d = rank[t]-rank[s]
            c = [0]*d
            for w in low[t]:
                if w in row:
                    c[rank[w]-rank[s]] += row[w]
            row[t] = -sum(c)
            # c contains all but the last coefficient of chi^rev.
            # Divide by x-1 by taking negative prefix sums, then sign-twist.
            prefix = 0
            for i,v in enumerate(c):
                prefix += v
                coeff = -((-1)**d)*prefix
                for j,u in enumerate(chow[t]):
                    poly[i+j] += coeff*u
        chow[s] = poly
    A = abs(mu[0][top])
    W = [sum(abs(mu[0][i]*mu[i][top]) for i in range(N) if rank[i]==j)
         for j in (1,2,3)]
    w1,w2,w3 = W
    w13 = 0
    hist,weights = Counter(),Counter()
    for f in range(N):
        if rank[f]!=3:
            continue
        a = abs(mu[0][f])
        v = sum(abs(mu[p][f]) for p in low[f] if rank[p]==1)
        u = abs(mu[f][top])
        hist[Fraction(v,a)] += 1
        weights[Fraction(v,a)] += a*u
        w13 += v*u
    B,C = sum(W)-3*A,w13-w1-w3+A
    assert chow[0] == [A,4*A+B,6*A+2*B+C,4*A+B,A]

    # Rebuild the whole-family certificate's correction terms directly
    # from ambient intersections, independently of the flag computation.
    n = E.bit_count()
    e = sum(not (l & E) for l in L)
    u = sum((l & E).bit_count()==1 for l in L)
    z = sum((f & E).bit_count()==1 for f in F)
    find = {s:i for i,s in enumerate(flats)}
    missing = [find[h & E] for h in H if rank[find[h & E]]<4]
    assert all(rank[f]==3 for f in missing)
    ap,wp = 4096*(n-85)+64*e,4096*n-64*u
    tp,vp = 16*(357*n-5*5797)+84*e,16*357*n-84*u
    assert (A,w1,w3,w13) == (
        ap,wp+4*z,tp-sum(abs(mu[0][f]) for f in missing),
        vp+4*z-sum(abs(mu[p][f]) for f in missing for p in low[f] if rank[p]==1))
    D = w1*w3-A*w13
    dp = 1024*(1428*n+sum(21*n-425*k for l in L if (k:=(l & E).bit_count())>=2))
    assert dp == wp*tp-ap*vp
    print("owners",owners,"flats",[rank.count(i) for i in range(1,5)],
          "(A,W1,W2,W3,W13)",(A,*W,w13),"H*",chow[0],"D",D,
          "local mean",Fraction(w13,w3),"global",Fraction(w1,A))
    if len(owners)==1:
        print("local ratio: (plane count, total Mobius weight)",
              {str(t):(hist[t],weights[t]) for t in sorted(hist)})
        f = find[(H[idx[1]] & H[idx[2]]) & E]  # unused for the witness below
        # The plane spanned by the disjoint binary line <4,8> and 1+omega*2.
        generators = bits((4,8,norm(1+32*2)))
        witness = next(i for i,s in enumerate(flats) if s & generators == generators)
        assert rank[witness]==3
        a = abs(mu[0][witness])
        v = sum(abs(mu[p][witness]) for p in low[witness] if rank[p]==1)
        print("explicit plane: retained point encodings",
              [p for p in pts if flats[witness] >> idx[p] & 1],
              "(a_F,v_F,upper weight)",(a,v,abs(mu[witness][top])),
              "above global:",v*A>a*w1)

for owners in ([],[(1,2)],[(1,2),(1,4)],[(1,2),(4,8)]):
    audit(owners)
```
