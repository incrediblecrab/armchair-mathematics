```python
from math import comb
from random import Random
from time import monotonic

def represented_ranks(r, k):
    v = (1 << r) - 1
    cols = [y for i in range(r) for y in (1 << i, (1 << i) ^ v)]
    cols += [v, (1 << k) - 1]
    ranks = bytearray(1 << len(cols))
    def visit(start, mask, piv, rank):
        ranks[mask] = rank
        for i in range(start, len(cols)):
            y = cols[i]
            while y and piv[y.bit_length()-1]:
                y ^= piv[y.bit_length()-1]
            if y:
                p = piv.copy()
                p[y.bit_length()-1] = y
                visit(i+1, mask | (1 << i), p, rank+1)
            else:
                visit(i+1, mask | (1 << i), piv, rank)
    visit(0, 0, [0]*r, 0)
    return ranks

def isflat(mask, ranks):
    absent = (len(ranks)-1) ^ mask
    while absent:
        b = absent & -absent
        if ranks[mask | b] == ranks[mask]:
            return False
        absent -= b
    return True

def survivors(r, k, ranks):
    answer = []
    for a in range(1 << r):
        T = sum(1 << (2*i + ((a >> i) & 1)) for i in range(r))
        actual = (ranks[T] == r-1 and isflat(T, ranks) and
                  all(ranks[T ^ (1 << (2*i + ((a >> i) & 1)))] == r-1
                      for i in range(r)))
        predicted = a.bit_count()%2 == (a & ((1 << k)-1)).bit_count()%2 == 1
        assert actual == predicted, (r,k,a)
        if actual:
            answer.append(T)
    assert len(answer) == 1 << (r-2)
    return answer

def direct_kernel(ranks):
    flats = sorted((m for m in range(len(ranks)) if isflat(m, ranks)),
                   key=lambda m: (ranks[m], m))
    n = len(flats)
    rks = [ranks[m] for m in flats]
    occurs = [0]*((len(ranks)-1).bit_length())
    for i, mask in enumerate(flats):
        while mask:
            b = mask & -mask
            occurs[b.bit_length()-1] |= 1 << i
            mask -= b
    upper = []
    for i, mask in enumerate(flats):
        bits = ((1 << n)-1) ^ ((1 << (i+1))-1)
        while mask:
            b = mask & -mask
            bits &= occurs[b.bit_length()-1]
            mask -= b
        indices = []
        while bits:
            b = bits & -bits
            indices.append(b.bit_length()-1)
            bits -= b
        upper.append(indices)

    H = [None]*n
    H[-1] = [1]
    for i in range(n-2,-1,-1):
        above = upper[i]
        # C_j = sum_{i<=u<=j} mu(i,u) x^(rk(u)-rk(i)) = chi^rev_ij.
        # Start with u=i; visit later u in increasing rank.
        C = {j:[1]+[0]*(rks[j]-rks[i]) for j in above}
        row = [0]*(rks[-1]-rks[i])
        for j in above:
            c = C[j]
            d = len(c)-1
            mu = -sum(c)
            c[d] = mu
            for z in upper[j]:
                C[z][d] += mu
            # q = (-1)^d C_j/(x-1); H_i = sum_{j>i} q_ij H_j.
            prefix = 0
            sign = (-1)**(d+1)
            for s in range(d):
                prefix += c[s]
                q = sign*prefix
                for l, b in enumerate(H[j]):
                    row[s+l] += q*b
        H[i] = row
    return H[0], n

def gamma(H):
    a = H[:]
    d = len(a)-1
    g = []
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):
            a[i+j] -= g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)

expected = {
    (5,2):(80,734,273),
    (6,2):(208,4629,6515), (6,3):(224,4841,6858),
    (7,2):(512,25292,89424,20241), (7,3):(576,27356,96314,21963)
}
# Obtain the relaxation correction independently by applying the same
# defining-kernel code to the labeled Boolean lattice, not using Eulerian numbers.
steps = {r: gamma(direct_kernel([m.bit_count() for m in range(1<<r)])[0])
         for r in range(5,8)}
print("Boolean correction vectors:", steps, flush=True)
start = monotonic()
checked = 0
for r in range(5,8):
    for k in range(2,r-1):
        ranks = represented_ranks(r,k)
        choices = survivors(r,k,ranks)
        Random(109*r+k).shuffle(choices)
        Hmax = len(choices)
        hs = (list(range(Hmax+1)) if r<=6 else [0,1,7,16,31,32])
        g0 = expected[r,min(k,r-k)]
        examples = []
        for h in hs:
            rr = ranks.copy()
            # Declaring a circuit-hyperplane a basis changes only its own rank.
            for T in choices[:h]:
                rr[T] += 1
            H, nf = direct_kernel(rr)
            g = gamma(H)
            assert g == tuple(a+h*b for a,b in zip(g0,steps[r])), (r,k,h,g)
            checked += 1
            if h in (0,Hmax):
                examples.append((h,nf,g))
            if (r,k,h) == (7,3,7):
                print("independent interior H and gamma", (r,k,h), H, g, flush=True)
        print("r,k",r,k,"h checked",len(hs),"endpoint (h,flat count,gamma)",
              examples,"elapsed",round(monotonic()-start,1), flush=True)
print("independent labeled defining-kernel polynomials checked:",checked)
```
