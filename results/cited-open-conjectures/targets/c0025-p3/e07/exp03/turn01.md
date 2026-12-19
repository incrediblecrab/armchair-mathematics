```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import prod

def pmul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c

def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def reciprocal(f):
    return int(bin(f)[2:][::-1], 2)

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b

def span(cols):
    a = [0]
    for v in cols:
        a += [w ^ v for w in a]
    return a

def echelon(rows):
    piv = {}
    for w in rows:
        while w:
            j = w.bit_length() - 1
            if j not in piv:
                piv[j] = w
                break
            w ^= piv[j]
    return piv

def Oorder(n, sign):
    m = n // 2
    return (2 * 2**(m*(m-1)) * (2**m-sign)
            * prod(4**i-1 for i in range(1, m)))

@cache
def monomials(n):
    return [sum((v & -(1 << i)) << (n*i) for i in bits(v))
            for v in range(1 << n)]

@cache
def linear_masks(n):
    # Entry l is a bitset of all v such that l.v = 1.
    return span([sum(1 << v for v in range(1 << n) if v >> i & 1)
                 for i in range(n)])

@cache
def geometry(blocks):
    cols, starts = [], []
    for b in blocks:
        k, j = b.bit_length()-1, len(cols)
        starts.append(j)
        cols.extend(1 << (j+i) for i in range(1, k))
        cols.append((b ^ (1 << k)) << j)
    return span(cols), tuple(starts)

@cache
def cyclic_vectors(blocks, b):
    x, _ = geometry(blocks)
    k = b.bit_length()-1
    chains = {}
    for v in range(1, len(x)):
        w, ch = v, []
        for _ in range(k):
            ch.append(w)
            w = x[w]
        for i in bits(b ^ (1 << k)):
            w ^= ch[i]
        if w == 0 and len(echelon(ch)) == k:
            chains[v] = tuple(ch)
    return chains

class Space:
    def __init__(self, blocks, q):
        self.blocks, self.q = blocks, q
        self.x, self.starts = geometry(blocks)
        self.n = n = (len(self.x)-1).bit_length()
        mask = (1 << n)-1
        self.upper = [(q >> (n*i)) & mask for i in range(n)]
        self.B = [sum(1 << j for j in range(n) if i != j and
                      self.upper[min(i,j)] >> max(i,j) & 1) for i in range(n)]
        self.good = len(echelon(self.B)) == n
        if not self.good:
            return
        self.Q = [(q & z).bit_count() & 1 for z in monomials(n)]
        self.sign = 1 if 2*sum(self.Q) < 1 << n else -1
        self.key = (tuple(sorted(blocks)), self.sign)
        self.prepared = {}

    def prepare(self, b):
        if b not in self.prepared:
            rows = span(self.B)
            sets = defaultdict(int)
            chains = cyclic_vectors(self.blocks, b)
            for v, ch in chains.items():
                profile = self.Q[v] | sum(
                    ((rows[v] & w).bit_count() % 2) << i
                    for i, w in enumerate(ch) if i)
                sets[profile] |= 1 << v
            self.prepared[b] = (sets, chains)
        return self.prepared[b]

    def fixed_planes(self):
        x, Q = self.x, self.Q
        F = [v for v in range(1,len(x)) if Q[v] and x[v] == v]
        pairs = sum(Q[u ^ v] for i,u in enumerate(F) for v in F[:i])
        assert pairs % 3 == 0
        swaps = rotations = 0
        for v in range(1, len(x)):
            w = x[v]
            if Q[v] and v < w:
                z = x[w]
                swaps += (z == v and Q[v ^ w] == 1)
                rotations += (v < z and z == v ^ w)
        return pairs//3 + swaps + rotations

def maps(S, T, count=False):
    # For isometry, search images of cyclic generators. For a centralizer
    # order, multiply orbit lengths down the pointwise-stabilizer chain.
    if S.key != T.key:
        return 0
    if all(b == 3 for b in S.blocks):
        return Oorder(S.n, S.sign) if count else 1
    if not count and S.blocks == T.blocks and S.q == T.q:
        return 1
    n = S.n
    lin = linear_masks(n)
    if not hasattr(T, "polar_masks"):
        T.polar_masks = [lin[l] for l in span(T.B)]
    polar = T.polar_masks
    levels, previous = [], []
    for b,j in sorted(zip(S.blocks, S.starts), key=lambda bj:-bj[0].bit_length()):
        k = b.bit_length()-1
        profile = S.Q[1 << j] | sum(((S.B[j] >> (j+i)) & 1) << i
                                      for i in range(1,k))
        sets, chains = T.prepare(b)
        mask = sets.get(profile, 0)
        if not mask:
            return 0
        cross = tuple((S.B[j] >> i) & 1 for i in previous)
        levels.append((mask, chains, cross, j, k))
        previous.extend(range(j,j+k))

    def candidates(t, images):
        mask, _, cross, _, _ = levels[t]
        for bit, w in zip(cross, images):
            mask &= polar[w] if bit else ~polar[w]
        return mask

    def extends(t, images):
        vs = candidates(t, images)
        if t+1 == len(levels):
            # A matching full Gram matrix is nonsingular, so the map is injective.
            return bool(vs)
        chains = levels[t][1]
        for v in bits(vs):
            nxt = images + chains[v]
            if len(echelon(nxt)) == len(nxt) and extends(t+1, nxt):
                return True
        return False

    if not count:
        return int(extends(0, ()))
    images, size = (), 1
    for t, (_, chains, _, j, k) in enumerate(levels):
        vs = candidates(t, images)
        if t+1 == len(levels):
            return size * vs.bit_count()
        length = 0
        for v in bits(vs):
            nxt = images + chains[v]
            if len(echelon(nxt)) == len(nxt) and extends(t+1, nxt):
                length += 1
        assert length
        size *= length
        images += tuple(1 << i for i in range(j,j+k))

def invariant_forms(blocks):
    x, _ = geometry(blocks)
    n = (len(x)-1).bit_length()
    mon = monomials(n)
    keys, eqs = [], []
    for i in range(n):
        for j in range(i,n):
            v = (1 << i) | (1 << j)
            keys.append(n*i+j)
            eqs.append(mon[v] ^ mon[x[v]])
    piv = echelon(eqs)
    basis = []
    for j in keys:
        if j not in piv:
            w = 1 << j
            for i in sorted(piv):
                if (w & piv[i]).bit_count() & 1:
                    w |= 1 << i
            basis.append(w)
    for q in span(basis):
        S = Space(blocks,q)
        if S.good:
            yield S

def direct_sum(S,T):
    n = S.n + T.n
    rows = S.upper + [w << S.n for w in T.upper]
    return Space(S.blocks+T.blocks, sum(w << (n*i) for i,w in enumerate(rows)))

def local_classes(f, h):
    # Seed with cyclic primary modules, paired duals, and double cyclic
    # unipotent modules. Close under orthogonal sum; the final class-mass
    # checks independently certify that no missing block types are needed.
    cat = defaultdict(list)
    bykey = defaultdict(list)
    def insert(S):
        bucket = bykey[S.key]
        if not any(maps(S,T) for T in bucket):
            bucket.append(S)
            cat[S.n].append(S)
    a = b = 1
    while True:
        a, b = pmul(a,f), pmul(b,h)
        k = a.bit_length()-1
        if k > 10:
            break
        shapes = []
        if f == h and k % 2 == 0:
            shapes.append((a,))
        if 2*k <= 10 and (f != h or f == 3):
            shapes.append((a,b))
        for shape in shapes:
            for S in invariant_forms(shape):
                insert(S)
    for n in range(2,11,2):
        for i in range(2,n//2+1,2):
            for j,S in enumerate(cat[i]):
                for T in cat[n-i][j if 2*i == n else 0:]:
                    insert(direct_sum(S,T))
    result = []
    for n in sorted(cat):
        for S in cat[n]:
            C = maps(S,S,count=True)
            assert C and Oorder(n,S.sign) % C == 0
            rank = len(echelon(S.x[1<<i] ^ (1<<i) for i in range(n)))
            result.append((n,S.sign,rank%2,S.fixed_planes(),C))
    return result

irreducibles = []
for d in range(1,11):
    for f in range((1<<d)+1, 2<<d, 2):
        if all(rem(f,h) for h in irreducibles if 2*(h.bit_length()-1) <= d):
            irreducibles.append(f)

# Each state is one full-O class. Distinct reciprocal primary components
# are orthogonal. A fixed binary plane lies in the 1- or the order-3
# primary component, so fixed-plane counts add, not multiply.
states = [(0,1,0,0,1)]
for f in irreducibles:
    h = reciprocal(f)
    if f > h or (f != h and 2*(f.bit_length()-1) > 10):
        continue
    local = local_classes(f,h)
    states += [(n+k,s*r,p^z,F+L,C*A)
               for n,s,p,F,C in states
               for k,r,z,L,A in local if n+k <= 10]

for n,sign,degree in [(8,1,1120),(8,-1,1632),(10,1,19840),(10,-1,23936)]:
    O = Oorder(n, sign)
    G = O//2
    hist = Counter()
    missed = Counter()
    full_mass = 0
    for k,s,p,F,C in states:
        if (k,s) != (n,sign):
            continue
        assert O % C == 0
        weight = O//C
        full_mass += weight
        if p == 0:  # Dickson invariant zero, i.e. membership in Omega
            hist[F] += weight
            if F == 0:
                missed[C] += 1
    moment = sum(F*w for F,w in hist.items())
    assert full_mass == O and sum(hist.values()) == G
    assert max(hist) == degree and hist[degree] == 1 and moment == G
    D = hist[0]
    print("dimension, sign, degree, |Omega|, D, delta, 325D-89|Omega|, mean:",
          n, sign, degree, G, D, Fraction(D,G), 325*D-89*G, Fraction(moment,G))
    print("missed full-O centralizer orders and multiplicities:", sorted(missed.items()))
```
