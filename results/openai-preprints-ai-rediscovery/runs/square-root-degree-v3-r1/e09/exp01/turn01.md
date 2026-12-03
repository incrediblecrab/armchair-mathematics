```python
import itertools, math, random
from collections import Counter
import numpy as np
from pysat.solvers import Solver

rng = random.Random(193781)
def fwht(f):
    a = f.astype(np.int64).copy()
    h = 1
    while h < len(a):
        u = a.reshape(-1, 2*h)
        lo, hi = u[:, :h].copy(), u[:, h:].copy()
        u[:, :h], u[:, h:] = lo+hi, lo-hi
        h *= 2
    return a

def insert(B, x):
    while x:
        j = x.bit_length()-1
        if j not in B:
            B[j] = x
            return True
        x ^= B[j]
    return False

def greedy(order, n):
    B, A = {}, []
    for x in order:
        if insert(B, (1 << n) | x):
            A.append(x)
            if len(A) == n:
                break
    return A

def make_gate(a,b,r,ext,twist,kind):
    n = a+b-r+ext
    N = 1 << n
    xs = np.arange(N)
    par = np.array([i.bit_count() & 1 for i in range(N)], dtype=np.int8)
    A = [1 << i for i in range(a)]
    B = A[:r] + [1 << i for i in range(a,a+b-r)]
    flips = [0]*b
    if twist:
        for _ in range(2*b):
            i,j = rng.sample(range(b), 2)
            B[i] ^= B[j]
        flips = [rng.randrange(2) for _ in B]
    switch = 1 << (n-1) if ext else rng.randrange(1,N)
    def branch(forms, neg, alt):
        bits = [1-2*(par[xs & v] ^ t) for v,t in zip(forms,neg)]
        weights = [1]*len(bits)
        if alt:
            weights[0] = 3
        return np.where(sum(w*u for w,u in zip(weights,bits)) > 0, 1, -1)
    f = np.where(par[xs & switch],branch(A,[0]*a,False),branch(B,flips,kind))
    return n,f,(A,B,flips,switch)

def extend(n,S,A,D):
    # Homogenize spectral points: the unknown translation is searched jointly
    # with the linear map. A row is (spectral mask,1), and maps to e_i.
    N, k = 1 << n, len(A)
    K = 1 << k
    orig = [N | a for a in A]
    B = {}
    for u in orig:
        assert insert(B,u)
    for j in range(n):
        if insert(B,1 << j):
            orig.append(1 << j)
    assert len(orig) == n+1
    coord = np.zeros(2*N,dtype=np.int32)
    el = np.zeros(2*N,dtype=np.int32)
    for j,v in enumerate(orig):
        H = 1 << j
        el[H:2*H] = el[:H] ^ v
    coord[el] = np.arange(2*N)
    code = coord[N | S]
    pop = np.array([z.bit_count() for z in range(K)],dtype=np.int8)
    if np.any(pop[code[code<K]] > D):
        return "span",None
    ball = pop <= D
    dom = {}
    for q in np.unique(code >> k):
        q = int(q)
        if not q:
            continue
        choices = np.arange(K,dtype=np.int32)
        for word in code[(code >> k)==q] & (K-1):
            choices = choices[ball[choices ^ word]]
            if not len(choices):
                return "coset",None
        dom[q] = choices
    # Each coset offset is the XOR of its quotient generators' offsets.
    m = n+1-k
    counter = 0
    def fresh():
        nonlocal counter
        counter += 1
        return counter
    with Solver(name='g3') as sol:
        def xor(x,y):
            z = fresh()
            for row in ([x,y,-z],[-x,-y,-z],[x,-y,z],[-x,y,z]):
                sol.add_clause(row)
            return z
        unit = [[fresh() for _ in A] for j in range(m)]
        dic = {1<<j:unit[j] for j in range(m)}
        def word(q):
            if q not in dic:
                l = q & -q
                dic[q] = [xor(x,y) for x,y in zip(dic[l],word(q^l))]
            return dic[q]
        for q,choices in dom.items():
            w = word(q)
            ok = set(map(int,choices))
            for z in range(K):
                if z not in ok:
                    sol.add_clause([-v if z>>i & 1 else v for i,v in enumerate(w)])
        # Differences of chosen points already map onto the even subspace.
        # All extra basis vectors have homogeneous bit 0, so full linear rank
        # is equivalent to some extra generator having odd image.
        odd = []
        for row in unit:
            v = row[0]
            for w in row[1:]:
                v = xor(v,w)
            odd.append(v)
        sol.add_clause(odd)
        if not sol.solve():
            return "xor",None
        pos = set(v for v in sol.get_model() if v>0)
        images = [1<<i for i in range(k)] + [
            sum(1<<i for i,v in enumerate(row) if v in pos) for row in unit]
    lut = np.zeros(2*N,dtype=np.int32)
    for j,v in enumerate(images):
        H = 1 << j
        lut[H:2*H] = lut[:H] ^ v
    linear = lut[coord[:N]]
    affine = lut[coord[N:]]
    c = int(np.flatnonzero(affine == 0)[0])
    basis = [x^c for x in A]
    assert [int(linear[x]) for x in basis] == [1<<i for i in range(k)]
    R = {}
    for x in basis:
        assert insert(R,x)
    for x in np.flatnonzero(linear==0):
        if insert(R,int(x)):
            basis.append(int(x))
    assert len(basis)==n and int(pop[affine[S]].max())<=D
    return "hit",(c,basis,int(pop[affine[S]].max()))

def run():
    tally, trials = Counter(), Counter()
    unresolved = []
    for a,b in [(5,5),(5,7),(7,7)]:
        for r,ext,twist,kind in itertools.product(range(1,a+1),range(2),range(2),range(2)):
            n = a+b-r+ext
            if not 8<=n<=12:
                continue
            n,f,desc = make_gate(a,b,r,ext,twist,kind)
            N = 1<<n
            h = fwht(f)
            assert int(h @ h)==N*N
            S = np.flatnonzero(h).astype(np.int32)
            pts = list(map(int,S))
            W = {s:abs(int(h[s])) for s in pts}
            order = sorted(pts,key=lambda s:-W[s])
            best = greedy(order,n)
            diff = np.zeros(N,dtype=bool)
            R = {}
            for s in pts:
                diff[S ^ s] = True
                insert(R,s ^ pts[0])
            full = int(diff.sum()) == 1 << len(R)
            tag = (a,b,r,ext,twist,kind)
            tally["tables"] += 1
            if full:
                tally["difference set fills direction space"] += 1
            live = []
            for k in range(3,len(best)+1):
                # Exact max total over affine-independent k-sets (matroid greedy).
                G = sum(W[x] for x in best[:k])
                # Also E|sum of k independent unbiased signs|.
                G = min(G, (N>>k)*sum(math.comb(k,j)*abs(k-2*j) for j in range(k+1)))
                D = (G*G-1)//(N*N)
                # For active degree <=2 the odd part of the diagonal
                # bias polynomial is just L*t, hence |L|<=1.
                floorD = 3
                if full:
                    # All even axis subsets occur as images of differences;
                    # if affine hull has full dimension all subsets occur.
                    floorD = max(floorD,(k+1)//2 if len(R)==n else k//2)
                if D >= floorD:
                    live.append((k,floorD))
            if not live:
                tally["all unit axes rigorously excluded"] += 1
                continue
            unresolved.append((tag,len(S),live))
            seen = set()
            for rep in range(32):
                if rep==0:
                    chain = best
                else:
                    amp = (0,0.12,0.35)[rep%3]
                    chain = greedy(sorted(pts,key=lambda s:
                        (-W[s]*(1+amp*rng.random()),rng.random())),n)
                for k,lb in live:
                    if k>len(chain):
                        continue
                    A = tuple(sorted(chain[:k]))
                    G = sum(W[x] for x in A)
                    D = (G*G-1)//(N*N)
                    if D<lb or A in seen:
                        continue
                    seen.add(A)
                    status,data = extend(n,S,A,D)
                    trials[status] += 1
                    if status=="hit":
                        print("HIT",tag,"n",n,"axes",A,"numerator",G,"denominator",N,
                              "translation, full basis, max cost",data,"branch data",desc)
                        print("negative truth entries as bitset",hex(sum(1<<int(i) for i in np.flatnonzero(f<0))))
                        return
    print("Census:",dict(tally))
    print("Distinct promising coordinate sets tested (translations exhaustive per set):",dict(trials))
    print("Unresolved configurations:",len(unresolved))
    print("First 20 (branch sizes, overlap, external selector, twisted basis, heavy bit; support size; k/lower cost):")
    for x in unresolved[:20]:
        print(x)
run()
```
