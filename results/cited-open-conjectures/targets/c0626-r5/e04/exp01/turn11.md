```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

# Nine heavy types: classify all THREE light types simultaneously in C4^5.
# A packet is 16 upstairs terms. The nine heavy capacities are 3 packets;
# each light capacity is 0,1,2. Equal labels remain distinct formal types.
# Count assignments, not just independent one- and two-type extensions.

def sx(cols):
    a = [0]
    for v in cols:
        a += [x ^ v for x in a]
    return a

def xor(seq):
    v = 0
    for x in seq:
        v ^= x
    return v

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def shapes(r):
    free = [x for x in range(1 << (r+1)) if x.bit_count() in (3,5)]
    pool = set(combinations(free,8-r))
    maps = [{x:xor(1 << p[i] for i in bits(x)) for x in free}
            for p in permutations(range(r+1))]
    while pool:
        a = min(pool)
        orb = {tuple(sorted(t[x] for x in a)) for t in maps}
        pool -= orb
        yield a,len(orb)

def parents(p,r):
    n = len(p)
    px = sx(p)
    layers = [set() for _ in range(n+1)]
    for s,x in enumerate(px):
        layers[s.bit_count()].add(x)
    A = [(1<<32)-1]*(1<<(n-r-1))
    for u,x in enumerate(px):
        w = u.bit_count()
        if x or w%2:
            continue
        carry = sum(((sum((p[i]>>j)&1 for i in bits(u))//2)&1)<<j for j in range(5))
        for t in (4,20):
            z = (t-w)//2
            if 0 <= z <= n:
                for v in layers[z]:
                    A[u>>(r+1)] &= ~(1<<(carry^v))
    def visit(h,xs):
        if len(h) == n-r-1:
            yield h
            return
        k = len(xs)
        for v in range(32):
            ys = [y^v for y in xs]
            if all(A[k+j]>>y&1 for j,y in enumerate(ys)):
                yield from visit(h+(v,),xs+ys)
    if A[0]&1 and all(A):
        yield from visit((),[0])

def high_orbits(ps,p,r):
    pos = {v:i for i,v in enumerate(p)}
    ident = tuple(range(9))
    group,gens,trans = {ident},[],[]
    for q in permutations(p,r+1):
        lin = sx([q[0]^v for v in q[1:]])
        if len(set(lin)) != 1<<r:
            continue
        im = [q[0]^lin[v] for v in p]
        if not all(v in pos for v in im):
            continue
        perm = tuple(pos[v] for v in im)
        if perm in group:
            continue
        gens.append(perm)
        group,stack = {ident},[ident]
        while stack:
            a = stack.pop()
            for b in gens:
                v = tuple(a[t] for t in b)
                if v not in group:
                    group.add(v)
                    stack.append(v)
        inv = {y:x for x,y in enumerate(lin)}
        L = tuple(inv[t % (1<<r)] ^ (t & ~((1<<r)-1)) for t in range(32))
        carry = []
        for v,y in zip(p,im):
            hh = 0
            for j in range(r):
                raw = sum((((y>>k)&1)-((q[0]>>k)&1))*((L[1<<k]>>j)&1)
                          for k in range(r))
                hh |= (((raw-((v>>j)&1))//2)&1)<<j
            carry.append(hh)
        ops = []
        for i in range(r+1,9):
            idx = [i]+[j+1 for j in bits(p[i])]
            if p[i].bit_count()%2 == 0:
                idx.append(0)
            m = xor(1 << (perm[t]-r-1) for t in idx if perm[t]>r)
            ops.append((m,xor(carry[t] for t in idx)))
        trans.append((L,ops))
    remaining = set(ps)
    while remaining:
        h = remaining.pop()
        count,stack = 0,[h]
        while stack:
            a = stack.pop()
            count += 1
            X = sx(a)
            out = [tuple(L[X[m]]^b for m,b in ops) for L,ops in trans]
            if r == 4:
                out.extend(tuple(v^((1<<j) if v&16 else 0) for v in a)
                           for j in range(4))
            for z in out:
                assert z in ps
                if z in remaining:
                    remaining.remove(z)
                    stack.append(z)
        yield h,count

C = np.arange(1024,dtype=np.uint16)
ADD = C[:,None]^C[None,:]^(((C[:,None]&C[None,:])&31)<<5)
DBL = (C&31)<<5
NEG = C^DBL
mul = [None,list(range(1024)),DBL.tolist()]
def rec(gs,caps):
    F = np.zeros(1024,dtype=np.uint64)
    F[0] = 1
    for g,c in zip(gs,caps):
        for _ in range(c):
            F |= F[ADD[NEG[g]]]<<1
    return F

def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")

def classify(g,r):
    F = rec(g,[3]*9)
    assert int(F[0]) & ((1<<4)|(1<<20)) == 0
    # x,y,z below are NEGATIVE light labels. holes[k][v] iff k selected
    # light packets of negative sum v cannot complete either target.
    holes = [None]+[(F & sum(1<<(t-k) for t in (4,20) if t>=k))==0
                    for k in range(1,7)]
    S = {1:pack(holes[1]),2:pack(holes[1]&holes[2][DBL])}
    counts = {(1,):S[1].bit_count(),(2,):S[2].bit_count()}
    if not S[1]:
        return counts
    tab = {}
    def row(k,l):
        if (k,l) not in tab:
            arr = holes[k][ADD if l==1 else ADD[:,DBL]]
            packed = np.packbits(arr,axis=1,bitorder="little")
            tab[k,l] = [int.from_bytes(b.tobytes(),"little") for b in packed]
        return tab[k,l]
    pair = {}
    for a,b in product((1,2),repeat=2):
        p = [0]*1024
        for x in bits(S[a]):
            v = S[b]
            for i,j in product(range(1,a+1),range(1,b+1)):
                v &= row(i+j,j)[mul[i][x]]
            p[x] = v
        pair[a,b] = p
        if a>=b:
            counts[a,b] = sum(v.bit_count() for v in p)
    for a,b,c in ((1,1,1),(2,1,1),(2,2,1),(2,2,2)):
        if not counts[a,b] or not counts[b,c]:
            continue
        funcs = [(mul[i],mul[j],row(i+j+l,l))
                 for i,j,l in product(range(1,a+1),range(1,b+1),range(1,c+1))]
        count = 0
        checked = False
        for x in bits(S[a]):
            # For rank 4, e5 -> e5+2h fixes every core point, whose
            # fifth coordinate is even. For odd-fifth x its orbit
            # comprises all 32 high words at the given parity.
            if r==4 and x&16 and x>>5:
                continue
            weight = 32 if r==4 and x&16 else 1
            rules = [(u[x],v,table) for u,v,table in funcs]
            for y in bits(pair[a,b][x]):
                Z = pair[a,c][x] & pair[b,c][y]
                for ix,iy,table in rules:
                    if not Z:
                        break
                    Z &= table[int(ADD[ix,iy[y]])]
                if Z:
                    count += weight*Z.bit_count()
                    if not checked:
                        z = next(bits(Z))
                        R = rec(g+[int(NEG[t]) for t in (x,y,z)],[3]*9+[a,b,c])
                        assert not int(R[0]) & ((1<<4)|(1<<20))
                        checked = True
        counts[a,b,c] = count
    return counts

for r,expected,eligible in [(4,155660,132140),(5,706380,26220)]:
    bymax,possible,assignments = Counter(),Counter(),Counter()
    for extra,weight in shapes(r):
        p = (0,)+tuple(1<<j for j in range(r))+tuple(x>>1 for x in extra)
        ps = set(parents(p,r))
        if not ps:
            continue
        for h,ow in high_orbits(ps,p,r):
            k = weight*ow
            g = [a|(b<<5) for a,b in zip(p,(0,)*(r+1)+h)]
            result = classify(g,r)
            bymax[max([0]+[sum(s) for s,v in result.items() if v])] += k
            for s,v in result.items():
                if v:
                    possible[s] += k
                    assignments[s] += k*v
    assert sum(bymax.values())==expected
    assert sum(v for s,v in bymax.items() if s>=2)==eligible
    assert assignments[(1,)] == {4:80090160,5:4826640}[r]
    assert assignments[(2,)] == {4:522240,5:37620}[r]
    print("rank",r,"parents by maximum total light packets:",sorted(bymax.items()))
    for s in sorted(possible,key=lambda s:(sum(s),s)):
        print("light capacities (zero slots suppressed), eligible parents,",
              "ordered active-label assignments:",s,possible[s],assignments[s])
    print("excess over threshold at bucket maxima for light total E:",
          [(E,16*E-23) for E in sorted(bymax) if E>=2],flush=True)
```
