```python
from itertools import combinations, permutations, product
from functools import cache
from time import monotonic

V = tuple(10*a+b for a,b in combinations(range(1,6),2))
P = {v: {w for w in V if not set(str(v)) & set(str(w))} for v in V}
L, R = (34,35,45), (24,25,45)
perms = tuple(permutations(range(3)))

# Endpoint code is 2*colour + has_D_neighbour; colours A,B,C,D = 0,1,2,3.
# Edge digits are always oriented from the left block to the right block.
E = tuple((u,v) for u,v in product(range(7),repeat=2)
          if u//2 != v//2 and not (u&v&1)
          and (u != 6 or v&1) and (v != 6 or u&1))
b = len(E)
assert b == 24

@cache
def options(incoming, local, outside_D, sees_C):
    ans = []
    for i,edge in enumerate(E):
        inside, outside = edge[incoming], edge[1-incoming]
        if (inside == local and (outside == 6) == outside_D
            and not (sees_C and outside//2 == 2)):
            ans.append(i)
    return tuple(ans)

@cache
def triples(a,b1,c):
    return tuple((i*b+j)*b+k for i,j,k in product(a,b1,c))

@cache
def mask3(a,b1,c):
    return sum(1 << t for t in triples(a,b1,c))

def block(deleted, left, right):
    vs = [v for v in V if v not in deleted]
    n = len(vs)
    ports = [vs.index(v) for v in left+right]
    adj = [sum(1<<j for j,w in enumerate(vs) if w in P[v]) for v in vs]
    hood = [0]*(1<<n)
    for m in range(1,1<<n):
        bit = m & -m
        hood[m] = hood[m^bit] | adj[bit.bit_length()-1]
    forbidden = []
    for i in range(n):
        d1 = (1<<i) | adj[i]
        d2 = d1 | hood[d1]
        forbidden.append((d1,d1,d2,d2 | hood[d2]))

    # Guess exactly which external stubs carry an outside D. Two such
    # stubs at 45 would give distinct D vertices at distance two.
    plans = []
    for em in range(1<<len(ports)):
        touched = {ports[j] for j in range(len(ports)) if em>>j&1}
        if len(touched) == em.bit_count():
            plans.append((em,sum(1<<v for v in touched)))

    rows = [0]*(b**3) if left and right else None
    cap = 0
    classes, col = [0]*4, [0]*n
    def rec(i):
        nonlocal cap
        if i < n:
            for c in range(4):
                if classes[c] & forbidden[i][c]:
                    continue
                col[i] = c
                classes[c] ^= 1<<i
                rec(i+1)
                classes[c] ^= 1<<i
            return
        D, nearD, nearC = classes[3], hood[classes[3]], hood[classes[2]]
        for em,tm in plans:
            if tm & (D | nearD):
                continue
            marks = nearD | tm
            if marks & hood[marks]:
                continue
            opts = [options(int(j<len(left)), 2*col[v]+((marks>>v)&1),
                            (em>>j)&1, (nearC>>v)&1)
                    for j,v in enumerate(ports)]
            if not all(opts):
                continue
            if rows is None:
                cap |= mask3(*opts)
                continue
            a1,a2,a3,z1,z2,z3 = opts
            # At the shared port, the two outside neighbours cannot both be C.
            for c_left in (False,True):
                al = tuple(k for k in a3 if (E[k][0]//2 == 2) == c_left)
                zr = tuple(k for k in z3 if not c_left or E[k][1]//2 != 2)
                out = mask3(z1,z2,zr)
                if out:
                    for s in triples(a1,a2,al):
                        rows[s] |= out
    rec(0)
    return cap if rows is None else rows

start = block({13}, (), R)
finish = block({12}, L, ())
rows = block({12,13}, L, R)
print("cap sizes; middle nonempty rows, relation size:",
      start.bit_count(), finish.bit_count(), sum(bool(x) for x in rows),
      sum(x.bit_count() for x in rows), flush=True)

# p means R[p[j]] is joined to L[j]. Final cap always uses identity.
digits = list(product(range(b),repeat=3))
tables = [[rows[(x[p[0]]*b+x[p[1]])*b+x[p[2]]] for x in digits] for p in perms]
def images(S):
    inds = []
    while S:
        bit = S & -S
        inds.append(bit.bit_length()-1)
        S ^= bit
    out = []
    for table in tables:
        t = 0
        for i in inds:
            t |= table[i]
        out.append(t)
    return out

# A common invariant K contained in the initial set and in every T_p(K)
# certifies all words if it meets the accepting cap.
K = start
while True:
    im = images(K)
    print("invariant trial: size, accepting, six image sizes:",
          K.bit_count(), (K&finish).bit_count(), [t.bit_count() for t in im],
          flush=True)
    nxt = K
    for t in im:
        nxt &= t
    if nxt == K:
        break
    K = nxt
print("common invariant accepts:", bool(K & finish), flush=True)

# Explore actual reachable sets. Superset pruning is exact for finding a
# rejecting word: any suffix rejecting a superset rejects its subset too.
sets, words, transitions = [start], [()], []
deadline = monotonic()+100
for i,S in enumerate(sets):
    dest = []
    for j,t in enumerate(images(S)):
        w = words[i]+(j,)
        if not (t & finish):
            print("REJECT", [perms[k] for k in w], "last size", t.bit_count())
            raise SystemExit
        target = next((h for h,z in enumerate(sets) if (z&t)==z), None)
        if target is None:
            target = len(sets)
            sets.append(t)
            words.append(w)
        dest.append(target)
    transitions.append(dest)
    if monotonic()>deadline:
        break
print("retained sets, expanded sets:", len(sets), len(transitions))
if len(sets)<=40:
    for i,s in enumerate(sets):
        print(i, "word", words[i], "size", s.bit_count(), "accepting",
              (s&finish).bit_count(), "successor contains",
              transitions[i] if i<len(transitions) else None)
```
