```python
from collections import Counter
from itertools import combinations
from time import monotonic

pairs = {
    "matched": [(14,6,8,13,0,7,11,10,9,3,2,1,5,12,15,4),
                (11,9,6,5,3,12,0,14,13,4,1,8,7,2,15,10)],
    "crossed": [(14,7,3,8,0,2,1,5,10,4,6,12,9,11,15,13),
                (5,11,9,12,3,13,10,14,0,8,4,7,2,6,15,1)]}
u, v = 14, 15

def sh(i,t):
    return i if i >= 14 else 7*(i//7) + (i+t)%7

def translate(f,t):
    return tuple(sh(f[sh(i,-t)],t) for i in range(16))

def inv(f):
    return tuple(f.index(i) for i in range(16))

def develop(pair):
    return [h for f in pair for t in range(7)
            for g in [translate(f,t)] for h in (g,inv(g))]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def extension_search(pair, deadline):
    old = develop(pair)
    # Exact-cover columns: 16 tails, 16 heads, 28 old permutations.
    # A new permutation must agree exactly once with EACH old permutation.
    A = [(i,j) for i in range(16) for j in range(16)
         if i != j and {i,j} != {u,v}]
    ix = {a:p for p,a in enumerate(A)}
    covers = []
    cols = [0]*60
    for p,(i,j) in enumerate(A):
        m = (1<<i) | (1<<(16+j))
        for z,g in enumerate(old,32):
            if g[i] == j:
                m |= 1<<z
        covers.append(m)
        for c in bits(m):
            cols[c] |= 1<<p
    ban = []
    # gap[p][b] gives the arcs that pair with p to spend gap resource b.
    # b=0..2: same direction, abs(t)=1..3; b=3..5: reverse direction.
    gap = []
    for p,(i,j) in enumerate(A):
        m = 1<<ix[j,i]
        for c in bits(covers[p]):
            m |= cols[c]
        ban.append(m)
        row = []
        for reverse in (False,True):
            a,b = (j,i) if reverse else (i,j)
            for d in (1,2,3):
                row.append(sum(1<<ix[sh(a,t),sh(b,t)] for t in (d,-d)))
        gap.append(row)

    # Every remaining factor orbit is uniquely identified by its orbit
    # of unordered neighbor pairs at u. Use inverse and translation to
    # pin one representative with a -> u -> b.
    reps = [(0,d) for d in (1,2,3)] + [(7,7+d) for d in (1,2,3)]
    reps += [(0,7+d) for d in range(7)]
    answers = []
    full = (1<<len(A))-1
    for r,(a,b) in enumerate(reps):
        pins = [ix[a,u],ix[u,b]]
        avail, missing = full, (1<<60)-1
        for p in pins:
            assert (avail>>p)&1
            avail &= ~ban[p]
            missing &= ~covers[p]
        selected = sum(1<<p for p in pins)
        used = 0
        for h in range(6):
            if gap[pins[0]][h] & (1<<pins[1]):
                used |= 1<<h
        found = []
        nodes = 0
        def dfs(av,miss,sel,spent):
            nonlocal nodes
            nodes += 1
            if nodes % 2048 == 0 and monotonic() >= deadline:
                raise TimeoutError
            if not miss:
                assert spent == 63
                f = tuple(dict(A[p] for p in bits(sel))[i] for i in range(16))
                orbit = develop([f])
                assert len(set(orbit)) == 14 and all(
                    sum(x==y for x,y in zip(g,k)) == int(k != inv(g))
                    for g,k in combinations(orbit,2))
                assert all(sum(x==y for x,y in zip(g,k)) == 1
                           for g in orbit for k in old)
                found.append(f)
                return
            best, n = 0, 1000
            for c in bits(miss):
                z = cols[c] & av
                nz = z.bit_count()
                if not nz:
                    return
                if nz < n:
                    best,n = z,nz
                    if n == 1:
                        break
            for p in bits(best):
                new = spent
                for h,mask in enumerate(gap[p]):
                    z = mask & sel
                    if z:
                        if (new>>h)&1 or z & (z-1):
                            break
                        new |= 1<<h
                else:
                    dfs(av & ~ban[p], miss & ~covers[p], sel | (1<<p), new)
        try:
            dfs(avail,missing,selected,used)
        except TimeoutError:
            print("partial orbit",r,"solutions so far",len(found),"nodes",nodes,flush=True)
            break
        answers.append(found)
        print("orbit",r,"pins",a,b,"extensions",len(found),"nodes",nodes,
              "first",found[:1],flush=True)
    return answers

for name,pair in pairs.items():
    print(name,flush=True)
    answers = extension_search(pair,monotonic()+126)
    print(name,"exact counts in completed orbits",[len(L) for L in answers],
          "pair excluded:",any(not L for L in answers),flush=True)
```
