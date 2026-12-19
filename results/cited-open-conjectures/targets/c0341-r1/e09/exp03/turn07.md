```python
from collections import deque
from functools import lru_cache
from itertools import combinations, product
from time import monotonic

# Decide whether ANY eligible odd subdivision of ANY length of the expansion
# chain fails a target coloring. The prefix has terminals x,y; closing it with
# x-v-y gives the seed. An expansion retains the prefix, adds the square
# x-v-y-z-x and a pendant v-u, then uses u,z as the new prefix terminals.
# The next closing vertex lies between u and z.
deadline = monotonic() + 263

def test(k, target, seconds):
    end = min(deadline, monotonic()+seconds)
    L,N = 2*k+1,2*k+3
    lengths = tuple(range(1,2*k,2))
    # Capping lengths at 2k-1 preserves eligibility: every base cycle has
    # at least four other edges. A coloring extends back by two-edge detours.
    if target == 'cycle':
        colors = list(range(L))
        def orb(i,j):
            d = abs(i-j)
            return min(d,L-d)
        adjacent = 1
    else:
        colors = [sum(1<<j for j in c) for c in combinations(range(L),k)]
        def orb(i,j):
            return k-(colors[i]&colors[j]).bit_count()
        adjacent = k
    nc = len(colors)
    spheres = [[0]*(k+1) for _ in colors]
    for i in range(nc):
        for j in range(nc):
            spheres[i][orb(i,j)] |= 1<<j
    rep = [(s&-s).bit_length()-1 for s in spheres[0]]
    def bits(S):
        while S:
            b = S&-S
            yield b.bit_length()-1
            S -= b
    adj = [a[adjacent] for a in spheres]
    def walk(S):
        R = 0
        for i in bits(S):
            R |= adj[i]
        return R
    W = {}
    for i in rep:
        W[i] = [1<<i]
        for j in range(3*max(lengths)):
            W[i].append(walk(W[i][-1]))
    def profile(S):
        return sum(1<<j for j,R in enumerate(spheres[0]) if S&R)
    path = [profile(S) for S in W[0]]
    @lru_cache(maxsize=60000)
    def distances(S,T):
        if S.bit_count()>T.bit_count():
            S,T = T,S
        R = 0
        for i in bits(S):
            for j,B in enumerate(spheres[i]):
                if B&T:
                    R |= 1<<j
        return R
    def apply(rows,old):
        z = 0
        for i in bits(old):
            z |= rows[i]
        return z

    # Transitivity on ordered pairs of each orbit is what makes this a
    # lossless state, not just a local consistency test.
    blocks = {}
    for a,b,c,d in product(lengths,repeat=4):
        if (a,b,c,d) != min((a,b,c,d),(b,a,d,c),(c,d,a,b),(d,c,b,a)):
            continue
        if monotonic()>end:
            print("time limit constructing blocks",target,k,flush=True)
            return None
        rows = tuple(distances(W[0][a]&W[i][b], W[0][c]&W[i][d]) for i in rep)
        # a,b are lengths v-x,v-y; c,d are lengths z-x,z-y.
        g,h,j = min(a+b,c+d),min(a+c,b+d),min(a+d,b+c)
        blocks[(g,h,j,rows)] = (a,b,c,d)
    app = {e:[apply([profile(W[i][e]) for i in rep],S) for S in range(1<<(k+1))]
           for e in lengths}
    @lru_cache(None)
    def trans(S):
        out = {}
        for (g,h,j,rows),abcd in blocks.items():
            R = apply(rows,S)
            for e in lengths:
                out[(g,min(N,h+e),min(N,j+e),app[e][R])] = abcd+(e,)
        return out

    # de,do are shortest simple even/odd terminal paths, capped at N
    # (including infinity). S is the exact relation of target colors.
    parent = {}
    Q = deque()
    for a,b,c in product(lengths,repeat=3):
        q = (N,min(N,a+b+c),path[a+b+c])
        if q not in parent:
            parent[q] = (None,(a,b,c))
            Q.append(q)
    roots = len(Q)
    closures = nodes = 0
    while Q:
        if monotonic()>end:
            print("time limit",target,k,"processed,discovered",nodes,len(parent),flush=True)
            return None
        old = Q.popleft()
        de,do,S = old
        nodes += 1
        for q in range(2,2*max(lengths)+1,2):
            if do+q < N:
                continue
            closures += 1
            if not S&path[q]:
                trace = []
                state = old
                while state is not None:
                    state,step = parent[state]
                    trace.append(step)
                close = next((a,q-a) for a in lengths if q-a in lengths)
                print("failed target only:",target,k,"prefix trace",trace[::-1],
                      "closing lengths",close,"final state",old,flush=True)
                return False
        for (g,H,J,R),abcd_e in trans(S).items():
            # The only new cycles are the even square and a previous
            # x-y path closed through v or z. Paths from the new pendant
            # terminal must go through v, then directly via x or y to z,
            # or cross the old prefix exactly once.
            if do+g<N:
                continue
            new = (min(N,do+J),min(N,H,de+J),R)
            if new not in parent:
                parent[new] = (old,abcd_e)
                Q.append(new)
    print("EXHAUSTED target,k,roots,states,eligible(state,closing-length) checks:",
          target,k,roots,nodes,closures,flush=True)
    return True

for k in (2,3,4,5,6,7,8):
    if monotonic() >= deadline-3:
        break
    ans = test(k,'cycle',55)
    if ans is False and k<=5 and monotonic()<deadline-3:
        test(k,'Kneser',55)
```
