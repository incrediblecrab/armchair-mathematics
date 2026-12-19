```python
from collections import Counter
from functools import lru_cache
from random import Random
from time import monotonic

# Lemma 1 with unit edge costs: alpha >= ceil((n-floor(m/9))/2).
# Compute the extremal number of chords using only necessary face lengths.
def face_cap(L):
    return max(q for q in range(L) if
               L+2*q >= 4*(q+1) + (5 if L%2 else 0))

print("C16 chord cap:", face_cap(16))
print("one/two/three C16 fills: max net edges, guaranteed alpha minus 3d:",
      [(p, p*(face_cap(16)-1), (3-(p*(face_cap(16)-1))//9)//2)
       for p in (1,2,3)])
print("depth-8 puncture: (degree, max edges, guaranteed alpha)",
      [(t, (m:=72-t+face_cap(7*t)), (58-m//9)//2) for t in range(3,10)])

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def host(seed):
    rng = Random(seed)
    F = [tuple(range(9)),tuple(reversed(range(9)))]
    moves = []
    for h in range(1,8):
        O = [[] for _ in range(7*h+2)]
        for f,P in enumerate(F):
            for i,v in enumerate(P):
                O[v].append((f,i))
        y = rng.choice([v for v in range(len(O)) if len(O[v])==2])
        f,i = rng.choice(O[y])
        moves.append((y,f))
        P = F[f]
        n = len(O)
        path = (y,)+tuple(range(n+1,n+7))+(n,)
        F[f] = P[:i]+(n,)+P[i+1:]
        F.extend([(P[i-1],)+path,(P[(i+1)%9],)+path[::-1]])
    return F,moves

def incidence(F):
    H = [0]*58
    cav = []
    half = {}
    for f,P in enumerate(F):
        for i,u in enumerate(P):
            v = P[(i+1)%9]
            H[u] |= 1<<v
            if (v,u) not in half:
                half[u,v] = f,i
                continue
            g,j = half.pop((v,u))
            Q = F[g]
            p = P[i+1:]+P[:i+1]
            q = Q[j+1:]+Q[:j+1]
            R = p+q[1:-1]
            if len(set(R))==16:
                cav.append((f,g,u,v,R))
    assert not half
    return H,cav

def w6(H,u):
    s = 1<<u
    for _ in range(6):
        t = 0
        for v in bits(s):
            t |= H[v]
        s = t
    return s

def flip(F,H,cav,x,rng):
    order = [(c,j) for c in cav for j in range(1,8)]
    rng.shuffle(order)
    greed = rng.randrange(5)!=0
    if greed:
        order.sort(key=lambda cj: -(x in (cj[0][4][cj[1]],cj[0][4][cj[1]+8])))
    for (f,g,u,v,R),j in order:
        if x in (u,v) and (greed or rng.randrange(4)):
            continue
        a,b = R[j],R[j+8]
        if H[a] & (1<<b):
            continue
        H[u] ^= 1<<v
        H[v] ^= 1<<u
        ok = not w6(H,a)&(1<<b)
        H[u] ^= 1<<v
        H[v] ^= 1<<u
        if ok:
            P = R[j:]+R[:j]
            F[f],F[g] = P[:9],P[8:]+P[:1]
            return u,v,a,b

def boundary(F,x):
    arcs = {}
    for P in F:
        if x in P:
            i = P.index(x)
            Q = P[i+1:]+P[:i]
            assert Q[0] not in arcs
            arcs[Q[0]] = Q
    v = start = min(arcs)
    out = []
    while arcs:
        Q = arcs.pop(v)
        out.extend(Q[:-1])
        v = Q[-1]
    assert v == start
    return tuple(out)

def oracle(H):
    @lru_cache(None)
    def a(s):
        if not s:
            return 0
        high = -1
        for v in bits(s):
            d = (s&H[v]).bit_count()
            if d <= 1:
                return 1+a(s & ~((1<<v)|H[v]))
            if d > high:
                high,piv = d,v
        comp = front = s & -s
        while front:
            t = 0
            for v in bits(front):
                t |= H[v]
            front = t&s&~comp
            comp |= front
        if comp != s:
            return a(comp)+a(s^comp)
        if high==2:
            return s.bit_count()//2
        t = s ^ (1<<piv)
        return max(a(t),1+a(t & ~H[piv]))
    return a

def dissection_cap(R,allow):
    # Max number of chords in a polygon dissection with individually legal
    # sides and no facial walks of length 3,5,7. Duplicate edge realizations
    # and short NONfacial odd cycles are still relaxed. dp counts faces.
    L = len(R)
    neg = -9999
    dp = [[neg]*L for _ in range(L)]
    for i in range(L-2,-1,-1):
        dp[i][i+1] = 0
        p = [[neg]*8 for _ in range(L)]
        for j in range(i+1,L):
            v = p[j]
            for k in range(i+1,j):
                z = dp[k][j]
                if z < 0:
                    continue
                w = p[k]
                for r in range(1,7):
                    v[r+1] = max(v[r+1],w[r]+z)
                v[7] = max(v[7],w[7]+z)
            if j>i+1 and ((i,j) in allow or (i==0 and j==L-1)):
                b = max(v[3],v[5],v[7])
                if b>=0:
                    dp[i][j] = 1+b
            v[1] = dp[i][j]
    assert dp[0][-1]>=1
    return dp[0][-1]-1

rows = {}
leads = []
def probe(F,G,x,seed,moves,flips):
    t = G[x].bit_count()
    row = rows.setdefault(t,Counter())
    row["punctures"] += 1
    H = G.copy()
    for u in bits(H[x]):
        H[u] &= ~(1<<x)
    H[x] = 0
    if sum(s.bit_count()>=3 for s in H)<=14:
        row["core_skip"] += 1
        return
    R = boundary(F,x)
    assert len(R)==7*t
    full = ((1<<58)-1) ^ (1<<x)
    superH = H.copy()
    reach = {u:w6(H,u) for u in set(R)}
    allow = set()
    for j,b in enumerate(R):
        for i in range(j-1):
            a = R[i]
            if a!=b and not (H[a]|reach[a]) & (1<<b):
                allow.add((i,j))
                superH[a] |= 1<<b
                superH[b] |= 1<<a
    A = oracle(superH)
    ubhost = A(full)
    A.cache_clear()
    row["allchords_alpha_"+str(ubhost)] += 1
    if ubhost>=25:
        row["survivor"] += 1
        return
    c = dissection_cap(R,allow)
    assert c <= face_cap(len(R))
    row["cap_minus_required_"+str(c-t-9)] += 1
    if c < t+9:
        return
    if len(leads)<3:
        leads.append((seed,moves,flips[:],x,t,c,ubhost,tuple(F)))

deadline = monotonic()+190
seen = set()
stats = Counter()
for seed in range(1200):
    F,moves = host(seed)
    H,cav = incidence(F)
    rng = Random(31+3533*seed)
    x = rng.choice([v for v in range(58) if H[v].bit_count()>=3])
    flips = []
    for h in range(65):
        if monotonic()>=deadline:
            break
        t = H[x].bit_count()
        stats["max_degree_targeted"] = max(stats["max_degree_targeted"],t)
        if t>=6 and (h%4==0 or len(flips)>0 and x in flips[-1][2:]):
            key = (x,tuple(H))
            if key not in seen:
                seen.add(key)
                probe(F,H,x,seed,moves,flips)
        mv = flip(F,H,cav,x,rng)
        if mv is None:
            break
        stats["exchanges"] += 1
        flips.append(mv)
        H,cav = incidence(F)
    stats["hosts"] += 1
    if monotonic()>=deadline:
        break
print("Exchange sampling:",dict(stats))
for t,row in sorted(rows.items()):
    print(t,dict(sorted(row.items())))
for seed,moves,flips,x,t,c,A,F in leads:
    print("UNRESOLVED (not a counterexample): seed, x, degree, relaxed chord cap, relaxed alpha:",
          seed,x,t,c,A,"oriented faces:",F)
```
