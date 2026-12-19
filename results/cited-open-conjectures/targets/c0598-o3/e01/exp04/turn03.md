```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def graph(k, S, E, m=1):
    A = [0]*(k+len(S)*m)
    def edge(i,j):
        A[i] |= 1<<j
        A[j] |= 1<<i
    for v in range(k):
        edge(v,(v+1)%k)
    for i,s in enumerate(S):
        for v in bits(s):
            for a in range(m):
                edge(v,k+i*m+a)
    for i,j in E:
        for a in range(m):
            for b in range(m):
                edge(k+i*m+a,k+j*m+b)
    return A

def path(A,k):
    def dfs(v,U,P):
        if len(P)==k:
            return P
        if U.bit_count()<k-len(P):
            return None
        R = U & ~A[v]
        for w in bits(U & A[v]):
            ans = dfs(w,R,P+(w,))
            if ans:
                return ans
    F = (1<<len(A))-1
    for v in range(len(A)):
        ans = dfs(v,F ^ (1<<v),(v,))
        if ans:
            return ans

@lru_cache(None)
def allowed(k,s,t):
    return tuple(e for e in (0,1)
                 if not path(graph(k,[s,t],[(0,1)] if e else []),k))

def restricted_game(A,k,d):
    # Robber uses A. Cops stay on distinct cycle vertices until final capture.
    # A trace vertex represents all its indices; passing covers same-trace moves.
    n = len(A)
    B = [a | 1<<i for i,a in enumerate(A)]
    F = (1<<n)-1
    C = list(combinations(range(k),d))
    idx = {sum(1<<v for v in c):i for i,c in enumerate(C)}
    M = []
    W = []
    for c in C:
        reach = {0}
        threat = 0
        for v in c:
            reach = {u | 1<<w for u in reach for w in ((v-1)%k,v,(v+1)%k)
                     if not (u>>w & 1)}
            threat |= B[v]
        M.append([idx[u] for u in reach])
        W.append(threat)
    rounds = 1
    while True:
        if F in W:
            return rounds,C[W.index(F)]
        Q = [sum(1<<r for r,b in enumerate(B) if not b & ~w) for w in W]
        X = W.copy()
        for i,ns in enumerate(M):
            for j in ns:
                X[i] |= Q[j]
        if X==W:
            return None
        W=X
        rounds+=1

def full_game(A,d):
    # Same recurrence as restricted_game, now unrestricted, with cop stacking.
    from itertools import combinations_with_replacement, product
    B = [a|1<<v for v,a in enumerate(A)]
    N = [tuple(bits(b)) for b in B]
    C = list(combinations_with_replacement(range(len(A)),d))
    ix = {c:i for i,c in enumerate(C)}
    W,M = [],[]
    F = (1<<len(A))-1
    for c in C:
        threat=0
        for v in c:
            threat |= B[v]
        W.append(threat)
        M.append({ix[tuple(sorted(t))] for t in product(*(N[v] for v in c))})
    rounds=1
    while True:
        if F in W:
            return rounds,C[W.index(F)]
        Q=[sum(1<<r for r,b in enumerate(B) if not b & ~w) for w in W]
        X=W.copy()
        for i,ns in enumerate(M):
            for j in ns:
                X[i] |= Q[j]
        if X==W:
            return None
        W=X
        rounds+=1

def eligible(k):
    return [s for s in range(1,1<<k) if s.bit_count()>=2 and
            s not in {1<<v | 1<<((v+1)%k) for v in range(k)}]

def envelope(k,S):
    return graph(k,S,[(i,j) for i,j in combinations(range(len(S)),2)
                      if 1 in allowed(k,S[i],S[j])])

def dihedral(k):
    return [[sum(1<<((o+b*v)%k) for v in bits(s)) for s in range(1<<k)]
            for o in range(k) for b in (1,-1)]

k=6
S0=[s for s in eligible(k) if s.bit_count()<=3]
cy=graph(k,[],[])
miss=[T for T in range(1<<k) if T.bit_count()==3 and
      all((a & ~T) for v,a in enumerate(cy) if T>>v & 1)]
hit={s:sum(1<<j for j,T in enumerate(miss) if not s & ~T) for s in S0}
D=dihedral(k)
def minimal_cores():
    uni=(1<<len(miss))-1
    for S in combinations(S0,5):
        h=0
        for s in S:
            h|=hit[s]
        if h==uni and S==min(tuple(sorted(p[s] for s in S)) for p in D):
            yield S

stats=Counter()
representative={}
for S in minimal_cores():
    stats["5-trace cores up to dihedral"]+=1
    env=envelope(6,S)
    for d in (2,3):
        q=restricted_game(env,6,d)
        stats["envelope",d,q[0] if q else None]+=1
    pairs=list(combinations(range(5),2))
    choices=[allowed(k,S[i],S[j]) for i,j in pairs]
    from itertools import product
    for flags in product(*choices):
        E=[p for p,e in zip(pairs,flags) if e]
        A=graph(6,S,E)
        stats["m=1 pair-compatible"]+=1
        if path(A,6):
            continue
        stats["m=1 P6-free"]+=1
        B=[a|1<<v for v,a in enumerate(A)]
        if any(B[i]|B[j]|B[h]==(1<<len(A))-1 for i,j,h in combinations(range(len(A)),3)):
            continue
        stats["m=1 gamma>3"]+=1
        for d in (1,2,3):
            q=full_game(A,d)
            if q:
                stats["m=1 exact c",d]+=1
                representative.setdefault(d,(S,E,q))
                break
        else:
            print("CHECK candidate",S,E,flush=True)
print("Minimal nonempty cores at k=6:",dict(stats),representative,flush=True)

S=(9,18,21,36,42)
for m in (1,2,6):
    A=graph(6,S,[],m)
    print("Independent attachment control",S,"m",m,
          "P6 witness",path(A,6),"full 1,2 cop solution",
          [full_game(A,d) for d in (1,2)],flush=True)

# For large k the size-2,3 restriction alone is not justified for the game.
# Use every eligible nonempty trace, including larger ones, in this test.
# For k>=8 use dihedral caching of pair constraints to keep the run short.
def global_envelope(k):
    S=eligible(k)
    perms=dihedral(k)
    E=[]
    for i,j in combinations(range(len(S)),2):
        s,t=min((min(p[S[i]],p[S[j]]),max(p[S[i]],p[S[j]])) for p in perms)
        if 1 in allowed(k,s,t):
            E.append((i,j))
    return graph(k,S,E),len(E)

for k in (6,7,8):
    A,ne=global_envelope(k)
    print("All nonempty traces, pairwise Pk compatibility; k,n,between-edges",k,len(A),ne,
          "cycle-only attractor",[(d,restricted_game(A,k,d)) for d in (k-4,k-3)],
          flush=True)
```
