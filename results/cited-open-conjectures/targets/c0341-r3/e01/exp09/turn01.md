```python
from itertools import product, combinations
from functools import reduce
from operator import or_
from time import monotonic

def search(n, k):
    start = monotonic()
    q = 2*k
    x, y = n, n+1
    E = [(x,i) for i in range(n)] + [(y,i) for i in range(n)] + [(i,(i+1)%n) for i in range(n)]
    m = len(E)
    N = q**m
    full = (1 << N)-1

    # Digit d encodes length d+1, except the last digit means "delete".
    # Every path of length >=2k permits ANY endpoint k-sets in [2k+1].
    # Thus deleting those paths is an exhaustive reduction for an upper bound.
    digit = []
    for e in range(m):
        run = q**e
        h = (1 << run)-1
        period = q*run
        for _ in range(m-e-1):
            h = sum(h << (j*period) for j in range(q))
            period *= q
        digit.append([h << (j*run) for j in range(q)])

    adj = [[] for _ in range(n+2)]
    for e,(a,b) in enumerate(E):
        adj[a].append((b,e))
        adj[b].append((a,e))
    cycles = []
    def visit(s, vs, es):
        for u,e in adj[vs[-1]]:
            if u == s and len(vs)>=3 and vs[1]<vs[-1]:
                cycles.append(es+(e,))
            elif u>s and u not in vs and len(vs)<2*k+1:
                visit(s, vs+(u,), es+(e,))
    for s in range(n+2):
        visit(s,(s,),())

    short = {}
    def badlengths(r):
        if r not in short:
            out = []
            def rec(t, left, a):
                if not t:
                    if (2*k+1-left)%2:
                        out.append(tuple(a))
                    return
                for l in range(1,min(q-1,left-t+1)+1):
                    rec(t-1,left-l,a+[l-1])
            rec(r,2*k+1,[])
            short[r] = out
        return short[r]
    eligible = full
    for cyc in cycles:
        for ds in badlengths(len(cyc)):
            h = digit[cyc[0]][ds[0]]
            for e,d in zip(cyc[1:],ds[1:]):
                h &= digit[e][d]
            eligible &= ~h

    def table(ok,types):
        return [[reduce(or_,(digit[e][d] for d in range(q)
                              if d==q-1 or ok(d+1,t)),0)
                 for t in range(types)] for e in range(m)]

    parity = table(lambda l,t: l%2==t,2)
    bip = 0
    for bits in product(range(2),repeat=n+1):
        col = bits+(0,)
        h = eligible
        for e,(a,b) in enumerate(E):
            h &= parity[e][col[a]^col[b]]
        bip |= h
    del parity

    g = 2*k+1
    walk = [{(2*j-l)%g for j in range(l+1)} for l in range(q)]
    cm = table(lambda l,t:t in walk[l],k+1)
    def dist(a,b):
        d = (a-b)%g
        return min(d,g-d)

    # Exact Boolean bag transfer for a C_(2k+1) coloring.  Bit positions
    # are distinct length vectors, not probabilities. Fix x by rotation.
    cc = bip
    for b in range(k+1):
        spokes = [[cm[i][dist(0,t)] & cm[n+i][dist(b,t)]
                   for t in range(g)] for i in range(n)]
        for a in range(g):
            dp = [0]*g
            dp[a] = (eligible & ~cc) & spokes[0][a]
            for i in range(1,n):
                dp = [spokes[i][t] & reduce(or_,(z & cm[2*n+i-1][dist(s,t)]
                                                   for s,z in enumerate(dp) if z),0)
                      for t in range(g)]
            cc |= reduce(or_,(z & cm[3*n-1][dist(s,a)] for s,z in enumerate(dp)),0)
    rem = eligible & ~cc
    print("n,k",n,k,"vectors",N,"eligible",eligible.bit_count(),
          "nonbipartite",(eligible^bip).bit_count(),"not_C",rem.bit_count(),
          flush=True)
    del cm,spokes,cc,bip
    if not rem:
        return

    # A (2k+1:k) coloring gives integral bag masses: one bit assignment
    # per palette element.  Length 2s requires intersection >=k-s;
    # length 2s+1 requires intersection <=s. Both are also sufficient.
    def ok(l,t):
        return t<=l//2 if l%2 else t>=k-l//2
    km = table(ok,k+1)
    sets = [sum(1<<j for j in a) for a in combinations(range(g),k)]
    inter = [[(a&b).bit_count() for b in sets] for a in sets]
    p = len(sets)
    poles = [inter[0].index(t) for t in range(k+1)]
    def witness(L):
        def permits(e,a,b):
            return L[e]==q or ok(L[e],inter[a][b])
        for b in poles:
            allowed = [[t for t in range(p) if permits(i,0,t) and permits(n+i,b,t)]
                       for i in range(n)]
            for a in allowed[0]:
                dp = {a:(a,)}
                for i in range(1,n):
                    nxt = {}
                    for t in allowed[i]:
                        for s,path in dp.items():
                            if permits(2*n+i-1,s,t):
                                nxt[t] = path+(t,)
                                break
                    dp = nxt
                for s,path in dp.items():
                    if permits(3*n-1,s,a):
                        return path+(0,b)
        return None

    wins = 0
    fails = []
    while rem:
        j = (rem & -rem).bit_length()-1
        L = tuple((j//(q**e))%q+1 for e in range(m))
        c = witness(L)
        if c is None:
            fails.append(L)
            rem ^= 1<<j
            if len(fails)>=5:
                break
        else:
            h = full
            for e,(a,b) in enumerate(E):
                h &= km[e][inter[c[a]][c[b]]]
            assert (h>>j)&1
            rem &= ~h
            wins += 1
    print("Kneser witness boxes",wins,"uncolorable samples",fails,
          "unprocessed",rem.bit_count(),"seconds",round(monotonic()-start,1),flush=True)

for n,k in [(3,2),(4,2),(3,3)]:
    search(n,k)
```
