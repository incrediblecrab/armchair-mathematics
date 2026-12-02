```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import gcd, lcm
import time
import networkx as nx

# Self-contained: no imports from earlier runs or saved templates.
start = time.monotonic()
perms = list(permutations(range(3)))
sym = [tuple(3*i+j for i in p for j in q) for p in perms for q in perms]

def labels(seq):
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in seq)

def patterns(s=()):
    i = len(s)
    if i == 9:
        if s == min(labels(s[j] for j in p) for p in sym):
            yield s
        return
    used = set(s[i-i%3:i]) | set(s[i%3:i:3])
    for x in range(min(6, max(s, default=-1)+2)):
        if x not in used:
            yield from patterns(s+(x,))

def bez(a,b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

@lru_cache(None)
def direction(v):
    g = gcd(*v)
    if not g:
        return 0,()
    if next(x for x in v if x) < 0:
        g = -g
    return g,tuple(x//g for x in v)

@lru_cache(None)
def basis(v):
    r = len(v)
    cols = [tuple(int(i==j) for i in range(r)) for j in range(r)]
    w = list(v)
    for j in range(1,r):
        if w[j]:
            a,b = w[0],w[j]
            g,x,y = bez(a,b)
            A,B = cols[0],cols[j]
            cols[0] = tuple(x*u+y*t for u,t in zip(A,B))
            cols[j] = tuple(-(b//g)*u+(a//g)*t for u,t in zip(A,B))
            w[0],w[j] = g,0
    assert w[0] == 1
    return cols

# A row represents c/L + a.z in Q/Z. Each returned plane has
# primitive normal v and equation v.z=p/q, so torsion is retained.
def planes(L,A,B):
    g,v = direction(tuple(x-y for x,y in zip(A[1:],B[1:])))
    if g:
        den = L*abs(g)
        s = (B[0]-A[0])*(1 if g>0 else -1)
        for k in range(abs(g)):
            p = (s+k*L)%den
            h = gcd(p,den)
            yield v,p//h,den//h

def restrict(L,D,plane):
    v,p,q = plane
    M = basis(v)
    K = lcm(L,q)
    rows = []
    for c,*a in D:
        b = [sum(x*y for x,y in zip(a,col)) for col in M]
        rows.append(((c*(K//L)+b[0]*p*(K//q))%K,*b[1:]))
    g = gcd(K,*(row[0] for row in rows))
    return K//g,tuple((row[0]//g,*row[1:]) for row in rows)

def templates():
    Z = (0,)*4
    E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    table = tuple((0,*(x+y for x,y in zip(a,b)))
                  for a in [Z,*E[:2]] for b in [Z,*E[2:]])
    for s in patterns():
        k = max(s)+1
        first = [s.index(i) for i in range(k)]
        states = [(1,table)]
        for j,c in enumerate(s):
            i = first[c]
            if j == i:
                continue
            new = []
            for L,R in states:
                if R[j] == R[i]:
                    new.append((L,R))
                else:
                    new.extend(restrict(L,R,P) for P in planes(L,R[j],R[i]))
            states = new
        for L,R in states:
            if labels(R) != s:
                continue
            r = len(R[0])-1
            D = [R[j]+(0,)*(6-k) for j in first]
            D += [(0,)+(0,)*r+tuple(int(i==j) for j in range(6-k))
                  for i in range(6-k)]
            yield s,(s[0],s[3],s[6]),L,tuple(D)

terms = {t:list(combinations_with_replacement(range(6),t)) for t in (2,3)}

def strata(L,D,t,last=-1):
    if len(set(D)) != 6:
        return
    yield L,D
    if len(D[0]) == 1:
        return
    sums = [tuple(map(sum,zip(*(D[i] for i in I)))) for I in terms[t]]
    cuts = {}
    index = 0
    for i,A in enumerate(sums):
        for j in range(i):
            for P in planes(L,A,sums[j]):
                cuts.setdefault(P,index)
            index += 1
    # For any target point, take its least not-yet-forced equality.
    # This gives an increasing path all the way to its signature.
    for P,index in cuts.items():
        if index > last:
            K,R = restrict(L,D,P)
            yield from strata(K,R,t,index)

def generic(L,D):
    r = len(D[0])-1
    b = 1+6*max((abs(x) for row in D for x in row[1:]),default=0)
    n = L*b**r
    vals = []
    for row in D:
        v = 0
        for x in row:
            v = v*b+x
        vals.append(v%n)
    # Reduction modulo b successively shows no unequal triple sums
    # collide: every coefficient difference has absolute value < b.
    g = gcd(n,*vals)
    return n//g,tuple(v//g for v in vals)

def dsig(n,D):
    return bytes(labels((x-y)%n for x in D for y in D))

@lru_cache(None)
def poolsize(sig,anchor):
    dd = [sig[i:i+6] for i in range(0,36,6)]
    cols = [sum(1<<dd[i][j] for i in range(6)) for j in range(6)]
    X = sum(1<<dd[i][0] for i in anchor)
    hosts = [j for j in range(6) if not X&~cols[j] and cols.index(cols[j])==j]
    if len(hosts)<3:
        return len(hosts),0
    hit = [0]*(1+max(sig))
    for i,row in enumerate(dd):
        for h in row:
            hit[h] |= 1<<i
    stab = hit.count(63)
    pool = {0}
    for A in range(1,64):
        if sum(not A&~H for H in hit) >= 3*stab:
            for j in hosts:
                pool.add(sum(1<<dd[i][j] for i in range(6) if A>>i&1))
    return len(hosts),len(pool)

def solve(n,D,anchor,expected):
    X = {D[i] for i in anchor}
    def host(h):
        return tuple(sorted((d+h)%n for d in D))
    H0 = {host(-d) for d in D if X.issubset(host(-d))}
    U = sorted(set().union(*H0))
    pointbit = {v:1<<i for i,v in enumerate(U)}
    allH = {host((u-d)%n):(u-d)%n for u in U for d in D}
    shifts = list(allH.values())
    inc = {u:sum(1<<j for j,H in enumerate(allH) if u in H) for u in U}
    W = {}
    for H in H0:
        for a in range(64):
            mask = 0
            w = (1<<len(allH))-1
            for i,u in enumerate(H):
                if a>>i&1:
                    mask |= pointbit[u]
                    w &= inc[u]
            if w.bit_count() >= 3:
                W[mask] = w
    assert len(W) == expected
    bad = nx.Graph()
    V = sorted(W)
    bad.add_nodes_from(V)
    for i,v in enumerate(V):
        bad.add_edges_from((v,u) for u in V[:i] if not W[u]&W[v])
    answer = []
    while bad:
        v = min(bad,key=bad.degree.__getitem__)
        if bad.degree[v]>1:
            break
        neighbors = list(bad[v])
        answer.append(v)  # A maximum independent set can always take a leaf.
        bad.remove_nodes_from([v,*neighbors])
    for C in nx.connected_components(bad):
        clique,_ = nx.max_weight_clique(nx.complement(bad.subgraph(C)),weight=None)
        answer.extend(clique)
    assert all(W[u]&W[v] for u in answer for v in answer)
    if len(answer)>=65:
        answer = answer[:65]
        O = [tuple(x for x in U if m&pointbit[x]) for m in answer]
        cert = []
        for i,u in enumerate(answer):
            row = []
            for j,v in enumerate(answer[:i+1]):
                common = W[u]&W[v]
                h = shifts[(common&-common).bit_length()-1]
                assert (set(O[i])|set(O[j])).issubset(host(h))
                row.append(h)
            cert.append(row)
        print("WIN n,D,X,omissions,lower-triangular host shifts:",
              n,D,sorted(X),O,cert,flush=True)
        raise SystemExit
    return len(answer)

T = list(templates())
dimcounts = Counter((max(s)+1,len(D[0])-1) for s,a,L,D in T)
assert sorted(dimcounts.items()) == [
    ((3,3),2),((4,2),2),((5,1),4),((5,2),2),((6,1),7),((6,2),1)]
print("Connected templates:",sorted(dimcounts.items()),flush=True)
total = Counter()
allopt = Counter()
examples = {}
for i,(s,a,L,D) in enumerate(T):
    counts = Counter()
    seen2,seen3 = set(),set()
    opt = Counter()
    for K,R in strata(L,D,2):
        n,V = generic(K,R)
        sig = dsig(n,V)
        h,p = poolsize(sig,a)
        counts["pair_strata"] += 1
        if sig not in seen2:
            seen2.add(sig)
            counts["few_hosts" if h<3 else "small_pool" if p<=64 else "large_pool"] += 1
        if p<=64:
            continue
        for J,S in strata(K,R,3):
            m,U = generic(J,S)
            if dsig(m,U) != sig:
                continue
            key = bytes(labels((U[x]+U[y]+U[z])%m for x,y,z in terms[3]))
            if key in seen3:
                continue
            seen3.add(key)
            w = solve(m,U,a,p)
            opt[p,w] += 1
            examples.setdefault((p,w),(m,U,tuple(U[j] for j in a)))
    counts["refined_large_signatures"] = len(seen3)
    total.update(counts)
    allopt.update(opt)
    print("template",i,"k",max(s)+1,dict(counts),
          "(pool,exact clique):",sorted(opt.items()),
          "sec",round(time.monotonic()-start,1),flush=True)
print("COMPLETE totals:",dict(total))
print("(pool,exact clique): counts and one (n,D,X) each")
for key,count in sorted(allopt.items()):
    print(key,count,examples[key])
```
