```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def edge(A,i,j):
    A[i] |= 1 << j
    A[j] |= 1 << i

def extend(A,m):
    return [s | ((1 << len(A)) if m >> i & 1 else 0) for i,s in enumerate(A)] + [m]

def pathcount(A,k):
    F = (1 << len(A))-1
    def go(v,left,h):
        if h == k:
            return 1
        return sum(go(z,left & ~A[v],h+1) for z in bits(left & A[v]))
    t = sum(go(v,F ^ (1 << v),1) for v in range(len(A)))
    assert t % 2 == 0
    return t//2

def induced(A,p,cycle=False):
    return all(bool(A[p[i]] >> p[j] & 1) == (j == i+1 or (cycle and j-i == len(p)-1))
               for i,j in combinations(range(len(p)),2))

def sub(A,V):
    return [sum(1 << j for j,y in enumerate(V) if A[x] >> y & 1) for x in V]

def prime(A):
    F = (1 << len(A))-1
    for i,j in combinations(range(len(A)),2):
        M = (1 << i) | (1 << j)
        while M != F:
            new = sum(1 << y for y in bits(F ^ M) if (A[y] & M) not in (0,M))
            if not new:
                return False
            M |= new
    return True

def holes(A,region):
    for k in (4,5,6):
        for W in combinations(bits(region),k):
            for tail in permutations(W[1:]):
                C = (W[0],)+tail
                if C[1]<C[-1] and induced(A,C,True):
                    return C
    return ()

def game(A,d,R=None):
    n = len(A)
    if R is None:
        R = (1 << n)-1
    N = [s | (1 << j) for j,s in enumerate(A)]
    nb = [tuple(bits(s)) for s in N]
    P = list(combinations_with_replacement(range(n),d))
    index = {p:i for i,p in enumerate(P)}
    moves = [tuple({index[tuple(sorted(q))] for q in product(*(nb[i] for i in p))}) for p in P]
    D = [R for p in P]
    for j,p in enumerate(P):
        for c in p:
            D[j] &= ~N[c]
    hist = []
    while True:
        hist.append((sum(x.bit_count() for x in D),sum(bool(x) for x in D)))
        E = []
        for mask in D:
            reach = 0
            for y in bits(mask):
                reach |= N[y]
            E.append(reach)
        new = D[:]
        for j,L in enumerate(moves):
            for q in L:
                new[j] &= E[q]
                if not new[j]:
                    break
        if new == D:
            return hist
        D = new

# Compress the all-seed witness: delete a perfect matching of symbol
# pairs from KG(6,2). All three-cop and hole claims are reverified.
missing = {(0,1),(2,3),(4,5)}
pairs = [q for q in combinations(range(6),2) if q not in missing]
J = [sum(1 << j for j,r in enumerate(pairs) if set(q).isdisjoint(r)) for q in pairs]
h = len(J); F = (1 << h)-1
S = sum(1 << i for i,q in enumerate(pairs) if 0 in q)
D = F ^ S
W = extend(J,S)
print("core pairs in order:",pairs,"S mask:",S)
print("core P4/P5/P6:",[pathcount(J,k) for k in (4,5,6)],
      "core+w+pendant P5/P6:",[pathcount(extend(W,1 << h),k) for k in (5,6)])
print("core+w, two mobile cops with robber confined to core:",game(W,2,F))
print("one hole in D:",holes(J,D))
assert all(holes(J,F & ~(J[u] | (1 << u))) for u in range(h))
print("largest portion of D dominated by two template cops:",max(
    (D & (W[x]|W[y]|(1 << x)|(1 << y))).bit_count()
    for x,y in combinations_with_replacement(range(h+1),2)),"of",D.bit_count())
print("edges left in D by each parked star pair:",[
    sum((J[y]&T).bit_count() for y in bits(T))//2
    for x in bits(S) for T in [D & ~J[x]]])

# Universal transfer: the only edges between old and core are the
# complete bipartite graph (old minus 0) x S. A mixed P6 with at most
# one nonzero old vertex projects to core+w+pendant (or isolated 0).
def cross(x,y):
    if (x in "0R") != (y in "0R"):
        return {x,y} == {"R","S"}
    return None

mixed = [w for w in product("0RSD",repeat=6) if w.count("0")<=1 and w.count("R")>=2
         and set(w)&set("SD") and all((z:=cross(w[i],w[j])) is None or z == (j==i+1)
                                     for i,j in combinations(range(6),2))]
print("unprojectable mixed P6 words:",len(mixed))
assert not mixed

# Find the lexicographically first maximum-overlap seed that yields
# a prime graph, rather than relying on a module to defeat the test.
C = [0]*6
for v in range(6):
    edge(C,v,(v+1)%6)
def graft(old):
    n = len(old)
    return [m | (S << n if i else 0) for i,m in enumerate(old)] + [
        (m << n) | ((1 << n)-2 if S >> i & 1 else 0) for i,m in enumerate(J)]
def find():
    fallback = None
    for x in range(0,64,2):
        for y in range(x,64,2):
            for e in (0,1):
                old = extend(extend(C,x),y | (e << 6))
                p = next((p for p in permutations((2,3,4,6,7))
                          if p[0]<p[-1] and induced(old,p)),None)
                if p is None or pathcount(old,6):
                    continue
                G = graft(old)
                ans = (x,y,e,p,G)
                if fallback is None:
                    fallback = ans
                if prime(G):
                    return ans
    return fallback

x,y,e,p,G = find()
n = len(G)
Kmask = ((1 << n)-1) & ~(G[0]|1)
V = list(bits(Kmask))
K = sub(G,V)
assert set(p)<=set(V)
shared = holes(G,Kmask & ~(G[3] | (1 << 3) | G[p[2]] | (1 << p[2])))
hist = Counter(len(holes(G,Kmask & ~(G[u]|(1 << u)))) for u in range(n))
print("old masks x,y,67-edge; marked P5:",x,y,e,p)
print("G order,size,prime,P4/P5/P6:",n,sum(z.bit_count() for z in G)//2,prime(G),
      [pathcount(G,k) for k in (4,5,6)])
print("K vertices,diameter<=2:",V,all((K[i]>>j&1) or K[i]&K[j]
                                         for i,j in combinations(range(len(K)),2)))
print("all-guard shortest residual holes:",dict(hist),"shared cyclic order:",shared)
print("dominating subsets by size:",{
    d:sum(all(any(j==v or G[v]>>j&1 for v in P) for j in range(n))
          for P in combinations(range(n),d)) for d in (2,3,4)})
for name,A,d,R in [("K",K,2,None),("K",K,3,None),("G confined to core",G,2,F<<8),
                    ("G",G,2,None),("G",G,3,None)]:
    print(name,d,game(A,d,R))
```
