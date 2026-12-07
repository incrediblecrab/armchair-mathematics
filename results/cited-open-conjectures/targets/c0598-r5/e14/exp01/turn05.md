```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

E = list(combinations(range(5), 2))
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(vs):
    return sum(1 << v for v in vs)

def seed(h):
    A = [0]*11
    def edge(u,v):
        A[u] |= 1<<v
        A[v] |= 1<<u
    for t in range(1,6):
        edge(0,t)
        edge(t,t+5)
    for k,(i,j) in enumerate(E):
        if not (h>>k&1):
            edge(i+1,j+1)
    return tuple(A)

def add(A,m):
    return tuple(a | ((m>>i&1)<<len(A)) for i,a in enumerate(A)) + (m,)

def priv(m):
    q = m & 63
    return q if q and not q&1 and not q&(q-1) else 0

# Every nonzero witness-edge seed was excluded in turn 3. Consequently
# NO two private vertices at distinct leaves can be adjacent: choose them
# both in the transversal and choose arbitrary witnesses at the other leaves.
bad5, bad4 = {}, {}
for p in permutations(range(6)):
    e = {tuple(sorted(z)) for z in zip(p,p[1:])}
    k5 = sum((z in e)<<k for k,z in enumerate(E))
    b5 = sum(((i,5) in e)<<i for i in range(5))
    bad5.setdefault(k5,set()).add(b5)
    k4 = sum((z in e)<<k for k,z in enumerate(combinations(range(4),2)))
    b4 = sum(((i,4) in e)<<i for i in range(4))
    bad4.setdefault(k4,{}).setdefault(b4,set()).add((b5&15,b5>>4))

def key(A,S):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(combinations(S,2)))

def classes(Y,full,S):
    a = [full]
    for v in S:
        col = Y[v]
        a = [b & ~col for b in a]+[b & col for b in a]
    return a

def columns(X,n):
    return [sum(1<<k for k,m in enumerate(X) if m>>v&1) for v in range(n)]

def initial(A):
    X = [m for m in range(2048) if m&63 and
         not any(m>>v&1 and priv(m) and priv(m)!=priv(A[v]) for v in range(6,11))]
    full = keep = (1<<len(X))-1
    Y = columns(X,11)
    for S in combinations(range(11),5):
        rules = bad5.get(key(A,S))
        if rules:
            a = classes(Y,full,S)
            for v in rules:
                keep &= ~a[v]
    return [X[k] for k in bits(keep)]

def components(A,S):
    while S:
        seen = todo = S & -S
        while todo:
            b = todo & -todo
            todo ^= b
            more = S & ~seen & ~A[b.bit_length()-1]
            todo |= more
            seen |= more
        yield seen
        S &= ~seen

class Node:
    def __init__(self,A,X):
        self.A, self.X, self.n = A, X, len(A)
        self.Y = Y = columns(X,self.n)
        self.full = full = (1<<len(X))-1
        self.live = full
        self.R = R = [[full]*len(X) for _ in (0,1)]
        P = {}
        for k,m in enumerate(X):
            P[priv(m)] = P.get(priv(m),0) | (1<<k)
        for k,m in enumerate(X):
            if priv(m):
                R[1][k] &= P[priv(m)] | P.get(0,0)
        for S in combinations(range(self.n),4):
            rules = bad4.get(key(A,S))
            if not rules:
                continue
            cols = classes(Y,full,S)
            for u,ls in rules.items():
                if not cols[u]:
                    continue
                ban = [0,0]
                for v,e in ls:
                    ban[e] |= cols[v]
                if ban[0] or ban[1]:
                    for k in bits(cols[u]):
                        R[0][k] &= ~ban[0]
                        R[1][k] &= ~ban[1]

    def child(self,k):
        X = [self.X[j] for j in bits(self.R[0][k]&self.live)]
        X.extend(self.X[j]|(1<<self.n) for j in bits(self.R[1][k]&self.live))
        return Node(add(self.A,self.X[k]),X)

    def structural(self):
        # A set of <=3 vertices, or a biclique of <=5 vertices, must
        # have a vertex outside its closed neighborhood. Impose this
        # both on the named graph and conditionally on each fresh type x.
        A,n,Y,F = self.A,self.n,self.Y,self.full
        exist = set()
        req = [set() for _ in self.X]
        @lru_cache(None)
        def sees_all(s):
            if not s:
                return F
            b = s & -s
            return Y[b.bit_length()-1] & sees_all(s^b)
        for size in range(1,6):
            for vs in combinations(range(n),size):
                s = cover = mask(vs)
                miss = F
                for v in vs:
                    cover |= A[v]
                    miss &= ~Y[v]
                comps = list(components(A,s))
                if cover==(1<<n)-1 and (size<=3 or len(comps)>1):
                    exist.add(miss)
                    # A fresh x meeting s cannot itself witness failure
                    # to dominate. Its witness must coexist with x.
                    for k in bits(F & ~miss):
                        req[k].add(miss & (self.R[0][k]|self.R[1][k]))
                if size==5:
                    continue
                xs = sees_all(((1<<n)-1)^cover)
                if size+1>3:
                    # s+x is a biclique iff some complement component
                    # of s is complete to x in the original graph.
                    join = 0
                    for comp in comps:
                        join |= sees_all(comp)
                    xs &= join
                for k in bits(xs):
                    req[k].add(miss & self.R[0][k])
        curr = self.live
        it = [curr.bit_count()]
        while True:
            if any(not (q&curr) for q in exist):
                self.live = curr
                return False,it
            nxt = curr
            for k in bits(curr):
                if any(not (q&curr) for q in req[k]):
                    nxt ^= 1<<k
            if nxt==curr:
                self.live = curr
                return True,it
            curr = nxt
            it.append(curr.bit_count())

    def game(self):
        # Named robber positions are exact, including equality with a cop.
        # Fresh positions and moves overestimate what can coexist.
        A,n,L = self.A,self.n,self.live
        states = ((1<<n)-1) | (L<<n)
        reach1 = [a|(1<<v)|((self.Y[v]&L)<<n) for v,a in enumerate(A)]
        reach1.extend(m | (((self.R[1][k]|1<<k)&L)<<n)
                      for k,m in enumerate(self.X))
        Cs = list(combinations_with_replacement(range(n),3))
        ids = {c:k for k,c in enumerate(Cs)}
        T = [states & ~(reach1[a]|reach1[b]|reach1[c]) for a,b,c in Cs]
        if 0 in T:
            return None
        nb = [list(bits(a|1<<v)) for v,a in enumerate(A)]
        D = [tuple({ids[tuple(sorted(t))] for t in product(nb[a],nb[b],nb[c])})
             for a,b,c in Cs]
        @lru_cache(None)
        def reach(m):
            x = 0
            for j in bits(m):
                x |= reach1[j]
            return x
        while True:
            V = [reach(m) for m in T]
            U = []
            for m,ds in zip(T,D):
                for d in ds:
                    m &= V[d]
                    if not m:
                        return None
                U.append(m)
            if U==T:
                return dict(zip(Cs,T))
            T = U

openings = {15:(0,1,2),31:(0,1,2),63:(0,1,3),126:(0,1,3),127:(0,1,3),
            191:(0,1,2),207:(0,1,2),254:(0,1,3),255:(0,1,3),
            495:(0,2,4),511:(0,1,4),1023:(0,1,2)}
tot = Counter()
for h,C in openings.items():
    A = seed(h)
    N = Node(A,initial(A))
    ok,it = N.structural()
    T = N.game() if ok else None
    if T is None:
        reason = "seed-structure" if not ok else "seed-game"
        tot[reason] += 1
        print(h,reason,it,flush=True)
        continue
    # Any singleton-contact root can itself be chosen as the private
    # witness at that leaf. This does not change w=0 or our opening.
    named = list(bits(T[C]&2047))
    fresh = [k for k in bits(T[C]>>11) if not priv(N.X[k])]
    local = Counter()
    survivors = [('named',r) for r in named]
    examples = []
    for k in fresh:
        B = N.child(k)
        good,trace = B.structural()
        if not good:
            local["root-structure"] += 1
            if len(examples)<2:
                examples.append((N.X[k],trace))
            continue
        U = B.game()
        if U is None or not (U[C]>>11&1):
            local["root-game"] += 1
        else:
            survivors.append(('new',N.X[k]))
    local["named-unresolved"] += len(named)
    local["fresh-unresolved"] += len(survivors)-len(named)
    tot.update(local)
    print(h,C,"domain",it,"branches",dict(local),"survivors",survivors,
          "structure traces",examples,flush=True)
print("TOTAL",dict(tot))
```
