```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import os, pickle, tempfile, time

start = time.monotonic()
work = tempfile.mkdtemp(prefix="dual_peeling_")

def rot(d, s=1):
    return 3*(d//3) + (d+s) % 3

def canonical(P):
    n = len(P)
    best = None
    for root in range(n):
        for s in (1, -1):
            order = [root, rot(root,s), rot(root,-s)]
            label = [-1]*n
            for i,d in enumerate(order):
                label[d] = i
            code = []
            for d in order:
                e = P[d]
                if label[e] < 0:
                    i = len(order)
                    a,b = rot(e,s),rot(e,-s)
                    label[e],label[a],label[b] = i,i+1,i+2
                    order.extend((e,a,b))
                code.append(label[e])
            t = tuple(code)
            if best is None or t < best:
                best = t
    return best

def faces(P):
    used = set()
    F = []
    for d in range(len(P)):
        if d not in used:
            C = []
            while d not in used:
                C.append(d)
                used.add(d)
                d = rot(P[d])
            F.append(C)
    return F

def add_ear(P, a, b):
    n = len(P)
    q = list(P) + [-1]*6
    def join(u,v):
        q[u],q[v] = v,u
    join(n+1,n+4)
    if a == b:
        join(a,n)
        join(n+2,n+3)
        join(n+5,P[a])
    else:
        join(a,n)
        join(n+2,P[a])
        join(b,n+3)
        join(n+5,P[b])
    return canonical(q)

maps = {3: [canonical((3,5,4,0,2,1))]}
for f in range(4,9):
    maps[f] = sorted({add_ear(P,a,b) for P in maps[f-1]
                      for C in faces(P)
                      for a,b in combinations_with_replacement(C,2)})
    print("faces, maps:", f,len(maps[f]), flush=True)
assert [len(maps[f]) for f in (4,6,8)] == [2,14,291]

def core(P):
    F = faces(P)
    f = len(F)
    face = {d:i for i,C in enumerate(F) for d in C}
    darts = [d for d,e in enumerate(P) if d < e]
    primal = [(d//3,P[d]//3) for d in darts]
    dual = [(face[d],face[P[d]]) for d in darts]
    adj = [[] for _ in F]
    for j,(u,v) in enumerate(dual):
        assert u != v
        adj[u].append((v,j))
        adj[v].append((u,j))
    def pm(S):
        if not S:
            yield 0
            return
        b = S & -S
        u = b.bit_length()-1
        for v,j in adj[u]:
            if S >> v & 1:
                for t in pm(S ^ b ^ (1<<v)):
                    yield t | (1<<j)
    M = sorted(pm((1<<f)-1))
    # Each slack row has value 0 or 1 on each perfect matching.
    # Rows are edge coordinates and 1 minus the internal weight of a triple.
    triples = [sum(1<<j for j,(u,v) in enumerate(dual) if u in T and v in T)
               for T in combinations(range(f),3)] if f >= 6 else []
    slack = [m | sum(1<<(len(dual)+i) for i,t in enumerate(triples) if not m&t)
             for m in M]
    return primal,dual,M,slack

# For f <= 8 a smallest shore of a nontrivial odd cut has size 3.
# Every admissible integer L decomposes into g perfect matchings: choose
# a matching on the minimal face of L/g and subtract one. All positive
# slacks were integral, and each decreases by at most one.
#
# If L is unpeelable, each summand needs a private slack row (positive
# for it alone), or it could be subtracted twice. Hence the g summands
# are affinely independent. The connected dual has a triangle, giving
# incidence rank f and affine dimension at most (3f-6)-f = 2f-6.
# At equality g=2f-5 the private rows are barycentric coordinates on
# the whole affine hull. Every perfect matching has all of them >= 0,
# so lies in the simplex and, being extreme, is one of its g vertices.
# Thus at equality it is necessary that the core has exactly g matchings.
bank = {f:[core(P) for P in maps[f]] for f in (4,6,8)}
survivors = {}
for f,gs in [(4,(5,7)), (6,range(5,16,2)), (8,(11,))]:
    print("faces, histogram of number of matchings:", f,
          sorted(Counter(len(c[2]) for c in bank[f]).items()))
    for g in gs:
        tried = 0
        remaining = []
        for j,(primal,dual,M,slack) in enumerate(bank[f]):
            if g > 2*f-5 or (g == 2*f-5 and len(M) != g):
                continue
            seenL = set()
            for subset in combinations(range(len(M)),g):
                tried += 1
                once = twice = 0
                for i in subset:
                    twice |= once & slack[i]
                    once |= slack[i]
                if any(s & ~twice == 0 for s in slack):
                    continue
                L = tuple(sum((M[i]>>e)&1 for i in subset) for e in range(len(dual)))
                if L not in seenL:
                    remaining.append((j,L))
                    seenL.add(L)
        survivors[f,g] = remaining
        print("f,g,matching subsets tested,distinct unpeelable,cores:",
              f,g,tried,len(remaining),len(set(j for j,L in remaining)),flush=True)
with open(os.path.join(work,"bank.pkl"),"wb") as out:
    pickle.dump((maps,bank,survivors),out)
print("saved:",work,"seconds:",round(time.monotonic()-start,2))
for fg,rows in survivors.items():
    if rows:
        print("first survivor",fg,rows[0],"primal edges",bank[fg[0]][rows[0][0]][0])
```
