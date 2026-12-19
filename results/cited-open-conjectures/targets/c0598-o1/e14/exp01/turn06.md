```python
from itertools import combinations, permutations, product

K, R = set(range(4)), set(range(4,9))
E = list(combinations(range(4,9),2))

def seed(code, labels):
    edges = list(combinations(range(4),2))
    edges += [e for k,e in enumerate(E) if code >> k & 1]
    edges += [(v,j) for v,S in enumerate(labels,4) for j in S]
    A = [set() for _ in range(9)]
    for u,v in edges:
        A[u].add(v)
        A[v].add(u)
    return A

def add(A,S):
    return [s | ({len(A)} if i in S else set()) for i,s in enumerate(A)] + [set(S)]

def path(A):
    def dfs(P):
        if len(P) == 6:
            return P
        used = set(P).union(*(A[v] for v in P[:-1]))
        for w in sorted(A[P[-1]] - used):
            if (ans := dfs(P+(w,))) is not None:
                return ans
    for v in range(len(A)):
        if (ans := dfs((v,))) is not None:
            return ans

def parking(A, required):
    N = [s | {v} for v,s in enumerate(A)]
    assert set(range(len(A))) - (N[0] | N[1]) == R
    W = [R - s for s in N]
    while True:
        new = [{r for r in S if all(N[r] & W[y] for y in N[x])}
               for x,S in enumerate(W)]
        if W == new:
            break
        W = new
    for r in required:
        marks = A[r]&K
        assert len(marks)==1
        for y in range(len(A)):
            if N[r]&W[y]:
                continue
            for src in permutations(K-marks):
                if all(t in N[s] for s,t in zip(src,(0,1,y))):
                    return (r,src,(0,1,y),sorted(W[y]))

A = seed(220,[{2},{2},{3},{3},{3}])
X,Y = {4,6,8},{5,7,8}
for T,U in [(X,Y),(Y,X)]:
    B = add(add(A,{0}|T),{1,9}|U)
    # From winning vertex 9 the omission of mark 2 forces a unique
    # winning reply r. Switching from there to omit mark 1 requires
    # a winning 1-private neighbor other than 10. Its type must be T.
    r, = T & {4,5}
    assert r not in U
    print("9 sees", sorted(T), "10 sees", sorted(U), "forced winning r",r)
    for e9,e10 in product((False,True),repeat=2):
        C = add(B,{1}|T|({9} if e9 else set())|({10} if e10 else set()))
        P = path(C)
        stop = ("induced P6",P) if P else ("parking obstruction",parking(C,[9,10,11,r]))
        print("  11 adjacent to (9,10):",(int(e9),int(e10)),stop)
```
