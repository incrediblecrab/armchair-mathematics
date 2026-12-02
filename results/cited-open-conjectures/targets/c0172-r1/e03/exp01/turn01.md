```python
from itertools import product

C = range(4)
pairs = list(product(C, repeat=2))
triples = list(product(C, repeat=3))
bit = [1 << i for i in C]

def bare():
    return {(a,b,c): {(bit[b]|bit[c], bit[c]|bit[a], bit[a]|bit[b])}
            for a,b,c in triples}

def split(L, M, R):
    out = {k: set() for k in triples}
    for a,b,c in triples:
        rows = out[a,b,c]
        for x in C:
            for la,lb,lx in L[a,b,x]:
                for mb,mc,mx in M[b,c,x]:
                    for rc,ra,rx in R[c,a,x]:
                        if (lx|mx|rx).bit_count() >= 3:
                            rows.add((la|ra, lb|mb, mc|rc))
    return out

# Independent computation on actual neighborhoods. Vertex 3 is the first
# center; flags specify which of its three child faces receive a center.
def direct(flags):
    N = [set() for _ in range(4 + sum(flags))]
    def edge(u,v):
        N[u].add(v)
        N[v].add(u)
    for i in range(4):
        for j in range(i):
            edge(i,j)
    k = 4
    for yes,face in zip(flags, ((0,1,3),(1,2,3),(2,0,3))):
        if yes:
            for v in face:
                edge(k,v)
            k += 1
    out = {k: set() for k in triples}
    for p in product(C, repeat=len(N)):
        masks = []
        for vs in N:
            m = 0
            for v in vs:
                m |= bit[p[v]]
            masks.append(m)
        if all(masks[v].bit_count() >= min(3,len(N[v])) for v in range(3,len(N))):
            out[p[:3]].add(tuple(masks[:3]))
    return out

def dominates(big, small):
    return all((x|y) == x for x,y in zip(big,small))

def missing(big, small):
    return sum(not any(dominates(t,s) for t in big[k])
               for k in small for s in small[k])

def frontier(rows):
    kept = []
    for r in sorted(set(rows), key=lambda r: -sum(x.bit_count() for x in r)):
        if not any(dominates(t,r) for t in kept):
            kept.append(r)
    return tuple(kept)

T = bare()
K = split(T,T,T)
faces = {}
def add_face(name, d, raw, cost):
    key = (d, tuple(frozenset(raw[k]) for k in triples))
    if key not in faces or faces[key][0] > cost:
        faces[key] = (cost, name, (d,{k: frontier(v) for k,v in raw.items()}))

add_face("bare",2,T,0)
print("flags vertices exact_rows K_rows_literally_missing K_rows_not_dominated standalone_valid_rows", flush=True)
for flags in product(range(2),repeat=3):
    raw = split(*[(T,K)[f] for f in flags])
    assert raw == direct(flags)
    name = ''.join(map(str,flags))
    add_face(name,3,raw,1+sum(flags))
    print(name,4+sum(flags),sum(map(len,raw.values())),
          sum(len(K[k]-raw[k]) for k in triples),missing(raw,K),
          sum(all(m.bit_count() >= 3 for m in r) for rows in raw.values() for r in rows),
          flush=True)

# Edge tables keep only attainable componentwise-maximal mask pairs.
# Dropping a dominated pair is exact for all subsequent unions and demands.
def join(P,Q,F):
    dl,el,L = P
    er,dr,R = Q
    d,H = F
    need = min(3,el+er+d-2)
    out = {}
    for a,b in pairs:
        rows = set()
        for w in C:
            for fa,fw,fb in H[a,w,b]:
                for la,lw in L[a,w]:
                    for rw,rb in R[w,b]:
                        if (lw|rw|fw).bit_count() >= need:
                            rows.add((la|fa, rb|fb))
        out[a,b] = frontier(rows)
    return min(3,dl+d-1), min(3,dr+d-1), out

def final_rows(P):
    da,db,rows = P
    return sum(x.bit_count() >= da and y.bit_count() >= db
               for bucket in rows.values() for x,y in bucket)

def covers(P,Q):
    return P[:2] == Q[:2] and all(
        any(dominates(t,s) for t in P[2][k]) for k in pairs for s in Q[2][k])

F0 = (2,T)
F1 = (3,K)
E = (1,1,{(a,b): ((bit[b],bit[a]),) for a,b in pairs})
def left(P):
    return join(E,P,F0)
def right(P):
    return join(P,E,F0)
def power(f,P,n):
    for _ in range(n):
        P = f(P)
    return P

A = join(E,E,F0)
B = join(E,E,F1)
basis = [E,A,left(A),right(A),B,power(left,B,3),power(right,B,3),
         power(left,B,4),power(right,B,4),join(B,B,F0)]
print("basis_final_frontier_rows", [final_rows(P) for P in basis], flush=True)
print("face joins finalizable covering_basis min_final_frontier_rows", flush=True)
for _,name,F in faces.values():
    ok = cov = 0
    counts = []
    failures = []
    for i,P in enumerate(basis):
        for j,Q in enumerate(basis):
            H = join(P,Q,F)
            n = final_rows(H)
            counts.append(n)
            ok += n > 0
            hit = any(covers(H,S) for S in basis)
            cov += hit
            if not hit or not n:
                failures.append((i,j,n,hit))
    print(name,len(counts),ok,cov,min(counts),failures[:5],flush=True)
```
