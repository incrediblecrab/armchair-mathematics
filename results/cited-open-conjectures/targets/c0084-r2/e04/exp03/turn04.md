```python
from collections import Counter
from functools import cache

# Inspect the 1,970 common-top triples in the original box. Keep the
# forced sixth point visible and compute full, not slice, degrees.
C = ((2,-1,-2), (-1,2,-1), (-2,-1,2))
E = (1,0,0,0,1,0,0,0,1)
S = tuple(tuple(int(i == k) - int(i == j)*C[j][k]
                for i in range(3) for k in range(3)) for j in range(3))

def mul(A,B):
    a,b,c,d,e,f,g,h,i = A
    j,k,l,m,n,o,p,q,r = B
    return (a*j+b*m+c*p,a*k+b*n+c*q,a*l+b*o+c*r,
            d*j+e*m+f*p,d*k+e*n+f*q,d*l+e*o+f*r,
            g*j+h*m+i*p,g*k+h*n+i*q,g*l+h*o+i*r)

def neg(A,j):
    return sum(A[j::3]) < 0

def maximal(A):
    return neg(A,0) and neg(A,1)

M,words,ids,right = [E],[()],{E:0},[]
for v,A in enumerate(M):
    if len(words[v]) == 14:
        break
    row = []
    for j in range(3):
        B = mul(A,S[j])
        if B not in ids:
            ids[B] = len(M)
            M.append(B)
            words.append(words[v]+(j,))
        row.append(ids[B])
    right.append(row)

def evaluate(p):
    v = 0
    for j in p:
        v = right[v][j]
    return v

def name(v):
    return ''.join('abc'[j] for j in words[v]) or 'e'

@cache
def down(v):
    p = words[v]
    ds = tuple(evaluate(p[:k]+p[k+1:]) for k in range(len(p)))
    assert len(set(ds)) == len(p)
    assert all(len(words[y]) < len(p) for y in ds)
    return ds

tops = [i for i,A in enumerate(M) if maximal(A)]
starts = [x for x in tops if len(words[x]) <= 7]
groups = set()
pairs = []
for g,p in enumerate(words):
    if len(p) > 4:
        break
    G,Gi = M[g],M[evaluate(p[::-1])]
    for i,j in ((0,1),(1,2)):
        if not p or neg(G,i) or neg(G,j):
            continue
        key = frozenset((G[i::3], G[j::3]))
        if key in (frozenset((E[0::3],E[1::3])),frozenset((E[1::3],E[2::3]))) or key in groups:
            continue
        groups.add(key)
        R,T = (mul(mul(G,S[k]),Gi) for k in (i,j))
        for x in starts:
            X = M[x]
            B = mul(M[evaluate(words[x][::-1])],G)
            if neg(B,i) or neg(B,j):
                continue
            U,V = mul(R,X),mul(T,X)
            if maximal(U) or maximal(V):
                continue
            P,Q = mul(R,V),mul(T,U)
            Z = mul(R,Q)
            assert Z == mul(T,P)
            pairs.append((g,'abc'[i]+'abc'[j],ids[R],ids[T],x,
                          ids[U],ids[V],ids[P],ids[Q],ids.get(Z,-1)))
assert len(groups) == 22 and len(pairs) == 33

hist = Counter()
base = Counter()
covered_pairs, covered_tops, covered_xw = set(),set(),set()
best = None
best_key = None
for w in tops:
    I = {0}
    for j in words[w]:
        I |= {right[t][j] for t in I}
    retained = [row for row in pairs if row[7] in I and row[8] in I]
    if not retained:
        continue
    L = len(words[w])
    degrees = {t:len(words[t]) for t in I}
    up = {row[4]:[] for row in retained}
    for t in I:
        for y in down(t):
            degrees[y] += 1
            if y in up:
                up[y].append(t)
    assert min(degrees.values()) == L
    for row in retained:
        g,source,r,s,x,u,v,p,q,z = row
        assert z in I and {u,v,z} <= set(up[x])
        covered_pairs.add(row)
        covered_tops.add(w)
        covered_xw.add((x,w))
        base[degrees[x]-L] += 1
        if degrees[x] != L:
            continue
        eligible = sorted(y for y in up[x] if maximal(M[y]))
        detectors = [y for y in eligible if degrees[y] > L]
        n_hidden = sum(degrees[y] > L for y in (u,v))
        hist[n_hidden,len(detectors)] += 1
        key = (-n_hidden,len(detectors),L,len(eligible),x,w,r,s)
        if best_key is None or key < best_key:
            best_key = key
            best = dict(g=name(g),source=source,r=name(r),s=name(s),x=name(x),
                        w=name(w),L=L,ideal_size=len(I),d_x=degrees[x],
                        slice=[(label,name(y),len(words[y]),degrees[y])
                               for label,y in zip(('rx','sx','rsx','srx','rsrx'),(u,v,p,q,z))],
                        eligible=[(name(y),len(words[y]),degrees[y]) for y in eligible])
assert sum(base.values()) == 1970 and len(covered_pairs) == 31
print("Distinct (H,x), tops, and (x,w) reaching both second-layer points:",
      len(covered_pairs),len(covered_tops),len(covered_xw))
print("All 1970 contained the sixth point. Base-defect histogram:",sorted(base.items()))
print("Zero-base triples by (# defective among rx,sx, # eligible defective neighbors):",
      sorted(hist.items()))
print("Representative zero-base common top (NOT a five-point slice):",best)
```
