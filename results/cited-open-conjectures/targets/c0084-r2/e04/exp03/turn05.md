```python
from functools import cache

# Pick a common top of minimum base defect in the original box, then
# certify its degrees by direct left-reflection multiplication.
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

def txt(p):
    return ''.join('abc'[j] for j in p) or 'e'

def name(v):
    return txt(words[v])

@cache
def down(v):
    p = words[v]
    return tuple(evaluate(p[:k]+p[k+1:]) for k in range(len(p)))

def ideal(w):
    I = {0}
    for j in words[w]:
        I |= {right[t][j] for t in I}
    return I

tops = [i for i,A in enumerate(M) if maximal(A)]
starts = [x for x in tops if len(words[x]) <= 7]
standards = {frozenset((E[i::3],E[j::3])) for i,j in ((0,1),(1,2))}
groups, pairs = set(), []
for g,p in enumerate(words):
    if len(p) > 4:
        break
    G,Gi = M[g],M[evaluate(p[::-1])]
    for i,j in ((0,1),(1,2)):
        key = frozenset((G[i::3],G[j::3]))
        if neg(G,i) or neg(G,j) or key in standards or key in groups:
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
            pairs.append((g,txt((i,j)),ids[R],ids[T],x,
                          ids[U],ids[V],ids[P],ids[Q],ids.get(Z,-1)))

best = None
triples = 0
for w in tops:
    I = ideal(w)
    rows = [row for row in pairs if row[7] in I and row[8] in I]
    if not rows:
        continue
    L = len(words[w])
    d = {v:len(words[v]) for v in I}
    eligible = {row[4]:[] for row in rows}
    for v in I:
        for y in down(v):
            d[y] += 1
            if y in eligible and maximal(M[v]):
                eligible[y].append(v)
    for row in rows:
        g,source,r,s,x,u,v,p,q,z = row
        triples += 1
        assert z in I
        key = (d[x]-L,L,len(eligible[x]),len(words[r])+len(words[s]),row,w)
        if best is None or key < best:
            best = key
            chosen = row,w,d[x],d[u],d[v],{a:d[a] for a in eligible[x]}
assert triples == 1970 and best[0] == 4

(g,source,r,s,x,u,v,p,q,z),w,dx,du,dv,eligible0 = chosen
I = ideal(w)
L = len(words[w])
# Strong exchange: every edge internal to I is a deletion from a
# higher endpoint, so its left label is h*s_j*h^{-1} with |h| < L.
refs = set()
for h,hw in enumerate(words):
    if len(hw) >= L:
        break
    Hi = M[evaluate(hw[::-1])]
    for Sj in S:
        refs.add(mul(mul(M[h],Sj),Hi))

def neighbors(y):
    return {v for t in refs if (v := ids.get(mul(t,M[y]))) in I}

N = neighbors(x)
eligible = sorted(y for y in N if len(words[y]) > len(words[x]) and maximal(M[y]))
assert (len(N),len(neighbors(u)),len(neighbors(v))) == (dx,du,dv)
assert {y:len(neighbors(y)) for y in eligible} == eligible0
print("Minimum-base-defect common-top example; words in product order:")
print(dict(g=name(g), source=source, r=name(r), s=name(s), x=name(x), w=name(w),
           L=L, ideal_size=len(I), d_x=dx, q_x=dx-L))
for label,y in zip(("x","rx","sx","rsx","srx","rsrx"), (x,u,v,p,q,z)):
    print(label, name(y), "length",len(words[y]),"full degree",len(neighbors(y)),
          "right descents",''.join('abc'[j] for j in range(3) if neg(M[y],j)))
print("All eligible upward endpoints (word,length,degree):",
      [(name(y),len(words[y]),len(neighbors(y))) for y in eligible])
print("Slice degrees at all six vertices:",
      [len(neighbors(y) & {x,u,v,p,q,z}) for y in (x,u,v,p,q,z)])

# A small, independently inspectable unbounded-top join test for this example.
def strip(y,j):
    return right[y][j] if neg(M[y],j) and y < len(right) else (
        ids[mul(M[y],S[j])] if neg(M[y],j) else y)

pending = [(p,q,z)]
seen = set(pending)
while pending:
    a,b,c = pending.pop()
    for j in range(3):
        state = (strip(a,j),strip(b,j),strip(c,j))
        if state not in seen:
            seen.add(state)
            pending.append(state)
print("Reachable residual triples:",len(seen))
print("Third residuals when first two are e:",
      sorted({name(c) for a,b,c in seen if a == b == 0}))
```
