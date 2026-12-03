```python
import sympy as s
from itertools import permutations

# Can simultaneous failure also occur when BOTH insertions promote an
# existing second neighbor (c=2)? In that case the update has total sum zero.
# Use cycle powers; keep all exceptional endpoints, K's and L's untouched.
def reach(F):
    return [A.union(*(F[a] for a in A)) for A in F]

def signed(F):
    R = reach(F)
    return s.Matrix([[int(j in A) - int(j in R[i]-A)
                      for j in range(len(F))] for i,A in enumerate(F)])

def op(F,R,u,v):
    K = F[v]-R[u]
    L = {i for i in range(len(F)) if u in F[i] and v not in R[i]}
    if len(K)==len(L)==1:
        return u,v,next(iter(K)),next(iter(L)),1+int(v in R[u])

def expand(F,a,b):
    # Regular internal triangles keep the unperturbed quotient gap zero.
    blocks = []
    pos = 0
    for i in range(len(F)):
        k = 3 if i in (a,b) else 1
        blocks.append(list(range(pos,pos+k)))
        pos += k
    G = [set() for _ in range(pos)]
    for i,A in enumerate(F):
        for t,z in enumerate(blocks[i]):
            G[z] = {w for j in A for w in blocks[j]}
            if len(blocks[i])==3:
                G[z].add(blocks[i][(t+1)%3])
    return G,[block[0] for block in blocks]

found = set()
best = {}
for n in range(6,23):
    for d in range(1,(n-1)//2+1):
        F = [{(i+j)%n for j in range(1,d+1)} for i in range(n)]
        R = reach(F)
        for v in range(d+1,n//2+1):
            ops = [op(F,R,0,v),op(F,R,v,0)]
            if None in ops:
                continue
            kind = tuple(sorted(z[-1] for z in ops))
            if kind in found:
                continue
            free = set(range(n)) - {w for z in ops for w in z[:4]}
            for a,b in permutations(sorted(free),2):
                if b not in R[a]-F[a]:
                    continue
                G,rep = expand(F,a,b)
                M = signed(G)
                aa,bb = rep[a],rep[b]
                M[aa,bb] = 0  # exactly one genuine second coefficient omitted
                try:
                    B = M.inv(method="DM")
                except s.matrices.exceptions.NonInvertibleMatrixError:
                    continue
                if min(B)<0:
                    continue
                certs = []
                I = s.eye(len(G))
                for u,vv,K,L,c in ops:
                    u,vv,K,L = (rep[w] for w in (u,vv,K,L))
                    assert op(G,reach(G),u,vv)==(u,vv,K,L,c)
                    U = I[:,u].row_join(-I[:,L])
                    W = (c*I[vv,:]-I[K,:]).col_join(I[vv,:])
                    N = M+U*W
                    J = [A.copy() for A in G]
                    J[u].add(vv)
                    trueN = signed(J)
                    assert trueN[aa,bb]==-1
                    trueN[aa,bb]=0
                    assert trueN==N
                    S = s.eye(2)+W*B*U
                    D = S.det()
                    H = D*B-B*U*S.adjugate()*W*B
                    y,z = H[vv,:],H[:,u]
                    assert y*N==D*I[vv,:] and N*z==D*I[:,u]
                    assert y[u]==z[vv]==B[vv,u]
                    certs.append((D,min(y),sum(y),min(z),sum(z),B[vv,u]))
                # Record also cases that need a dual other than this row.
                score = sum(int(D<=0 and my>=0 and sy>0) for D,my,sy,_,_,_ in certs)
                if kind not in best or best[kind][0]<score:
                    best[kind]=(score,n,d,v,a,b,min(B),certs)
                if score==2 and all(C[0]<0 for C in certs):
                    print("two nonsingular failures:",kind,best[kind],flush=True)
                    found.add(kind)
                    break
    if len(found)==3:
        break
print("best per pair of c values:",best)
```
