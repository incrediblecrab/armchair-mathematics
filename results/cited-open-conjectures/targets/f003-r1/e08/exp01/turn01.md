```python
import numpy as np
from sympy import factorint

# J = PSL(3,4) semidirect <theta>, theta(M) = ((M^-1)^(2))^transpose.
# Digits 0,1,2,3 stand for 0,1,w,w+1, with w^2=w+1.
F = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
shifts = np.arange(16, -1, -2, dtype=np.int32)
weights = 1 << shifts
def pack(a):
    return a.reshape(-1, 9) @ weights

raw = np.arange(4**9, dtype=np.int32)
A = ((raw[:,None] >> shifts) & 3).astype(np.uint8)
A = A[A[np.arange(len(A)), (A != 0).argmax(axis=1)] == 1].reshape(-1,3,3)
def minor(a,i,j):
    r,s = (i+1)%3,(i+2)%3
    k,l = (j+1)%3,(j+2)%3
    return F[a[:,r,k],a[:,s,l]] ^ F[a[:,r,l],a[:,s,k]]
det = np.bitwise_xor.reduce([F[A[:,0,j],minor(A,0,j)] for j in range(3)])
A = A[det == 1]
n = len(A)
assert n == 20160
T = np.arange(n, dtype=np.int32)
J = np.arange(2*n, dtype=np.int32)
lookup = np.full(4**9, -1, dtype=np.int32)
for k in (1,2,3):
    lookup[pack(F[k,A])] = T
adj = np.stack([minor(A,j,i) for i in range(3) for j in range(3)],axis=1).reshape(-1,3,3)
mi = lookup[pack(adj)]
theta = lookup[pack(F[adj,adj].transpose(0,2,1))]
inv = np.r_[mi, n+theta[mi]]
one = int(lookup[pack(np.eye(3,dtype=np.uint8))[0]])
assert np.array_equal(theta[theta],T) and np.array_equal(inv[inv],J)

v = np.array([16,4,1],dtype=np.int32)
rows, cols = A @ v, A.transpose(0,2,1) @ v
vects = (np.arange(64)[:,None] >> [4,2,0]) & 3
dot = np.bitwise_xor.reduce(F[vects[:,None,:],vects[None,:,:]],axis=2)
def mul(a,b):
    a,b = np.asarray(a),np.asarray(b)
    r = rows[a%n]
    c = cols[np.where(a>=n,theta[b%n],b%n)]
    digits = dot[r[..., :,None],c[..., None,:]]
    key = digits.reshape(digits.shape[:-2]+(9,)) @ weights
    return lookup[key] + n*((a>=n) ^ (b>=n))
def conj(x,g):                       # g x g^-1
    return mul(mul(g,x),inv[g])
def power(x,e):
    r = np.full_like(x,one)
    while e:
        if e & 1:
            r = mul(r,x)
        e //= 2
        if e:
            x = mul(x,x)
    return r
def order(x):
    k,t = 1,x
    while t != one:
        k,t = k+1,int(mul(t,x))
    return k
assert np.all(mul(J,inv[J]) == one) and np.all(mul(one,J) == J)
rank = np.lexsort((T,np.count_nonzero(A,axis=(1,2))))
def fmt(x):
    return "/".join("".join(str(int(d)) for d in row) for row in A[x%n]) + ("*theta" if x>=n else "")
def generated(gens):
    seen = np.zeros(2*n,dtype=bool)
    front = np.array([one],dtype=np.int32)
    seen[one] = True
    while len(front):
        new = np.unique(np.concatenate([mul(s,front) for s in gens]))
        front = new[~seen[new]]
        seen[front] = True
    return seen
def commutator_order(h,K):
    # <h^-1 (g h g^-1) : g in K>; the subgroup is already normal in K.
    comms = np.unique(mul(inv[h],conj(h,K)))
    gens = []
    S = np.zeros(2*n,dtype=bool)
    S[one] = True
    for s in comms:
        if not S[s]:
            gens.append(int(s))
            S = generated(gens)
    return int(S.sum())
def sylow(y,p,K):
    gens = [y]
    S = generated(gens)
    target = p**factorint(len(K))[p]
    while S.sum() < target:
        normal = K[~S[K]]
        for s in gens:
            normal = normal[S[conj(s,normal)]]
        ext = normal[S[power(normal,p)]]
        assert len(ext), "normalizer extension failed"
        a = int(ext[0])
        old = int(S.sum())
        gens.append(a)
        S = generated(gens)
        assert S.sum() == p*old
    assert S.sum() == target and S[K].sum() == target
    return gens,S

covered = np.zeros(n,dtype=bool)
total = 0
for t in rank:
    if covered[t]:
        continue
    a = int(n+t)
    orbit = np.unique(conj(a,T))
    assert np.all(orbit>=n) and not covered[orbit-n].any()
    covered[orbit-n] = True
    total += len(orbit)
    m = order(a)
    print(f"\nA={fmt(a)} order={m} class={len(orbit)}", flush=True)
    for p,e in factorint(m).items():
        pe = p**e
        d = m//pe
        y = int(power(a,d*pow(d,-1,pe)))
        z = int(mul(a,inv[y]))
        h = int(power(y,pe//p))
        assert order(y)==pe and order(z)==d and order(h)==p and mul(y,z)==a
        K = J[conj(z,J)==z]
        D = commutator_order(h,K)
        gens,P = sylow(y,p,K)
        yy = conj(y,K)
        intersection = np.unique(yy[P[yy]])
        print(f" p={p} |K|={len(K)} |[h,K]|={D} obstructs={D%p==0}"
              f" |P|={P.sum()} |y^K cap P|={len(intersection)}")
        assert D%p != 0 or len(intersection)>1
        if len(intersection)==1:
            continue
        kgood = np.zeros(2*n,dtype=bool)
        kgood[K[P[yy] & (yy != y)]] = True
        choices = rank[kgood[rank]]       # Prefer witnesses in T and commuting pairs.
        assert len(choices)
        q = conj(y,choices)
        commuting = choices[mul(y,q)==mul(q,y)]
        g = int(commuting[0] if len(commuting) else choices[0])
        b = int(conj(a,g))
        u = int(conj(y,g))
        pair = generated([y,u])
        assert conj(z,g)==z and b==mul(u,z) and b!=a and not np.any(pair & ~P)
        print("  y =",fmt(y)," z =",fmt(z)," g =",fmt(g)," gAg^-1 =",fmt(b))
        print("  P generators =",[fmt(s) for s in gens],
              " |<y,gyg^-1>| =",int(pair.sum())," commute =",bool(mul(a,b)==mul(b,a)),flush=True)
assert total==n and covered.all()
print("\nTotal determinant-one graph-field elements partitioned:",total)
```
