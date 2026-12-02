```python
import base64, itertools, json, math, zlib
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np

def diagrams(n):
    out = []
    def add(name, h, k, edges):
        M = np.zeros((k,k), dtype=np.int8)
        for i,j,a,b in edges:
            M[i,j], M[j,i] = a,b
        out.append((name,h,k,M))
    def path(k):
        return [(i,i+1,1,1) for i in range(k-1)]
    for k in range(2,n+1):
        p = path(k)
        add("A"+str(k), k+1, k, p)
        add("B"+str(k), 2*k, k, p[:-1]+[(k-2,k-1,2,1)])
        if k >= 3:
            add("C"+str(k), 2*k, k, p[:-1]+[(k-2,k-1,1,2)])
        if k >= 4:
            add("D"+str(k), 2*k-2, k, path(k-2)+[(k-3,k-2,1,1),(k-3,k-1,1,1)])
        if k in (6,7,8):
            add("E"+str(k), {6:12,7:18,8:30}[k], k, path(k-1)+[(2,k-1,1,1)])
    add("G2", 6, 2, [(0,1,3,1)])
    add("F4", 12, 4, [(0,1,1,1),(1,2,2,1),(2,3,1,1)])
    return out

def forests(n):
    by_h = defaultdict(list)
    for name,h,k,M in diagrams(n):
        by_h[h].append((name,k,M))
    out = []
    def gen(types, h, start, left, pieces):
        if not left:
            # A connected color alone already fixes the symmetrizer to <=2 levels.
            if len(pieces) >= 2:
                M = np.zeros((n,n),np.int8)
                off = 0
                for _,k,A in pieces:
                    M[off:off+k,off:off+k] = A
                    off += k
                out.append(("+".join(x[0] for x in pieces),h,M))
            return
        for j in range(start,len(types)):
            x = types[j]
            if x[1] <= left:
                gen(types,h,j,left-x[1],pieces+[x])
    # h=2 would force an entirely edgeless color and hence a connected other color.
    for h,types in sorted(by_h.items()):
        gen(types,h,0,n,[])
    return out

def components(M):
    unseen = set(range(len(M)))
    ans = []
    while unseen:
        u = min(unseen)
        unseen.remove(u)
        part = [u]
        for i in part:
            for j in np.flatnonzero(M[i]):
                j = int(j)
                if j in unseen:
                    unseen.remove(j)
                    part.append(j)
        ans.append(part)
    return ans

def symmetrizer(M):
    d = {0:Fraction(1)}
    q = [0]
    for i in q:
        for j in np.flatnonzero(M[i]):
            j = int(j)
            v = d[i]*Fraction(int(M[i,j]),int(M[j,i]))
            if j in d:
                if d[j] != v:
                    return None
            else:
                q.append(j)
                d[j] = v
    if len(d) != len(M):
        return None
    scale = math.lcm(*(x.denominator for x in d.values()))
    v = [int(d[i]*scale) for i in range(len(M))]
    g = math.gcd(*v)
    return [x//g for x in v]

def cartesian(R,B):
    rc,bc = components(R),components(B)
    if len(rc)*len(bc) != len(R):
        return False
    grid = []
    for r in rc:
        row = []
        for b in bc:
            inter = set(r).intersection(b)
            if len(inter) != 1:
                return False
            row.append(inter.pop())
        grid.append(row)
    def identical_layers(M,layers):
        blocks = [M[np.ix_(z,z)] for z in layers]
        return all(np.array_equal(blocks[0],x) for x in blocks[1:])
    return identical_layers(R,grid) and identical_layers(B,list(zip(*grid)))

def edges(M):
    return [f"{i}{j}{int(M[i,j])}{int(M[j,i])}"
            for i,j in itertools.combinations(range(len(M)),2) if M[i,j]]

records = []
for n in range(5,9):
    F = forests(n)
    pairs = list(itertools.combinations(range(n),2))
    P = np.array(list(itertools.permutations(range(n))),dtype=np.intp)
    def packed(M):
        return np.ascontiguousarray(M).reshape(-1,n*n).view(np.dtype((np.void,n*n))).ravel()
    def permute(A,Q):
        return A[Q[:,:,None],Q[:,None,:]]
    info = []
    for name,h,R in F:
        X = permute(R,P)
        aut = P[packed(X)==packed(R)[0]]
        rm = sum(1<<l for l,(i,j) in enumerate(pairs) if R[i,j])
        cuts = []
        for s in range(0,1<<n,2):
            bad = sum(1<<l for l,(i,j) in enumerate(pairs) if not (((s>>i)^(s>>j))&1))
            if not (rm & bad):
                cuts.append(bad)
        info.append((aut,rm,cuts,np.array_equal(R,R.T)))
    cnt = Counter()
    for bi,(bn,k,B0) in enumerate(F):
        X = permute(B0,P)
        idx = np.unique(packed(X),return_index=True)[1]
        Bs = X[idx]
        bm = np.zeros(len(Bs),dtype=np.int64)
        for l,(i,j) in enumerate(pairs):
            bm |= (Bs[:,i,j]!=0).astype(np.int64)<<l
        for ri,(rn,h,R) in enumerate(F):
            aut,rm,cuts,symR = info[ri]
            if symR and info[bi][3]:
                continue
            ok = np.zeros(len(Bs),dtype=bool)
            for bad in cuts:
                ok |= (bm & (bad|rm))==0
            Y = Bs[ok]
            if not len(Y):
                continue
            # Entries of each product <= n*3*3 <= 72: int8 is exact here.
            Y = Y[np.all((R@Y)==(Y@R),axis=(1,2))]
            seen = set()
            for B in Y:
                key = B.tobytes()
                if key in seen:
                    continue
                seen.update(x.tobytes() for x in permute(B,aut))
                d = symmetrizer(R+B)
                if d is None or len(set(d))<3:
                    continue
                cnt["three-level"] += 1
                if cartesian(R,B):
                    cnt["Cartesian"] += 1
                    continue
                records.append((n,h,k,rn,bn,edges(R),edges(B),d))
                cnt["non-Cartesian"] += 1
    print("rank",n,"eligible forest types",len(F),"ordered isomorphism classes",dict(cnt),flush=True)

print("survivors by (rank,hRed,hBlue):",sorted(Counter(tuple(r[:3]) for r in records).items()))
print("rank-five controls:",[r for r in records if r[0]==5])
print("REPLAY_DATA",base64.b85encode(zlib.compress(json.dumps(records,separators=(',',':')).encode(),9)).decode())
```
