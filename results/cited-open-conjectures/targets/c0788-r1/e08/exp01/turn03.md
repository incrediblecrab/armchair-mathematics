```python
from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb
import hashlib, gzip, json, tempfile
import numpy as np

# Recover the 353 shape tuples. If runs have separate /tmp directories,
# regenerate them from the preceding turn's bounds, for the 24 named profiles.
def regenerate():
    keys = [tuple(map(int,s.split(","))) for s in (
        "3,7,8,11 3,7,9,10 3,8,8,10 3,8,9,9 4,6,8,11 4,6,9,10 "
        "4,7,7,11 4,7,8,10 4,7,9,9 4,8,8,9 5,5,8,11 5,5,9,10 "
        "5,6,7,11 5,6,8,10 5,6,9,9 5,7,7,10 5,7,8,9 5,8,8,8 "
        "6,6,6,11 6,6,7,10 6,6,8,9 6,7,7,9 6,7,8,8 7,7,7,8").split()]
    cs = sorted((s for s in combinations_with_replacement(range(8),7)
                 if sum(s)<=11),key=lambda s:(sum(s),s))
    ix = {s:i for i,s in enumerate(cs)}
    C = np.array(cs,dtype=np.int16)
    F = np.full((len(cs),15,7),-32,dtype=np.int8)
    for i,s in enumerate(cs):
        inc = []
        for z in range(1,8):
            e = sum(v>=z for v in s)
            inc.extend(e-1-2*k for k in range(e))
        F[i,:sum(s)+1,0] = np.minimum(6,np.cumsum([0]+sorted(inc,reverse=True)))
        for m in set(s)-{0,1}:
            t = list(s)
            t[t.index(m)] -= 2
            g = F[ix[tuple(sorted(t))]]
            for r in range(1,7):
                np.maximum(F[i,1:,r],g[:14,max(0,r-m+1)],out=F[i,1:,r])
    sizes=C.sum(1)
    col=(C*(C-1)//2).sum(1)
    sup=(C>0).sum(1)
    @lru_cache(None)
    def pair(u,v):
        a,b=np.meshgrid(np.flatnonzero(sizes==u),np.flatnonzero(sizes==v),
                        indexing="ij")
        ok=(a<=b) if u==v else np.ones_like(a,dtype=bool)
        a,b=a[ok],b[ok]
        H=np.full((len(a),8,2,7),-32,dtype=np.int8)
        for j in range(u+1):
            for k in range(j%2,min(14-j,v)+1,2):
                h=H[:,(j+k)//2,j%2]
                for r in range(7):
                    np.maximum(h[:,r:],F[a,j,r,None]+F[b,k,:7-r],out=h[:,r:])
        return a,b,np.clip(H,-32,6)
    ans=[]
    for P in keys:
        a,b,H=pair(*P[:2]); c,d,J=pair(*P[2:])
        h=(sup[a]+sup[b])[:,None]+(sup[c]+sup[d])[None,:]
        ok=((col[a]+col[b])[:,None]+(col[c]+col[d])[None,:] >=
            (sum(comb(n,2) for n in P)+7)//8) & (h>=7) & (h<=9)
        if P[1]==P[2]:
            ok &= b[:,None]<=c
        for i in range(8):
            for p in (0,1):
                for r in range(7):
                    ok &= H[:,i,p,r,None]+J[None,:,7-i,p,6-r]<6
        for x,y in zip(*np.nonzero(ok)):
            ans.append(tuple(cs[t] for t in (a[x],b[x],c[y],d[y])))
    return ans

old="/tmp/projection14-shapes-5d7jc5mz.npz"
try:
    with open(old,"rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()=="cd21c4f0c2d822bb59e757d748268461de48842ca66196344fecbfcc35fa0ce6"
    with np.load(old) as z:
        cs=[tuple(map(int,c)) for c in z["C"]]
        shapes=[tuple(cs[t] for t in row) for key in z.files if key not in ("C","F")
                for row in z[key]]
except FileNotFoundError:
    shapes=regenerate()
assert len(set(shapes))==len(shapes)==353

# Seven-bit sets of residues: translation, negation, Minkowski addition.
rot=np.array([[((m<<s)|(m>>(7-s)))&127 for m in range(128)]
              for s in range(7)],dtype=np.uint8)
neg=np.array([sum(1<<((-s)%7) for s in range(7) if m&(1<<s))
              for m in range(128)],dtype=np.uint8)
add=np.zeros((128,128),dtype=np.uint8)
for m in range(1,128):
    bit=m&-m
    add[m]=add[m^bit] | rot[bit.bit_length()-1]
aff=[tuple((u*t+v)%7 for t in range(7)) for u in range(1,7) for v in range(7)]

@lru_cache(None)
def labelings(s):
    return sorted(set(permutations(s)))

@lru_cache(None)
def fiber(s,normalized):
    V=labelings(s)
    if normalized:
        reps=[]; weights=[]; seen=set()
        for v in V:
            if v in seen:
                continue
            orbit={tuple(v[i] for i in g) for g in aff}
            seen.update(orbit); reps.append(v); weights.append(len(orbit))
        assert len(seen)==sum(weights)==len(V)
        V=reps
    else:
        weights=[1]*len(V)
    # D[v,j,r] = exact mask of sums using j points and earning slack >=r.
    V=np.array(V,dtype=np.uint8)
    D=np.zeros((len(V),sum(s)+1,7),dtype=np.uint8)
    D[:,0,0]=1
    for t in range(7):
        for m in set(s)-{0}:
            ix=np.flatnonzero(V[:,t]==m)
            if not len(ix):
                continue
            old=D[ix]
            new=old.copy()
            for k in range(1,m+1):
                rr=np.maximum(0,np.arange(7)-k*(m-k))
                new[:,k:,:] |= rot[k*t%7,old[:,:-k,:][:,:,rr]]
            D[ix]=new
    return V,np.array(weights,dtype=np.int64),D

@lru_cache(maxsize=160)
def pairtab(f,g):
    _,wx,X=fiber(*f); _,wy,Y=fiber(*g)
    H=np.zeros((8,2,7,len(X),len(Y)),dtype=np.uint8)
    for j in range(X.shape[1]):
        for k in range(j%2,min(14-j,Y.shape[1]-1)+1,2):
            h=H[(j+k)//2,j%2]
            for r in range(7):
                a=X[:,j,r]
                if a.any():
                    h[r:] |= add[a[None,:,None],Y[:,k,:7-r].T[:,None,:]]
    return H.reshape(8,2,7,-1),np.multiply.outer(wx,wy).ravel()

path=tempfile.NamedTemporaryFile(prefix="projection14-joincuts-",suffix=".jsonl.gz",
                                 delete=False).name
sha=hashlib.sha256()
def record(out,obj):
    data=(json.dumps(obj,separators=(",",":"))+"\n").encode()
    out.write(data); sha.update(data)

stats=Counter()
badprofiles=Counter()
examples=[]
with gzip.open(path,"wb") as out:
    for S in sorted(shapes):
        # Apply ONE common affine relabeling to put the most expensive fiber
        # in normal form. All labelings of each other fiber are still tested.
        n=max(range(4),key=lambda i:len(labelings(S[i])))
        fibers=sorted([(s,i==n) for i,s in enumerate(S)],
                      key=lambda f:len(fiber(*f)[0]))
        f,g,h,l=[fibers[i] for i in (0,3,1,2)]
        H,wl=pairtab(f,g); J,wr=pairtab(h,l)
        rem=np.ones((len(wl),len(wr)),dtype=bool)
        code=[f,g,h,l]
        record(out,["shape",code,[len(wl),len(wr)]])
        stats["normalized assignments"]+=rem.size
        stats["assignments before affine normalization"]+=int(wl.sum()*wr.sum())
        for i in sorted(range(8),key=lambda v:abs(4*v-sum(f[0])-sum(g[0]))):
            if not rem.any():
                break
            for p in (0,1):
                for r in (3,0,6,2,4,1,5):
                    a=H[i,p,r]; b=neg[J[7-i,p,6-r]]
                    if not (a.any() and b.any()):
                        continue
                    killed=(a[:,None]&b[None,:])!=0
                    if not (rem & killed).any():
                        continue
                    # A matching bit certifies two disjoint pair selections
                    # with opposite sums, total length 14, slack >=6. Keep
                    # the actual masks to replay every cut as a rectangle union.
                    record(out,["join",i,p,r,a.tobytes().hex(),b.tobytes().hex()])
                    stats["join cuts"]+=1
                    rem &= ~killed
                    if not rem.any():
                        break
                if not rem.any():
                    break
        if rem.any():
            stats["shapes failing for some labeling"]+=1
            stats["normalized failures"]+=int(rem.sum())
            w=int(wl @ rem @ wr)
            stats["failures before affine normalization"]+=w
            P=tuple(sorted(map(sum,S)))
            badprofiles[P]+=w
            record(out,["remaining",np.packbits(rem,bitorder="little").tobytes().hex()])
            if len(examples)<4:
                x,y=np.argwhere(rem)[0]
                vv=[fiber(*t)[0] for t in code]
                j,k=divmod(int(x),len(vv[1])); m,n=divmod(int(y),len(vv[3]))
                examples.append([v[q].tolist() for v,q in zip(vv,(j,k,m,n))])
        else:
            stats["shapes completely covered"]+=1
print("Exact exhaustive join over 353 high-collision shapes:",dict(stats))
print("Counts fix the shape-to-parity assignment; no factor for parity permutations.")
print("Primary-direction failures by profile:",sorted(badprofiles.items()))
print("First surviving labelled capacity matrices, if any:",examples)
print("Replay masks and remaining assignment bitmaps:",path,sha.hexdigest())
```
