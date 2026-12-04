```python
import io, json, os, tempfile, zipfile

SOURCE = r'''
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import hashlib
import numpy as np

D = 2048
W = 576
K = 4*D**2
L = [p for p in product((-1,0,1), repeat=3) if p > (0,0,0)]
L += [tuple(-x for x in p) for p in L]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def neg(i): return (i+13)%26

# A hull certificate is just two ordered label lists. The checker derives
# its Gram inequalities from those lists; there are no fitted weights.
def grammar(P,M):
    assert all(dot(L[i],L[j]) == 1 for i in P for j in M)
    orth = [(side,i,j) for side,S in enumerate((P,M)) for i,j in combinations(S,2)]
    g = []
    if len(P)==len(M)==2:
        for side,S in enumerate((P,M)):
            u,v = (L[i] for i in S)
            g.extend([(side,u,sub(u,v)), (side,v,sub(v,u))])
        # Each projected point is perpendicular to both segment directions.
        # Those directions are nonzero and mutually perpendicular, and the
        # two projected points still pair to 1. Thus y=x/(x.x).
    else:
        side = 0 if len(P)==1 else 1
        n = L[(P,M)[side][0]]
        A = [L[i] for i in (M,P)[side]]
        d = dot(A[0],cross(A[1],A[2]))
        assert d != 0
        for i in range(3):
            c = cross(A[(i+1)%3],A[(i+2)%3])
            g.append((side,n,tuple(t if d>0 else -t for t in c)))
        # Singleton on the primal side: weights are M^{-1} G n/(n' G n).
        # Cramer's rule gives precisely the three sign tests above. Their
        # sum is 1 since n'M=(1,1,1). Swap G with G^{-1} for dual singleton.
    return g,orth

def catalog():
    out = []
    for i in range(13):
        ms = [j for j in range(26) if dot(L[i],L[j])==1]
        for t in combinations(ms,3):
            if dot(L[t[0]],cross(L[t[1]],L[t[2]])):
                out.extend([((i,),t),(t,(i,))])
    for p in combinations(range(26),2):
        if p > tuple(sorted(neg(i) for i in p)): continue
        ms = [j for j in range(26) if all(dot(L[i],L[j])==1 for i in p)]
        out.extend((p,m) for m in combinations(ms,2))
    return sorted(set(out))

CAT = catalog()
RULE = [grammar(*c) for c in CAT]
G = sorted({t for g,o in RULE for t in g})
GI = {t:i for i,t in enumerate(G)}
GIDX = np.array([[GI[t] for t in g]+[len(G)]*(4-len(g)) for g,o in RULE])
V = L + sorted({p for side,n,d in G for p in (n,d)}-set(L))
VEC = np.array(V,dtype=np.int64).T
GA = [[(i,V.index(n),V.index(d)) for i,(side,n,d) in enumerate(G) if side==s]
      for s in range(2)]
GA = [np.array(x).T for x in GA]

# Seven support directions: four body diagonals up to sign, then three
# coordinate axes. Enclose each entry of dir'R by rational Bernstein bounds.
DIR = np.array([(1,i,j) for i,j in product((-1,1),repeat=2)]+list(np.eye(3,dtype=int)),dtype=np.int64)
TRI = np.indices((3,3,3)).reshape(3,27)
def admissible(N,ijk):
    m = [max(0,t,-t-1) for t in ijk]
    return (N+max(m))**2<=2*N*N and sum(m)<=N
def orientation(N,ijk):
    a = [2*i+t for i,t in zip(ijk,TRI)]
    b = [4*np.choose(t,[i*i,i*(i+1),(i+1)**2]) for i,t in zip(ijk,TRI)]
    x,y,z = a
    X,Y,Z = b
    w,h = 4*N*N,2*N
    H = (w+X+Y+Z)[:,None,None]
    assert H.min()>0
    M = np.stack([w+X-Y-Z,2*(x*y-h*z),2*(x*z+h*y),
                  2*(x*y+h*z),w-X+Y-Z,2*(y*z-h*x),
                  2*(x*z-h*y),2*(y*z+h*x),w-X-Y+Z],axis=-1).reshape(27,3,3)
    v = D*(DIR@M)
    return (v//H).min(axis=0), -((-v)//H).min(axis=0)
def direction_arrays(N,ijk):
    l,h = np.array([orientation(N,t) for t in ijk],dtype=np.int32).transpose(1,0,2,3)
    return tuple(np.ascontiguousarray(v.reshape(-1,3)) for v in (l+h,h-l,abs(l+h)+h-l))

def mul(a,b,c,d):
    v,w,x,y = a*c,a*d,b*c,b*d
    return np.minimum(np.minimum(v,w),np.minimum(x,y)),np.maximum(np.maximum(v,w),np.maximum(x,y))
def scaled(l,h,b,t):
    # Rational interval [l,h]/[b,t], b>0, rounded out to multiples of 1/D.
    return D*l//np.where(l>=0,t,b), -((-D*h)//np.where(h>=0,b,t))
def vbox(box,W=W):
    (a,A),(b,B),(c,C),(r,R),(s,S) = box
    n,m,k = VEC
    lo = [[],[]]; hi = [[],[]]
    def add(side,l,h,v,w):
        p,q=scaled(l,h,v,w)
        lo[side].append(p); hi[side].append(q)
    al,ah = np.minimum(a*m,A*m),np.maximum(a*m,A*m)
    bl,bh = np.minimum(b*k,B*k),np.maximum(b*k,B*k)
    add(0,W*n+al+bl,W*n+ah+bh,W,W)
    l,h=mul(W*m+np.minimum(c*k,C*k),W*m+np.maximum(c*k,C*k),r,R)
    add(0,l,h,W**2,W**2)
    add(0,np.minimum(s*k,S*k),np.maximum(s*k,S*k),W,W)
    add(1,n,n,1,1)
    l,h = W*m-np.maximum(a*n,A*n),W*m-np.minimum(a*n,A*n)
    add(1,l,h,r,R)
    el,eh = mul(-h,-l,c,C)
    l = W**2*k-W*np.maximum(b*n,B*n)+el
    h = W**2*k-W*np.minimum(b*n,B*n)+eh
    add(1,l,h,W*s,W*S)
    return [(np.array(x),np.array(y)) for x,y in zip(lo,hi)]

def gram_truth(bounds):
    ok = np.ones(len(G)+1,dtype=bool)
    for (l,h),(ix,i,j) in zip(bounds,GA):
        lower,_ = mul(l[:,i],h[:,i],l[:,j],h[:,j])
        ok[ix] = lower.sum(axis=0)>=0
    return ok[GIDX].all(axis=1)

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def evaluate(box,U,W=W):
    # Leaf IDs: 0 GAP, 1..169 direct, 170+c hull, 65000 projected KZ,
    # 65001+i primal KZ. Outside-chart cubes have an independent root cut.
    (a,A),(b,B),(c,C),(r,R),(s,S)=box
    N=U[0].shape[0]//7
    if S*S*W**2 < r*r*(W**2-C*C):
        return np.full(N,65000,dtype=np.uint16)
    bounds = vbox(box,W)
    l,h=bounds[0]
    bad=np.flatnonzero((np.maximum(-l[:,:13],h[:,:13])**2).sum(axis=0)<D**2)
    if len(bad): return np.full(N,65001+int(bad[0]),dtype=np.uint16)
    lengths=[]; ax=[]
    for l,h in bounds:
        v=np.ascontiguousarray((l+h)[:,:13],dtype=np.int32)
        e=np.ascontiguousarray((h-l)[:,:13],dtype=np.int32)
        # Coordinate estimates are divided by 4D^2. The int32 products
        # occur only here; establish an explicit overflow bound first.
        limit=3*(int(abs(U[0]).max())*int(abs(v).max())+
                 int(U[2].max())*int(e.max())+int(U[1].max())*int(abs(v).max()))
        assert limit < 2**31
        center=(U[0]@v).reshape(N,7,13)
        err=(U[2]@e+U[1]@abs(v)).reshape(N,7,13)
        lengths.append((abs(center[:,:4])+err[:,:4]).max(axis=1))
        ax.append((center[:,4:],err[:,4:]))
    i,j = [u.argmin(axis=1) for u in lengths]
    seq=np.arange(N)
    p,q=lengths[0][seq,i],lengths[1][seq,j]
    direct=p.astype(np.int64)*q<=3*K*K
    ids=np.where(direct,1+13*i+j,0).astype(np.uint16)
    remaining=pack(~direct)
    if not remaining: return ids
    axis=[]
    for cc,ee in ax:
        pos=[tuple(pack(cc[:,d,t]>=ee[:,d,t]) for d in range(3)) for t in range(13)]
        minus=[tuple(pack(-cc[:,d,t]>=ee[:,d,t]) for d in range(3)) for t in range(13)]
        axis.append((pos+minus,minus+pos))
    @lru_cache(None)
    def pair(side,i,j):
        p,m=axis[side]
        val=-1
        for d in range(3): val &= (p[i][d]&p[j][d]) | (m[i][d]&m[j][d])
        return val
    for ci in np.flatnonzero(gram_truth(bounds)):
        ok=remaining
        for t in RULE[ci][1]:
            ok &= pair(*t)
            if not ok: break
        remaining ^= ok
        while ok:
            bit=ok&-ok
            ids[bit.bit_length()-1]=170+ci
            ok^=bit
        if not remaining: break
    return ids

def shape_grid():
    ends=[[0,72,144,216,288],list(range(-288,289,72)),[0,72,144,216,288],
          [495,504,540,576,612,648],[432,468,504,540,560]]
    assert [(F(e[0],W),F(e[-1],W)) for e in ends] == [
        (0,F(1,2)),(-F(1,2),F(1,2)),(0,F(1,2)),(F(55,64),F(9,8)),(F(3,4),F(35,36))]
    assert all(all(x<y for x,y in zip(e,e[1:])) for e in ends)
    return list(product(*(list(zip(e,e[1:])) for e in ends)))

def generate(N=16):
    assert N%2==0 and 170+len(CAT)<65000
    grid=list(product(range(-N//2,N//2),repeat=3))
    chart=[t for t in grid if admissible(N,t)]
    shapes=shape_grid()
    U=direction_arrays(N,chart)
    tree=np.array([evaluate(b,U) for b in shapes],dtype="<u2")
    n=tree.size
    print("shape boxes, orientation cubes retained / total, signed hull rules:",len(shapes),len(chart),len(grid),len(CAT))
    for label,mask in [('KZ',tree>=65000),('direct',(tree>0)&(tree<170)),
                       ('hull',(tree>=170)&(tree<65000)),('gap',tree==0)]:
        k=int(np.count_nonzero(mask))
        print(label,k,"/",n)
    for name,pred in [('1x3',lambda p,m:len(p)==1),('2x2',lambda p,m:len(p)==len(m)==2),
                       ('3x1',lambda p,m:len(m)==1)]:
        counts=np.bincount(tree.ravel(),minlength=65014)
        print(name,sum(int(counts[170+i]) for i,c in enumerate(CAT) if pred(*c)))
    for label,mask in [('hull',(tree>=170)&(tree<65000)),('gap',tree==0)]:
        flat=np.flatnonzero(mask)
        if len(flat):
            i,j=map(int,np.unravel_index(flat[len(flat)//2],tree.shape))
            leaf=int(tree[i,j])
            print("Example",label,"shape endpoints /",W,shapes[i],"orientation lower corner /",N,chart[j],
                  "id",leaf,"signed labels",
                  [[L[k] for k in group] for group in CAT[leaf-170]] if leaf>=170 else None)
    return tree,chart,shapes
'''
ns = {"__name__":"kz_replay"}
exec(SOURCE,ns)
tree,chart,shapes=ns["generate"]()
raw=tree.tobytes(order="C")
path=os.path.join(tempfile.mkdtemp(prefix="kz-replay-",dir="."),"coarse.zip")
with zipfile.ZipFile(path,"x",compression=zipfile.ZIP_DEFLATED) as z:
    z.writestr("kz_replay.py",SOURCE)
    z.writestr("tree.u16le",raw)
    z.writestr("roots.json",json.dumps({"order":"shape major, orientation minor","W":576,"N":16,
                                         "shapes":shapes,"chart":chart},separators=(",",":")))
with zipfile.ZipFile(path) as z:
    assert z.testzip() is None and z.read("tree.u16le")==raw
print("Partial tree and generator:",path,"archive bytes:",os.path.getsize(path),
      "uncompressed leaf SHA256:",ns["hashlib"].sha256(raw).hexdigest())
```
