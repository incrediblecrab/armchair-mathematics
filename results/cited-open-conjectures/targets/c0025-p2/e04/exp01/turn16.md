```python
from itertools import product, combinations
from random import Random
from time import monotonic
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# J2 is the remaining nonabelian simple group of order <= 10^6 not
# covered above. Reconstruct its permutation generators from the local
# U3(3) actions in the Hall-Janko graph, then count its index-100 row.
start = monotonic()
def compose(a,b):
    return b.translate(a+bytes(range(len(a),256)))
def inverse(a):
    return bytes(a.index(i) for i in range(len(a)))
def closure(gens,limit):
    I = bytes(range(len(gens[0])))
    tabs = [g+bytes(range(len(g),256)) for g in gens]
    els,seen = [I],{I}
    for v in els:
        for s in tabs:
            w = v.translate(s)
            if w not in seen:
                seen.add(w)
                els.append(w)
                if len(els)>limit:
                    return None
    return els
def order(g):
    a = g
    k = 1
    while a != bytes(range(len(g))):
        a = compose(g,a)
        k += 1
    return k
def plus(a,b): return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
def mul(a,b):
    x,y,u,v = a%3,a//3,b%3,b//3
    return (x*u-y*v)%3+3*((x*v+y*u)%3)
def bar(a): return a%3+3*((-(a//3))%3)
def norm(v):
    a = next(i for i in v if i)
    inv = next(i for i in range(1,9) if mul(a,i)==1)
    return tuple(mul(inv,x) for x in v)
def herm(v,w):
    t = 0
    for a,b in zip(v,w): t = plus(t,mul(a,bar(b)))
    return t
def trans(x,y,z):
    k = mul(3,plus(plus(x,y),z))
    return tuple(plus(a,k) for a in (x,y,z))
pts = sorted({norm(v) for v in product(range(9),repeat=3) if any(v)})
p28 = [v for v in pts if herm(v,v)==0]
p63 = [v for v in pts if herm(v,v)!=0]
maps = [lambda x,y,z:(y,z,x),lambda x,y,z:(mul(3,x),mul(6,y),z),trans]
def induced(points):
    return [bytes(points.index(norm(f(*v))) for v in points) for f in maps]
g28,g63 = induced(p28),induced(p63)
U = closure(g28,6048)
assert len(U)==6048
ords = [order(g) for g in U]
a = U[ords.index(2)]
for b,k in zip(U,ords):
    if k==3 and order(compose(a,b))==7:
        L = closure([a,b],168)
        if L is not None and len(L)==168: break
else:
    raise ArithmeticError("no index-36 stabilizer")
rep,which = [],{}
for g in U:
    if g not in which:
        i = len(rep)
        rep.append(g)
        for h in L: which[compose(g,h)] = i
assert len(rep)==36
g36 = [bytes(which[compose(s,g)] for g in rep) for s in g28]
frames = [v for v in combinations(range(63),3)
          if all(herm(p63[i],p63[j])==0 for i,j in combinations(v,2))]
assert len(frames)==63
gf = [bytes(frames.index(tuple(sorted(s[i] for i in v))) for v in frames) for s in g63]

def relations(gs,hs,val,symmetric):
    n,m = len(gs[0]),len(hs[0])
    acts = [(np.array(list(g))[:,None]*m+np.array(list(h))[None,:]).ravel()
            for g,h in zip(gs,hs)]
    label = np.full(n*m,-1,dtype=np.int32)
    cnt = 0
    for t in range(n*m):
        if label[t]!=-1: continue
        todo = [t]
        label[t] = cnt
        for v in todo:
            for a in acts:
                w = a[v]
                if label[w]==-1:
                    label[w] = cnt
                    todo.append(w)
        cnt += 1
    label = label.reshape(n,m)
    pieces = []
    used = set()
    for i in range(cnt):
        if i in used: continue
        r = label==i
        if symmetric:
            if np.trace(r): continue
            used.update(label[r.T].tolist())
            r = r|r.T
        pieces.append((r,int(r[0].sum())))
    def build(i,left,mat):
        if left==0:
            yield mat
        elif i<len(pieces):
            yield from build(i+1,left,mat)
            r,k = pieces[i]
            if k<=left: yield from build(i+1,left-k,mat|r)
    return list(build(0,val,np.zeros((n,m),dtype=bool)))

def transporter(A):
    eye = np.eye(100,dtype=np.int16)
    def dfs(x,y):
        while True:
            k = int(max(x.max(),y.max()))+1
            X = np.column_stack((x,A@eye[x,:k]))
            Y = np.column_stack((y,A@eye[y,:k]))
            _,z = np.unique(np.vstack((X,Y)),axis=0,return_inverse=True)
            x,y = z[:100],z[100:]
            cx,cy = np.bincount(x,minlength=z.max()+1),np.bincount(y,minlength=z.max()+1)
            if not np.array_equal(cx,cy): return None
            if len(cx)==k: break
        if k==100:
            p = np.argsort(y)[x]
            assert np.array_equal(A,A[np.ix_(p,p)])
            return bytes(p.tolist())
        col = min((int(h),c) for c,h in enumerate(cx) if h>1)[1]
        a = np.flatnonzero(x==col)[0]
        u = x.copy()
        u[a] = k
        for b in np.flatnonzero(y==col):
            v = y.copy()
            v[b] = k
            res = dfs(u,v)
            if res is not None: return res
        return None
    x,y = np.zeros(100,dtype=int),np.zeros(100,dtype=int)
    x[0],y[1] = 1,1
    return dfs(x,y)

def find_group():
    near = relations(g36,g36,14,True)
    J = np.ones((100,100),dtype=np.int16)
    eye = np.eye(100,dtype=np.int16)
    for far_g in (g63,gf):
        cross = relations(g36,far_g,21,False)
        far = relations(far_g,far_g,24,True)
        H = [bytes([0]+[1+j for j in g]+[37+j for j in h]) for g,h in zip(g36,far_g)]
        for X,Y,Z in product(near,cross,far):
            A = np.zeros_like(eye)
            A[0,1:37] = A[1:37,0] = 1
            A[1:37,1:37],A[1:37,37:],A[37:,1:37],A[37:,37:] = X,Y,Y.T,Z
            if not np.array_equal(A@A,24*eye+2*A+12*J): continue
            s = transporter(A)
            if s is None: continue
            si = inverse(s)
            gens = H+[compose(s,compose(h,si)) for h in H]
            G = PermutationGroup([Permutation(list(g)) for g in gens])
            if G.order()==604800 and G.is_transitive():
                return H,gens
    raise ArithmeticError("Hall-Janko action not reconstructed")

H,gens = find_group()
N = 604800
HH = closure(H,6048)
assert len(HH)==6048
from collections import Counter
from fractions import Fraction
hist = Counter(sum(i==j for i,j in enumerate(h)) for h in HH)
met = 0
for k,freq in hist.items():
    w,r = divmod(100*freq,k)
    assert not r
    met += w
D = N-met
print("J2/U3(3) index 100, H fixed-point histogram",sorted(hist.items()),
      "D",D,"delta",Fraction(D,N),"89|G|-325D",89*N-325*D,flush=True)

# Print a short reproducible generating pair for all remaining maximal rows.
rng = Random(604800)
def word():
    v = bytes(range(100))
    for _ in range(25): v = compose(rng.choice(gens),v)
    return v
for _ in range(60):
    a,b = word(),word()
    if PermutationGroup(Permutation(list(a)),Permutation(list(b))).order()==N:
        print("J2 generators (zero-based images, bytes.fromhex):",a.hex(),b.hex(),
              "seconds",round(monotonic()-start,1),flush=True)
        break
else:
    raise ArithmeticError("no generating pair")
```
