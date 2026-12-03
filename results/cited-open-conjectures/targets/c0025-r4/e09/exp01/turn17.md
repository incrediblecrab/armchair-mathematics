```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
from pathlib import Path
from time import monotonic
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co2 on the 2300 unordered decompositions u=v+(u-v) of a fixed
# Leech minimal vector into minimal vectors. Work in sqrt(8)-scaled coordinates.
start = monotonic()
rng = np.random.default_rng(20261217)
def cyc(*cc):
    p = list(range(24))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1]=j-1
    return Permutation(p)
g24 = [cyc(tuple(range(1,24))),
       cyc((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)),
       cyc((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),
           (7,20),(8,14),(9,21),(11,17),(13,22),(15,19))]
def move(p,w):
    return sum(1<<p[i] for i in range(24) if w>>i&1)
for ex in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = sum(1<<i for i in ex)
    code=[0]
    for i in range(12):
        code += [w^(poly<<i) for w in code]
    code=[w|((w.bit_count()%2)<<23) for w in code]
    octads=[w for w in code if w.bit_count()==8]
    if len(octads)==759 and all(move(g.array_form,w) in setO
                                for setO in [set(octads)] for g in g24 for w in octads):
        break
else:
    raise ArithmeticError("Golay coordinate labelling")
E=np.eye(24,dtype=np.int8)
u=4*(E[0]-E[1])
v=4*(E[0]-E[2])
def signs(w):
    return np.array([1-2*((w>>i)&1) for i in range(24)],dtype=np.int8)
signcode=np.array([signs(w) for w in code])
vectors=[]
def take(A):
    vectors.extend(A[(A[:,0]-A[:,1])==4])
for i,j in combinations(range(24),2):
    take(np.array([4*(s*E[i]+t*E[j]) for s in (-1,1) for t in (-1,1)]))
sg8=np.array([signs(w)[:8] for w in range(256) if w.bit_count()%2==0])
for w in octads:
    if w&3==3:
        A=np.zeros((len(sg8),24),dtype=np.int8)
        A[:,[i for i in range(24) if w>>i&1]]=2*sg8
        take(A)
for j in range(24):
    take(signcode*(1-4*E[j]))
lookup={}
reps=[]
for w in vectors:
    key=w.tobytes()
    if key not in lookup:
        i=len(reps)
        lookup[key]=lookup[(u-w).tobytes()]=i
        reps.append(w)
R=np.array(reps)
n=len(R)
assert n==2300 and len(vectors)==len(lookup)==4600
v0=lookup[v.tobytes()]
print("Leech degree:",n,"oriented vectors:",len(vectors),flush=True)

# Stabilizer of the marked decomposition: monomial automorphisms,
# followed by Conway's sextet transformations through coordinates 0,1,2.
M24=PermutationGroup(g24)
_,ss=M24.schreier_sims_incremental(base=[0,1,2])
small=[g.array_form for g in ss if all(g(i)==i for i in range(3))]
extra=[g.array_form for g in ss if g(0)==0 and g(1)==1 and g(2)!=2]
ident24=np.arange(24)
sg=[np.array(p.array_form) for p in g24]
# Find a Mathieu permutation exchanging 0,1 and fixing 2.
tt=[ident24]
seen={(0,1,2)}
for t in tt:
    if tuple(t[:3])==(1,0,2):
        swap=t
        break
    for g in sg:
        w=g[t]
        key=tuple(w[:3])
        if key not in seen:
            seen.add(key)
            tt.append(w)
else:
    raise ArithmeticError("missing transporter")
def permute(A,g):
    return A[...,np.argsort(g)]
ops=[lambda A,g=g:permute(A,g) for g in small]
ops.append(lambda A:-permute(A,swap))
basis={}
for w in code:
    if w&7:
        continue
    a=w
    while a and a.bit_length() in basis:
        a^=basis[a.bit_length()]
    if a:
        basis[a.bit_length()]=a
        ops.append(lambda A,s=signs(a):A*s)
assert len(basis)==9
for j in range(3,24):
    t=7|(1<<j)
    masks=[t]+[w^t for w in octads if w&t==t]
    assert len(masks)==6 and sum(masks)==(1<<24)-1
    cols=np.array([[i for i in range(24) if w>>i&1] for w in masks])
    def sext(A,cols=cols):
        b=A[...,cols]
        sums=b.sum(axis=-1,keepdims=True)
        assert not np.any(sums%2)
        b=(b-sums//2).astype(np.int8)
        b[...,1,:]*=-1
        z=np.empty_like(A)
        z[...,cols]=b
        return z
    ops.append(sext)
def induced(op):
    assert np.array_equal(op(u),u)
    p=np.array([lookup[w.tobytes()] for w in op(R)],dtype=np.uint16)
    assert len(np.unique(p))==n
    return p
hs=np.array([induced(op) for op in ops])
assert np.all(hs[:,v0]==v0)
outside=induced(lambda A:permute(A,extra[0]))
assert outside[v0]!=v0
def orbits(ps):
    left=set(range(n))
    out=[]
    while left:
        a=[min(left)]
        left.remove(a[0])
        for i in a:
            for j in ps[:,i]:
                if int(j) in left:
                    left.remove(int(j))
                    a.append(int(j))
        out.append(np.asarray(a,dtype=int))
    return sorted(out,key=len)
O=orbits(hs)
assert list(map(len,O))==[1,891,1408] and len(orbits(np.vstack([hs,outside])))==1
nh=18393661440 if False else 2*(2**15*prod(2**i-(-1)**i for i in range(2,7))//3)
N=n*nh
assert N==42305421312000
# Compact generators, retaining their lifts to all 2300 points.
ip=np.arange(n,dtype=np.uint16)
oi=np.full(n,-1,dtype=int)
oi[O[1]]=np.arange(891)
def group(ps):
    return PermutationGroup([Permutation(p.tolist()) for p in ps])
fg=[]
for i in range(12):
    g=ip
    for j in rng.integers(len(hs),size=30+i):
        g=hs[j,g]
    fg.append(g)
    if i>=2:
        K=group([oi[h[O[1]]] for h in fg])
        if K.order()==nh:
            break
else:
    raise ArithmeticError("stabilizer order not attained")
# Orbit-stabilizer attains the full order of the Leech vector stabilizer Co2.
print("Co2 stabilizer suborbits and exact order:",list(map(len,O)),nh,
      "Co2 order:",N,flush=True)
work=Path(tempfile.mkdtemp(prefix="co2-",dir="."))
np.savez_compressed(work/"action.npz",hg=fg,outside=outside,basepoint=v0)
print("Co2 action artifact:",work.name,flush=True)

# Classify H=U6(2).2 on the faithful 891-point orbit. Keep each
# transversal half factored to avoid a huge array of full permutations.
tr=K.basic_transversals
degrees=[len(s) for s in tr]
def cut(ds):
    return min(range(len(ds)+1),key=lambda j:max(prod(ds[:j]),prod(ds[j:])))
split=cut(degrees)
id0=np.arange(891,dtype=np.uint16)
def expand(ss):
    a=id0[None,:]
    for s in ss:
        p=np.array([g.array_form for g in s.values()],dtype=np.uint16)
        a=a[:,p].reshape(-1,891)
    return a
def invert(a):
    b=np.empty_like(a)
    b[np.arange(len(a))[:,None],a]=id0
    return b
class Half:
    def __init__(self,ss):
        k=cut([len(s) for s in ss])
        self.a,self.b=expand(ss[:k]),expand(ss[k:])
        self.ai,self.bi=invert(self.a),invert(self.b)
        self.i=np.arange(len(self.a))[:,None,None]
        self.j=np.arange(len(self.b))[None,:,None]
        self.size=len(self.a)*len(self.b)
    def base(self,B,inv):
        if inv:
            return self.bi[self.j,self.ai[:,None,B]]
        return self.a[self.i,self.b[None,:,B]]
    def evaluate(self,x,inv,sl):
        if inv:
            return self.bi[self.j,self.ai[self.i[sl],x]]
        return self.a[self.i[sl],self.b[self.j,x]]
T,H=Half(tr[:split]),Half(tr[split:])
assert T.size*H.size==nh
B=np.asarray(K.base)
tb,hib=T.base(B,False),H.base(B,True)
def pack(x):
    return np.ascontiguousarray(x).reshape(-1,len(B)).view("V"+str(2*len(B))).ravel()
orbs,rows,done={},{},set()
covered=0
def sig(g):
    g=g.tolist()
    used=bytearray(len(g))
    cc=Counter()
    for i in range(len(g)):
        j,k=i,0
        while not used[j]:
            used[j]=1
            j=g[j]
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
def matches(s,x):
    i=np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[i]==x))
def add(g):
    global covered
    key=g.tobytes()
    if key in done:
        return False
    done.add(key)
    st=sig(g)
    p=oi[g[O[1]]].astype(np.uint16)
    old=orbs.get(st,[])
    yy=[]
    step=max(1,4096//len(T.b))
    for k in range(0,len(T.a),step):
        sl=slice(k,k+step)
        y=pack(T.evaluate(p[tb[sl]],True,sl))
        if any(matches(s,y) for s in old):
            return False
        yy.append(y)
    ts=np.concatenate(yy)
    orb=np.unique(pack(H.evaluate(p[hib],False,slice(None))))
    assert H.size%len(orb)==0
    cen=H.size//len(orb)*matches(orb,ts)
    assert cen and nh%cen==0
    size=nh//cen
    orbs.setdefault(st,[]).append(orb)
    order=lcm(*(k for k,m in st))
    rows[key]=(g,order,dict(st)[1],size)
    covered+=size
    assert covered<=nh
    return True
add(ip)
for g in list(hs)+fg:
    add(g)
for i in range(8000):
    if covered==nh or monotonic()-start>265:
        break
    g=ip
    for j in rng.integers(len(fg),size=28+i%13):
        g=fg[j][g]
    if add(g):
        h=g
        for j in range(2,rows[g.tobytes()][1]):
            h=g[h]
            add(h)
np.savez_compressed(work/"classes.npz",reps=[r[0] for r in rows.values()],
                    sizes=[r[3] for r in rows.values()])
hist=Counter()
for g,o,f,s in rows.values():
    hist[f]+=s
print("H class count and sum:",len(rows),covered,"expected",nh,
      "stabilizer histogram:",sorted(hist.items()),flush=True)
fixed=n*sum(Fraction(s,f) for f,s in hist.items())
if covered==nh:
    assert all(n*s%f==0 for f,s in hist.items())
    assert sum(f*s for f,s in hist.items())==3*nh
    D=N-int(fixed)
    print("Co2 degree 2300 D",D,"delta",Fraction(D,N),"margin",325*D-89*N)
else:
    print("Partial Co2 D interval:",N-fixed-n*(nh-covered),N-fixed)
```
