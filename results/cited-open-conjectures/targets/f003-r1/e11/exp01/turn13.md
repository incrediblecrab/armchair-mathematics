```python
from collections import Counter
from itertools import combinations
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co1: its monomial subgroup 2^11:M24 has odd index. Enumerate its
# projective involution and order-four classes, test inverse fusion, and
# produce explicit C^-1 C collisions. Do not equate subgroup counts to k_C.
rng = Random(98280)
E = bytes(range(24))
F = (1 << 24) - 1
MORDER = 244823040
ORDER = 4157776806543360000
def tab(p): return bytes.maketrans(E, p)
def mul(p,q): return q.translate(tab(p))
def inv(p):
    z = bytearray(24)
    for i,j in enumerate(p): z[j] = i
    return bytes(z)
def conj(p,x): return mul(p,mul(x,inv(p)))
def pts(w): return [i for i in E if w >> i & 1]
def image(w,p): return sum(1 << p[i] for i in pts(w))
def red(w): return min(w,w^F)
def act(p,w): return red(image(w,p))
def pg(gs): return PermutationGroup([Permutation(list(g)) for g in gs])
def closure(gs,expected):
    ts=list(map(tab,gs)); seen={E}; q=[E]
    for a in q:
        for t in ts:
            b=a.translate(t)
            if b not in seen:
                seen.add(b); q.append(b)
    assert len(q)==expected
    return q
def smallgens(elts,expected):
    if expected==1: return []
    H=pg([E]); gs=[]
    for g in elts:
        if not H.contains(Permutation(list(g))):
            gs.append(g); H=pg(gs)
            if H.order()==expected: return gs
    raise AssertionError(("generator shortfall",H.order(),expected))

poly=sum(1<<i for i in (0,1,5,6,7,9,11))
basis=[(poly<<i)|(1<<23) for i in range(12)]
code={0}
for w in basis: code.update([w^v for v in code])
W=sorted({red(w) for w in code})
assert len(W)==2048
wb=[]; sp={0}
for w in W:
    if w not in sp:
        wb.append(w); sp.update([red(x^w) for x in sp])
assert len(wb)==11 and sp==set(W)
octs=sorted(w for w in code if w.bit_count()==8)
o=octs[0]
outside=pts(F^o)
planes={}
for w in octs:
    if (w&o).bit_count()==4: planes.setdefault(w&o,[]).append(w&~o)
def direction(i,j):
    s=(1<<i)|(1<<j)
    return tuple(k for k,B in planes.items() if any(t&s==s for t in B))
d=direction(*outside[:2]); u=list(E)
for i in outside:
    u[i],=[j for j in outside if i!=j and direction(i,j)==d]
mg=[bytes([(i+1)%23 for i in range(23)]+[23]),
    bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]),bytes(u)]
M=pg(mg)
assert M.order()==MORDER
assert all(image(w,g) in code for g in mg for w in basis)
assert ORDER%(2048*MORDER)==0 and (ORDER//(2048*MORDER))%2==1

def diag(w): return np.array([1-2*(w>>i&1) for i in E],dtype=np.int16)
def mat(p,w):
    a=np.zeros((24,24),dtype=np.int16)
    a[list(p),list(E)]=8*diag(w)[list(p)]
    return a
Id=mat(E,0)
def mm(a,b):
    v=a@b
    assert np.all(v%8==0)
    return v//8
def same(a,b): return np.array_equal(a,b) or np.array_equal(a,-b)
def mcon(g,a): return mm(mm(g,a),g.T)
tets=[pts(15)]+[pts(w^15) for w in octs if w&15==15]
assert sorted(sum(tets,[]))==list(E)
S=8*np.eye(24,dtype=np.int16)
for j,T in enumerate(tets):
    S[np.ix_(T,T)]-=4
    if j==1: S[T]*=-1
assert np.array_equal(mm(S,S),Id)

# Independently verify the generated group contains Co2 from turns 9-12
# and is transitive on all 98280 minimal-vector lines.
def normlines(X):
    X=np.ascontiguousarray(X)
    X*=np.sign(X[np.arange(len(X)),np.argmax(X!=0,axis=1)])[:,None]
    return X.astype(np.int8)
r0=np.array([4,-4]+[0]*22,dtype=np.int8).tobytes()
front=[r0]; seen={r0}
while front:
    nxt=[]
    def add(X):
        for v in normlines(X):
            t=v.tobytes()
            if t not in seen: seen.add(t); nxt.append(t)
    for i in range(0,len(front),512):
        A=np.frombuffer(b"".join(front[i:i+512]),np.int8).reshape(-1,24)
        for g in mg: add(A[:,list(inv(g))])
        for w in wb: add(A*diag(w))
        X=A.astype(np.int16)@S.T
        assert np.all(X%8==0)
        add(X//8)
    front=nxt
assert len(seen)==98280 and 42305421312000*len(seen)==ORDER
print("Co1 minimal-line orbit",len(seen),"monomial index",ORDER//(2048*MORDER),flush=True)
del seen

# Complete projected list from the M24 census in turn 3, including identity.
data=[("1A",E,1),
      ("2A","ABFGRCDVIJKMLNUQPESWOHTX",11385),
      ("2B","KQIMWTPVCRAXDONGBJUFSHEL",31878),
      ("4A","KJHGTDVCIRQLMAXSNUPOBFWE",1912680),
      ("4B","QPFGMXJURSCOTWLABIDVHENK",637560),
      ("4C","FPKGCTQJELIORSHNVWBXMDUA",2550240)]
def unletter(s): return bytes(ord(c)-65 for c in s)
def involcentral(z):
    nfix=sum(i==j for i,j in enumerate(z))
    want=MORDER//{8:11385,0:31878}[nfix]
    H=pg([E]); gs=[]
    for _ in range(3000):
        g=bytes(M.coset_unrank(rng.randrange(MORDER)).array_form)
        a=mul(z,conj(g,z)); P=[E]; b=a
        while b!=E: P.append(b); b=mul(a,b)
        m=len(P)
        h=P[m//2] if m%2==0 else mul(inv(g),P[(m-1)//2])
        assert mul(h,z)==mul(z,h)
        if not H.contains(Permutation(list(h))):
            gs.append(h); H=pg(gs)
            if H.order()==want: return gs,closure(gs,want)
    raise AssertionError(("involution centralizer",H.order(),want))

def mult(x,y):
    p,w=x; q,v=y
    return mul(p,q),red(w^image(v,p))
def sinv(x):
    p,w=x; q=inv(p)
    return q,act(q,w)
def scon(g,x): return mult(mult(g,x),sinv(g))
def pretty(x):
    p,w=x
    return "".join(chr(65+j) for j in p)+"/"+hex(w)
ident=(E,0)
mons=[(g,0) for g in mg]+[(E,w) for w in wb]
rows=[]
for name,p,psz in data:
    if isinstance(p,str): p=unletter(p)
    assert M.contains(Permutation(list(p)))
    p2=mul(p,p); pi=inv(p)
    if p==E:
        cg=mg; rev=E
    elif p2==E:
        cg,H=involcentral(p); rev=E
    else:
        _,K=involcentral(p2)
        H=[g for g in K if mul(g,p)==mul(p,g)]
        assert len(H)*psz==MORDER
        cg=smallgens(H,len(H))
        rev=next(g for g in K if conj(g,pi)==p)
    assert conj(rev,pi)==p
    A={x:act(p,x) for x in W}
    shifts=[red(w^A[w]) for w in wb]
    maps=[{w:act(g,w) for w in W} for g in cg]
    remaining=set(W); stats=Counter()
    while remaining:
        w=min(remaining); remaining.remove(w); orb=[w]
        for x in orb:
            for y in [red(x^s) for s in shifts]+[f[x] for f in maps]:
                if y in remaining: remaining.remove(y); orb.append(y)
        a=(p,w); a2=mult(a,a)
        if a==ident or mult(a2,a2)!=ident: continue
        n=2 if a2==ident else 4
        iw=act(rev,act(pi,w))
        real=iw in orb
        size=psz*len(orb)
        stats[n,real]+=1
        rows.append((a,n,size,real,name))
    print("Co1 monomial projection",name,"(lift order,inverse fused):classes",dict(stats),flush=True)

# For involutions, explicitly fuse equal-type monomial classes in the full
# group by the odd-product transporter. Different lift square / absolute
# trace cannot fuse, even after changing the lift's sign.
pool=[mat(g,w) for g,w in mons]+[S]+[Id.copy() for _ in range(5)]
def walk():
    for _ in range(15):
        i,j=rng.sample(range(len(pool)),2)
        a,b=pool[i],pool[j]
        if rng.randrange(2): b=b.T
        pool[i]=mm(a,b) if rng.randrange(2) else mm(b,a)
    return pool[rng.randrange(len(pool))]
def typ(a):
    s=mm(a,a)
    assert same(s,Id)
    return (1 if np.array_equal(s,Id) else -1,abs(int(np.trace(a)))//8)
reps={}; nums=Counter(); misses=[]
for a,n,size,real,name in rows:
    if n==4:
        if not real: misses.append((name,pretty(a),size))
        continue
    A=mat(*a); t=typ(A); nums[t]+=1
    if t not in reps:
        reps[t]=a
        hit=None
        for g in mons:
            b=scon(g,a)
            if b!=a and mult(a,b)==mult(b,a):
                h=mult(sinv(a),b)
                assert h!=ident and mult(a,h)==b and mult(a,h)==mult(h,a)
                hit=(pretty(g),pretty(b),pretty(h));break
        assert hit is not None
        print("EXPLICIT Co1 collision type",t,"alpha",pretty(a),
              "(g,c2=g*alpha*g^-1,h=alpha^-1*c2)",hit,flush=True)
    else:
        Z=mat(*reps[t])
        for trial in range(1,1001):
            g=walk(); y=mcon(g,Z); b=mm(y,A)
            P=[Id]; u=b
            while not same(u,Id):
                P.append(u); u=mm(b,u)
                assert len(P)<=256
            if len(P)%2:
                transporter=mm(P[len(P)//2],g)
                assert same(mcon(transporter,Z),A)
                break
        else: raise AssertionError(("unproved involution fusion",t,pretty(a)))
print("Co1 complete involution types (lift square sign,absolute trace) and number of monomial classes:",dict(nums))
print("Co1 order-4 monomial classes",sum(n==4 for _,n,_,_,_ in rows),
      "not inverse-fused in monomial subgroup",misses,flush=True)

# Identify odd-order, small-fixed-rank h for the full Co1 coefficient step.
# These are only candidate targets. Test actual commuting and inverting
# monomial involutions; report no global coefficient from these lower bounds.
tests=[("11A","IMJNSUKTPFADXHOEBLQWRVCG"),
       ("15A","IATQWGKMLRDNVBFPEXJUSHCO"),("21A","DMUBRHKPVGTOWEQNLIJAXCFS"),
       ("23A","LCKOTDWNIRHMQGVBSXEPJUFA"),("7A","EIDRGUHXTFPLVJOSQKWNBACM")]
for tag,st in tests:
    h=unletter(st)
    assert M.contains(Permutation(list(h)))
    n=1;q=h
    while q!=E: n+=1;q=mul(q,h)
    fixed=[w for w in W if act(h,w)==w]
    diagtypes={typ(mat(E,w)) for w in fixed if w}
    print("Co1 target M24",tag,"h",st,"order",n,"commutes with diagonal involution types",
          sorted(diagtypes),"fixed projective sign words",len(fixed),flush=True)
```
