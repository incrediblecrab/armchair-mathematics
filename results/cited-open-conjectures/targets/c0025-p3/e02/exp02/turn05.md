```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import time, itertools, math
from collections import Counter
from fractions import Fraction as F
from random import Random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

start = time.monotonic()
rng = Random(2471)
N = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
U = 2**24-1
I = tuple(range(24))
E = np.eye(24, dtype=np.int64)
pw = 1 << np.arange(24, dtype=np.int64)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def span(B):
    a = [0]
    for b in B:
        a += [x^b for x in a]
    return a

gen = sum(1<<i for i in (0,1,5,6,7,9,11))
B = [(gen<<i)|(1<<23) for i in range(12)]
C = span(B)
cb = ((np.array(C)[:,None] & pw) != 0).astype(np.int16)
octs = [x for x in C if x.bit_count()==8]
O = octs[0]
A,V = list(bits(O)),list(bits(U^O))
tets = [sum(1<<i for i in s) for s in itertools.combinations(A,4)]

def sig(v):
    W = [x for x in octs if x>>v&1 and (x&O).bit_count()==4]
    return {i:frozenset(x&O for x in W if x>>i&1) for i in V}

s0 = sig(V[0])
backs = [{s:i for i,s in sig(w).items()} for w in V]
def octperm():
    while True:
        t = A.copy()
        rng.shuffle(t)
        part = dict(zip(A,t))
        m = {s:sum(1<<part[i] for i in bits(s)) for s in tets}
        back = rng.choice(backs)
        ims = {v:back.get(frozenset(m[x] for x in s0[v])) for v in V}
        if None not in ims.values():
            part.update(ims)
            p = tuple(part[i] for i in I)
            assert all(sum(1<<p[i] for i in bits(x)) in C for x in B)
            return p

gens = [tuple((i+1)%23 for i in range(23))+(23,)]+[octperm() for _ in range(5)]
a0 = [np.ones(24,dtype=np.int64)-4*E[0],8*E[0]]
a0 += [4*(E[i]-E[0]) for i in range(1,24)]
a0 += [2*((pw&x)!=0) for x in B]
ls = hermite_normal_form(Matrix(np.array(a0).T.tolist()))
L = np.array(ls,dtype=np.int64)
iv = np.array(8*ls.inv(),dtype=np.int64)
assert np.array_equal(iv@L,8*E)
Q = L.T@L//8
typ = np.zeros(1<<24,dtype=np.uint8)
for i in I:
    n = 1<<i
    cross = sum(1<<j for j in range(i) if Q[j,i]%2)
    u = np.arange(n,dtype=np.uint32)&cross
    for k in (16,8,4,2,1): u ^= u>>k
    typ[n:2*n] = typ[:n]^(u&1)^((Q[i,i]//2)%2)
typ = np.where(typ,3,4).astype(np.uint8)
short = [np.array([4*(E[i]+s*E[j]) for i in I for j in range(i) for s in (-1,1)])]
osigns = np.array([[1]+[1-2*(j>>k&1) for k in range(6)]+[1-2*(j.bit_count()&1)] for j in range(64)])
for o in octs:
    z = np.zeros((64,24),dtype=np.int8)
    z[:,list(bits(o))] = 2*osigns
    short.append(z)
z = 1-2*cb[cb[:,0]==0]
short.extend(z*(1-4*E[i]) for i in I)
S = np.concatenate(short).astype(np.int8)
del short
sid = (((S@iv.T//8)&1)@pw).astype(np.int32)
nn = len(S)
assert len(np.unique(sid))==nn==98280 and np.all(typ[sid]==4)
typ[sid]=2
typ[0]=0
lookup = np.full(1<<24,-1,dtype=np.int32)
lookup[sid]=np.arange(nn,dtype=np.int32)

def lat(s):
    z = iv@s
    assert not np.any(z%8)
    return z//8

T = tets[0]
sext = [T]+[T^o for o in octs if T&o==T]
X = 2*E.copy()
for b in sext:
    ix = list(bits(b))
    X[np.ix_(ix,ix)] -= 1
X[list(bits(T))] *= -1
assert not np.any(iv@X@L%16)
lib = [iv@X@L//16]+[lat(L[np.argsort(p)]) for p in gens]
for b in B: lib.append(lat((1-2*((pw&b)!=0).astype(int))[:,None]*L))
lib += [rng.choice(lib)@rng.choice(lib) for _ in range(64)]
assert all(np.array_equal(m.T@Q@m,Q) for m in lib)

def fspace(m):
    piv = {}
    ker = []
    for i,x in enumerate((pw@((m-E)&1)).tolist()):
        y=1<<i
        while x and x.bit_length() in piv:
            a,b=piv[x.bit_length()]
            x^=a
            y^=b
        if x: piv[x.bit_length()]=x,y
        else: ker.append(y)
    if len(ker)>8: return None
    return np.array(span(ker),dtype=np.int32)

def inspect(m):
    v=fspace(m)
    if v is None or len(v)==1: return None
    a,b,c=map(int,np.bincount(typ[v],minlength=5)[2:5])
    if c: return None
    tr=[]
    u=E
    for o in range(1,151):
        u=u@m
        tr.append(int(np.trace(u)))
        if abs(tr[-1])==24: break
    else: raise ArithmeticError("order")
    alt=tuple(x*(-1)**i for i,x in enumerate(tr,1))
    return (a,b,o,max(tuple(tr),alt))

wanted={(0,3,9),(0,3,18),(1,2,20),(1,2,24),(2,1,15),(2,1,30),
        (3,0,12),(3,0,18),(3,12,6),(5,10,5),(5,10,10),
        (7,8,12),(9,6,9),(27,36,6)}
reps={}
def add(m):
    key=inspect(m)
    if key is not None and key not in reps:
        reps[key]=m.copy()
        if key[2]>2:
            for d in range(2,key[2]):
                if key[2]%d==0 or math.gcd(d,key[2])==1:
                    h=np.linalg.matrix_power(m,d)
                    k=inspect(h)
                    if k is not None: reps.setdefault(k,h)
m=E
for it in range(140000):
    m=m@rng.choice(lib)
    add(m)
    if it%1000==0 and (wanted<={k[:3] for k in reps} or time.monotonic()-start>27):
        break
print("Witness search (not used as a completeness criterion):",sorted(k[:3] for k in reps),flush=True)

def norm6(x):
    y=L@((x&pw)!=0).astype(np.int64)
    for p in (0,1):
        cand=(y-2*p-4*cb+4)%8-4
        sq=(cand*cand).sum(axis=1)
        for i in np.flatnonzero(sq<=48):
            w=cand[i].copy()
            if sq[i]==48 and (sum(y-w)-8*p)%16==0: return w
            for j in I:
                for s in (-8,8):
                    if sq[i]+2*s*w[j]+64==48 and (sum(y-w)-s-8*p)%16==0:
                        w[j]+=s
                        return w
    raise ArithmeticError("norm-6 coset")

# Count centralizing lattice isometries using their images on a basis made of
# cyclic orbits of short vectors. A timeout only increases the centralizer bound.
def centralizer(m,key,budget):
    a,b,o,tr=key
    r=L@m@iv
    v=fspace(m)
    extra=np.array([norm6(int(x)) for x in v[typ[v]==3]],dtype=np.int8).reshape(-1,24)
    W=np.concatenate([S,-S,extra,-extra])
    n=len(W)
    neg=np.r_[np.arange(nn,2*nn),np.arange(nn),np.arange(2*nn+b,n),np.arange(2*nn,2*nn+b)].astype(np.int32)
    cols=(pw@(m&1)).tolist()
    tabs=[np.array(span(cols[i:i+8]),dtype=np.int32) for i in (0,8,16)]
    perm=lookup[tabs[0][sid&255]^tabs[1][sid>>8&255]^tabs[2][sid>>16]]
    assert min(perm)>=0
    j=np.argmax(S[perm]!=0,axis=1)
    s=np.einsum("ij,ij->i",S,r[j])
    assert np.all(abs(s)==8*abs(S[perm,j]))
    perm=perm+nn*(s!=8*S[perm,j])
    pe=np.arange(2*nn,2*nn+b)
    if b:
        u=extra@r.T
        assert np.all(np.all(u==8*extra,axis=1)|np.all(u==-8*extra,axis=1))
        pe=pe+b*np.all(u==-8*extra,axis=1)
    pp=np.r_[perm,neg[perm],pe,neg[pe]].astype(np.int32)
    powers=[np.arange(n,dtype=np.int32)]
    hp=np.zeros(n,dtype=np.uint64)
    hm=hp.copy()
    for k in range(o+1):
        z=np.einsum("ij,ij->i",W,W[powers[-1]],dtype=np.int16)
        hp=hp*1000003+(z+50).astype(np.uint64)
        hm=hm*1000003+(z*(-1)**k+50).astype(np.uint64)
        powers.append(pp[powers[-1]])
    assert np.array_equal(powers[o],powers[0]) or np.array_equal(powers[o],neg)
    y=hp.copy()
    def counts(x):
        _,ix,cs=np.unique(x,return_inverse=True,return_counts=True)
        return cs[ix]
    raw=counts(y)
    wf=W.astype(np.float32)
    dom=[]
    levels=[]
    gramrows=[]
    while len(dom)<24:
        if dom:
            ort=np.linalg.qr(W[dom].astype(float).T,mode="complete")[0][:,len(dom):]
            probe=ort@np.random.default_rng(len(dom)).normal(size=ort.shape[1])
            outside=abs(wf@probe.astype(np.float32))>1.e-4
        else: outside=np.ones(n,dtype=bool)
        ct=counts(y)
        score=ct.astype(np.int64)*(n+1)+raw
        candidates=np.flatnonzero(outside)
        v0=int(candidates[np.argmin(score[candidates])])
        prefix=len(dom)
        ks=[]
        for k in range(o):
            i=int(powers[k][v0])
            if np.linalg.matrix_rank(W[dom+[i]].astype(float))>len(dom):
                dom.append(i)
                ks.append(k)
                dots=W@W[i]
                y=y*np.uint64(1000033)+(dots.astype(np.int16)+50).astype(np.uint64)
            if len(dom)==24: break
        assert ks and ks[0]==0
        pools=[np.flatnonzero(h==hp[v0]).astype(np.int32) for h in (hp,hm)]
        levels.append((v0,prefix,ks,pools))
        gramrows.append((W[dom[:prefix]]@W[v0]).tolist() if prefix else [])
    dc=(W[dom]@iv.T)//8
    invD=Matrix(dc.tolist()).inv()
    den=math.lcm(*(int(x.q) for x in invD))
    adj=np.array(den*invD,dtype=np.int64)
    assert np.array_equal(adj@dc,den*E)
    gram=W[dom]@W[dom].T
    def pool_at(z,img,anti):
        v0,n0,ks,pools=levels[z]
        pool=pools[anti]
        ds=gramrows[z]
        for j in range(n0-1,-1,-1):
            if not len(pool): break
            pool=pool[(W[pool]@W[img[j]])==ds[j]]
        return pool
    def extend(z,img,w,anti):
        return img+[int(neg[powers[k][w]] if anti and k%2 else powers[k][w]) for k in levels[z][2]]
    def good(img,anti):
        wi=W[img]
        if not np.array_equal(wi@wi.T,gram): return False
        sj=adj@((wi@iv.T)//8)
        if np.any(sj%den): return False
        sj//=den
        return np.array_equal(m.T@sj,(-1 if anti else 1)*(sj@m.T))
    stop=time.monotonic()+budget
    def possible(z,img,anti):
        if time.monotonic()>stop: raise TimeoutError
        if z==len(levels): return good(img,anti)
        for w in pool_at(z,img,anti):
            if possible(z+1,extend(z,img,w,anti),anti): return True
        return False

    pools0=[pool_at(z,dom[:lev[1]],0) for z,lev in enumerate(levels)]
    caps=list(map(len,pools0))
    exact=True
    for z in reversed(range(len(levels))):
        v0,n0,ks,_=levels[z]
        for w in pools0[z]:
            if w==v0: continue
            try:
                if not possible(z+1,extend(z,dom[:n0],w,0),0): caps[z]-=1
            except TimeoutError:
                exact=False
                break
        if not exact: break
    up=math.prod(caps)
    anti=False
    if not any(tr[::2]):
        try: anti=possible(0,[],1)
        except TimeoutError: anti=True; exact=False
    # Upstairs are both lifts of each projective isometry. The anticommuting
    # transporter, if nonempty, has the same size as the commuting group.
    return F(up*(1+int(anti)),2),exact,caps

p2=F(836232266842163,2824576634880000)
p3=F(61146745375783,256779694080000)
r2=F(31346,91125)
r3=F(101201,273375)
classes=[]
items=sorted(reps.items(),key=lambda item:-item[0][2])
for ii,(key,m) in enumerate(items):
    left=281-(time.monotonic()-start)
    if left<5: break
    up,exact,caps=centralizer(m,key,max(.2,min(22,left/(len(items)-ii)-1.8)))
    w=1/up
    classes.append((key,w))
    print("fixed2,fixed3,order",key[:3],"centralizer",up,
          "exact" if exact else "upper bound","chain",caps,flush=True)
l2=sum(a*w for (a,b,o,t),w in classes)
l3=sum(b*w for (a,b,o,t),w in classes)
assert l2<=r2 and l3<=r3
print("unaccounted first moments",r2-l2,r3-l3,flush=True)
for j,pos,inc,cert in ((0,p2,r2,l2),(1,p3,r3,l3)):
    pos+=sum(w for key,w in classes if key[j])
    hi=1-pos
    lo=hi-(inc-cert)
    print("type",j+2,"delta interval",lo,hi,"D interval",lo*N,hi*N,
          "margin interval",(325*lo-89)*N,(325*hi-89)*N)
print("type 4 exact D and margin",2340281638782500864,390549396821953740800)
```
