```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import random, signal, time
from fractions import Fraction as F
from itertools import combinations
from math import lcm
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

start = time.monotonic()
N = 4157776806543360000
I = tuple(range(24))
E = np.eye(24, dtype=np.int32)
ALL = (1 << 24) - 1

def perm(*cycles):
    p = list(I)
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return tuple(p)

gens = [perm(tuple(range(1,24))),
        perm((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)),
        perm((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),(7,20),(8,14),(9,21),(11,17),(13,22),(15,19))]
def bits(x):
    return np.array([x >> i & 1 for i in I], dtype=np.int32)
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = sum(1 << j for j in exps)
    cb = [(poly << j) | (1 << 23) for j in range(12)]
    code = [0]
    for v in cb:
        code += [x ^ v for x in code]
    cs = set(code)
    if all(sum(1 << p[i] for i in I if x >> i & 1) in cs for x in cb for p in gens):
        break
else:
    raise ValueError("Golay code mismatch")
octads = [x for x in code if x.bit_count() == 8]
T = [15] + [x^15 for x in octads if x&15 == 15]
assert len(T)==6 and sum(T)==ALL
X = 2*E.copy()
for t in T:
    ix = np.flatnonzero(bits(t))
    X[np.ix_(ix,ix)] -= 1
X[:4] *= -1
u = np.ones(24,dtype=np.int32); u[0]=-3
dd=4*E.copy(); dd[-1,:-1]=-4; dd[-1,-1]=8
bm=hermite_normal_form(Matrix(np.column_stack([dd]+[2*bits(x) for x in cb]+[u])))
B=np.array(bm,dtype=np.int32); J=np.array(8*bm.inv(),dtype=np.int32)
assert np.array_equal(J@B,8*E) and not np.any((J@X@B)%16)
assert np.array_equal(X.T@X,4*E)
V=np.zeros((98280,24),dtype=np.int32); k=0
for i,j in combinations(I,2):
    for e in (-4,4):
        V[k,i]=4; V[k,j]=e; k+=1
for x in octads:
    ids=np.flatnonzero(bits(x))
    for t in range(0,256,2):
        if t.bit_count()%2==0:
            V[k,ids]=[-2 if t>>j&1 else 2 for j in range(8)]; k+=1
signs=np.array([1-2*bits(s) for s in sorted({min(x,x^ALL) for x in code})])
for e in signs:
    V[k:k+24]=e
    for j in I: V[k+j,j]=-3*e[j]
    k+=24
assert k==len(V)
W=np.concatenate((V,-V))
WC=(W@J.T)//8
assert np.array_equal(WC@B.T,W)
rng=np.random.default_rng(20261202)
wh=rng.integers(10**9,10**12,24,dtype=np.int64)
whash=W@wh; sort=np.argsort(whash); shash=whash[sort]
assert np.all(shash[1:]>shash[:-1])
def indices(rows):
    ix=sort[np.searchsorted(shash,rows@wh)]
    assert np.array_equal(W[ix],rows)
    return ix.astype(np.int32)

# Recreate representatives in this process rather than depending on files.
# Signatures serve only to find elements, not as a classification theorem.
targets = {
 (24,(1,1,-2,5,1,4,1,-3)):(1,2),
 (12,(1,5,4,-3,1,8,1,-3)):(7,8),
 (6,(5,-3,8,-3,5,24,5,-3)):(27,36),
 (3,(3,-3,-24,-3,3,24,3,-3)):(27,36),
 (15,(2,2,-1,2,-3,-1,2,2)):(2,1),
 (5,(1,-1,1,-1,-24,-1,1,-1)):(5,10),
 (30,(0,2,3,2,5,-1,0,2)):(2,1),
 (10,(3,-1,3,-1,8,-1,3,-1)):(5,10),
 (18,(2,0,-1,0,2,-3,2,0)):(0,3),
 (9,(0,0,3,0,0,-3,0,0)):(0,3),
 (6,(1,-3,-8,-3,1,24,1,-3)):(3,12),
 (12,(1,1,-8,-3,1,-8,1,-3)):(3,0),
 (9,(3,3,-3,3,3,-3,3,3)):(9,6),
 (18,(1,3,1,3,1,-3,1,3)):(3,0),
 (20,(1,3,1,-1,-4,3,1,-1)):(1,2),
 (12,(3,1,0,-3,3,-8,3,-3)):(3,0)}
rr=random.Random(46771); p=I; R=8*E.copy(); reps={}
for it in range(16000):
    for _ in range(9):
        q=rr.choice(gens); p=tuple(p[i] for i in q)
    R=(X@(R[list(p)]*signs[rr.randrange(2048),:,None]))//2
    P=[8*E]; traces=[24]
    while True:
        S=P[-1]@R//8; tr=int(np.trace(S))//8
        if abs(tr)==24: break
        P.append(S); traces.append(tr)
    n=len(P)
    if tr<0: traces += [-x for x in traces]
    for a in range(1,n):
        if n%a: continue
        tt=tuple(traces[(j*a)%len(traces)] for j in range(1,9))
        neg=tuple((-x if j%2==0 else x) for j,x in enumerate(tt))
        key=(n//a,max(tt,neg))
        if key in targets and key not in reps:
            reps[key]=(P[a] if tt>=neg else -P[a]).copy()
    if len(reps)==len(targets): break
assert reps.keys()==targets.keys()
print("Rebuilt all",len(reps),"non-frame witnesses in",it+1,"walk steps",flush=True)

gram=B.T@B//8
def verify_fix(R,per):
    m=J@R@B
    assert not np.any(m%64)
    A=m//64-E
    piv={}; ker=[0]
    for j in I:
        x=sum(1<<i for i in I if A[i,j]&1); t=1<<j
        while x and x.bit_length() in piv:
            y,s=piv[x.bit_length()]; x^=y; t^=s
        if x: piv[x.bit_length()]=(x,t)
        else: ker += [t^s for s in ker]
    f3=sum(int((v@gram@v)//2)%2 for v in map(bits,ker))
    ids=np.arange(len(V))
    f2=int(np.sum(per[:len(V)]%len(V)==ids))
    assert f2+f3==len(ker)-1
    return f2,f3

def addrow(piv,row):
    u=row.astype(np.int64)%1009
    for j in sorted(piv):
        if u[j]: u=(u-u[j]*piv[j])%1009
    nz=np.flatnonzero(u)
    if not len(nz): return False
    j=int(nz[0]); piv[j]=u*pow(int(u[j]),-1,1009)%1009
    return True

def numden(M):
    den=lcm(*(int(x.q) for x in M))
    return np.array(M*den,dtype=np.int64),den

def centralizer(key):
    R=reps[key]; n=key[0]
    wr=W@R.T; assert not np.any(wr%8)
    per=indices(wr//8)
    assert verify_fix(R,per)==targets[key]
    # The odd traces exclude conjugacy of R with -R, so divide the
    # Co0 centralizer order by exactly two at the end.
    assert any(key[1][j] for j in range(0,8,2))
    ids=np.arange(len(W),dtype=np.int32)
    orbit=[ids]
    for j in range(1,n): orbit.append(per[orbit[-1]])
    orbit=np.array(orbit)
    signature=np.zeros(len(W),dtype=np.int64)
    for j in range(1,n//2+1):
        signature+=int(rng.integers(10**8,10**11))*np.einsum("ij,ij->i",W,W[orbit[j]]).astype(np.int64)
    _,label=np.unique(signature,return_inverse=True)
    label=label.ravel(); piv={}; src=[]; levels=[]
    while len(src)<24:
        z=rng.integers(1,1009,24)
        for j in sorted(piv,reverse=True):
            z[j]=0; z[j]=-int(piv[j]@z)%1009
        outside=W@z.astype(np.int32)%1009!=0
        if not np.any(outside): continue
        abc=rng.integers(-30000,30001,len(src),dtype=np.int32)
        pr=W@(W[src].T@abc) if src else np.zeros(len(W),dtype=np.int32)
        _,inv,mult=np.unique(pr.astype(np.int64)*(1+int(label.max()))+label,
                             return_inverse=True,return_counts=True)
        counts=mult[inv.ravel()]
        options=np.flatnonzero(outside & (counts==counts[outside].min()))
        best=None
        for i in rng.choice(options,min(len(options),12),replace=False):
            pp=piv.copy(); js=[]
            for j,y in enumerate(orbit[:,i]):
                if addrow(pp,W[y]): js.append(j)
            if best is None or len(js)>len(best[1]): best=(int(i),js,pp)
        i,js,piv=best
        pool=np.flatnonzero(label==label[i]).astype(np.int32)
        levels.append(dict(i=i,js=js,pool=pool,w=W[pool],abc=abc,value=int(pr[i]),k=len(src),
                           num=int(counts[i])))
        src.extend(orbit[js,i].tolist())
        hn,hd=numden(hermite_normal_form(Matrix(WC[src])).inv())
        levels[-1]["hn"],levels[-1]["hd"]=hn,hd
    src=np.array(src,dtype=np.int32)
    srcgram=W[src]@W[src].T
    M,den=numden(8*Matrix(W[src]).inv())
    def candidates(t,Y):
        s=levels[t]
        if len(Y)==0: return s["pool"]
        return s["pool"][(s["w"]@(W[Y].T@s["abc"]))==s["value"]]
    def extend(t,Y,y):
        s=levels[t]; more=orbit[s["js"],y]
        new=np.concatenate((Y,more)); k=len(Y); r=len(new)
        if not np.array_equal(W[more]@W[new].T,srcgram[k:r,:r]):
            return None
        if s["hd"]!=1 and np.any(s["hn"]@WC[new]%s["hd"]): return None
        return new
    def witness(t,Y):
        if t==len(levels):
            a=M@W[Y]
            if np.any(a%den): return None
            a//=den
            if (np.array_equal(a@a.T,64*E) and np.array_equal(a@R.T,R.T@a)
                    and not np.any((J@a.T@B)%64)):
                return a.astype(np.int32)
            return None
        cand=candidates(t,Y)
        if len(cand)!=levels[t]["num"]: return None
        for y in cand:
            yy=extend(t,Y,y)
            if yy is not None:
                a=witness(t+1,yy)
                if a is not None: return a
        return None
    size=1; generators=[]
    for t in reversed(range(len(levels))):
        s=levels[t]; Y=src[:s["k"]]; cand=candidates(t,Y)
        assert len(cand)==s["num"]
        base=int(np.searchsorted(cand,s["i"]))
        assert cand[base]==s["i"]
        parent=list(range(len(cand)))
        def find(a):
            while parent[a]!=a:
                parent[a]=parent[parent[a]]; a=parent[a]
            return a
        def join_by(a):
            v=W[cand]@a
            assert not np.any(v%8)
            im=indices(v//8)
            q=np.searchsorted(cand,im)
            assert np.array_equal(cand[q],im)
            for x,y in enumerate(q):
                u,v=find(x),find(int(y))
                if u!=v: parent[v]=u
        if len(cand)>1:
            for a in generators: join_by(a)
            for a in (R.T,-R.T,-8*E):
                if np.array_equal(W[Y]@a,8*W[Y]): join_by(a)
        rejected=[]
        for j,y in enumerate(cand):
            if find(j)==find(base) or any(find(j)==find(h) for h in rejected): continue
            yy=extend(t,Y,y)
            a=None if yy is None else witness(t+1,yy)
            if a is None:
                rejected.append(j)
            else:
                generators.append(a); join_by(a)
                assert find(j)==find(base)
        size*=sum(find(j)==find(base) for j in range(len(cand)))
    assert size%2==0 and N%(size//2)==0
    return size//2

frame=F(3425491031,7836294375)
old=[(F(6205636181,28466380800),F(1016721002364877,2824576634880000)),
     (F(714054209,2587852800),F(100575383745497,256779694080000))]
stats={}
def report():
    for k,(direct,excess) in enumerate(old):
        fixed_frame=frame-direct+F(1,13)
        fixed=fixed_frame+sum(F(1,c) for key,c in stats.items() if targets[key][k])
        moment=excess+fixed_frame+sum(F(targets[key][k],c) for key,c in stats.items())
        residual=1-moment
        assert residual>=0,(k,residual)
        print("type",k+2,"residual first moment",residual,
              "D interval",(N*(1-fixed-residual),N*(1-fixed)),flush=True)
        if residual==0:
            d=N*(1-fixed)
            print("EXACT type",k+2,"D",d,"delta",d/N,"margin",325*d-89*N,flush=True)
def timeout(*args): raise TimeoutError
signal.signal(signal.SIGALRM,timeout)
for budget in (12,35,100):
    for key in sorted(targets,reverse=True):
        if key in stats: continue
        remain=280-(time.monotonic()-start)
        if remain<2: break
        signal.setitimer(signal.ITIMER_REAL,min(remain,budget))
        try:
            c=centralizer(key)
        except TimeoutError:
            print("Timed out",key[0],key[1][:3],"budget",budget,flush=True)
            continue
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
        stats[key]=c
        print("order/traces",key,"fix",targets[key],"centralizer",c,flush=True)
    report()
    if len(stats)==len(targets) or time.monotonic()-start>278: break
print("Witnesses without exact centralizer:",sorted(targets.keys()-stats.keys()),flush=True)
```
