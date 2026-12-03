```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[k] = "1"

import math, random, time
from itertools import combinations
from fractions import Fraction
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

start = time.monotonic()
rng = random.Random(22401)
I = np.eye(24, dtype=np.int64)
G = 4157776806543360000
target = Fraction(89,325)
poly = sum(1 << i for i in [0,1,5,6,7,9,11])
gen = [poly << i for i in range(12)]
gen = [w | ((w.bit_count() & 1) << 23) for w in gen]
C = [0]
for w in gen:
    C += [v ^ w for v in C]
def bits(w):
    return [i for i in range(24) if w >> i & 1]
def row(w):
    return [(w >> i) & 1 for i in range(24)]
octads = [w for w in C if w.bit_count()==8]
sextet = [15]+[w ^ 15 for w in octads if w & 15 == 15]
X = -2*I
for k,w in enumerate(sextet):
    ii=bits(w)
    X[np.ix_(ii,ii)] += 1
    if not k:
        X[ii] *= -1
X *= 4
v=np.ones(24,dtype=np.int64)
v[0]=-3
rows=[8*I[-1], *[4*(I[i]-I[-1]) for i in range(23)],
      *[2*np.array(row(w)) for w in gen], v]
B=hermite_normal_form(Matrix(np.array(rows)).T).T
J=B.inv()*8
B,J=[np.array(m.tolist(),dtype=np.int64) for m in (B,J)]
inv=[23 if x==0 else (-pow(x,-1,23))%23 for x in range(23)]+[0]
signs=1-2*np.array([row(w) for w in C],dtype=np.int16)
V=[]
for i,j in combinations(range(24),2):
    V.extend([4*(I[i]+I[j]),4*(I[i]-I[j])])
for w in octads:
    ii=bits(w)
    for m in range(128):
        if not m.bit_count()%2:
            t=np.zeros(24,dtype=np.int16)
            t[ii]=[2]+[2-4*((m>>j)&1) for j in range(7)]
            V.append(t)
Vs=[np.array(V,dtype=np.int16)]
for i in range(24):
    t=signs[signs[:,0]==1].copy()
    t[:,i]*=-3
    Vs.append(t)
V=np.concatenate(Vs)
del Vs
VF=V.astype(np.float32)
weights=1 << np.arange(24,dtype=np.int64)
def codes(T):
    return ((T&1)@weights).tolist()
R=V@J
assert not np.any(R%8)
short=set(codes(R//8))
del R
assert len(short)==len(V)==98280

def fixed(A):
    T=B@A@J
    assert not np.any(T%64)
    piv,ker={},[]
    for i,w in enumerate(codes(T//64-I)):
        u=1<<i
        while w:
            j=w.bit_length()-1
            if j not in piv:
                piv[j]=(w,u)
                break
            a,b=piv[j]
            w,u=w^a,u^b
        else:
            ker.append(u)
    E=[0]
    for v in ker:
        E += [x^v for x in E]
    a=sum(x in short for x in E)
    b=0
    for ofs in range(0,len(E),8192):
        Z=(((np.array(E[ofs:ofs+8192])[:,None]&weights)!=0).astype(np.int64))@B
        norms=(Z*Z).sum(axis=1)
        assert not np.any(norms%16)
        b+=int(((norms//16)&1).sum())
    return a,b,len(E)-1-a-b

def random_A():
    A=8*I.copy()
    for _ in range(11):
        p=list(range(24))
        for _ in range(3):
            s=rng.randrange(23)
            p=[inv[(x+s)%23] if x<23 else inv[23] for x in p]
        A=(A[:,p]*signs[rng.randrange(4096)])@X//8
    return A

def powers(A):
    P=[8*I]
    for n in range(1,125):
        M=P[-1]@A//8
        if abs(int(M.trace()))==192:
            assert np.array_equal(M,(int(M.trace())//192)*8*I)
            return n,(P if M[0,0]>0 else P+[-T for T in P])
        P.append(M)
    raise ValueError("projective order")

def keys(U,ts):
    k=np.zeros(len(U),dtype=np.int64)
    for T in ts:
        # Products and sums are small integers, exact even in float32.
        y=((U@T.astype(np.float32))*U).sum(axis=1)/8
        k=k*65+y.astype(np.int64)+32
    return k

class Budget(Exception):
    pass

def rational_class(n,P):
    m=len(P)
    def power(j):
        return P[j%m]
    L=min(7,n//2+1)
    sig=keys(VF,[power(j) for j in range(1,L+1)])
    order=np.argsort(sig,kind="stable")
    sk=sig[order]
    first=np.r_[0,np.flatnonzero(sk[1:]!=sk[:-1])+1]
    ends=np.r_[first[1:],len(V)]
    bucket={int(sk[a]):(a,b) for a,b in zip(first,ends)}
    pool=np.unique(np.r_[order[first[np.argsort(ends-first)[:300]]],
                         np.arange(552),np.arange(0,len(V),79)])
    Q=V[pool].astype(np.int64)
    QF=Q.astype(np.float32)
    trace=[int(a.trace()) for a in P]
    def maps(r,e,all_maps):
        if any(e**(j%2)*trace[(r*j)%m]!=trace[j%m] for j in range(1,m+1)):
            return 0
        src=[e**(j%2)*power(r*j) for j in range(24)]
        val=keys(QF,src[1:L+1])
        if any(int(s) not in bucket for s in val):
            return 0
        counts=[bucket[int(s)][1]-bucket[int(s)][0] for s in val]
        piv,anchors,S={},[],[]
        for ix in np.argsort(counts,kind="stable"):
            x=Q[ix]
            js=[]
            for j,M in enumerate(src):
                w=x@M//8
                u=w%101
                for c in sorted(piv):
                    if u[c]:
                        u=(u-int(u[c])*piv[c])%101
                nz=np.flatnonzero(u)
                if len(nz):
                    c=nz[0]
                    piv[c]=u*pow(int(u[c]),-1,101)%101
                    S.append(w)
                    js.append(j)
            if js:
                a,b=bucket[int(val[ix])]
                anchors.append((x,js,V[order[a:b]].astype(np.int64)))
            if len(S)==24:
                break
        assert len(S)==24
        S=np.array(S)
        Z=np.concatenate([S%101,I],axis=1)
        for i in range(24):
            k=i+np.flatnonzero(Z[i:,i])[0]
            Z[[i,k]]=Z[[k,i]]
            Z[i]=Z[i]*pow(int(Z[i,i]),-1,101)%101
            t=Z[:,i].copy()
            t[i]=0
            Z=(Z-t[:,None]*Z[i])%101
        Si=Z[:,24:]
        seen=0
        def walk(i,Y):
            nonlocal seen
            if i==len(anchors):
                A=(8*Si@Y+50)%101-50
                if np.any(abs(A)>8) or not np.array_equal(S@A,8*Y):
                    return 0
                return int(np.array_equal(A@A.T,64*I) and
                           not np.any((B@A@J)%64) and
                           np.array_equal(src[1]@A,A@power(1)))
            x,js,U=anchors[i]
            used=len(Y)
            if i:
                U=np.concatenate([U,-U])
                U=U[np.all(U@Y.T==x@S[:used].T,axis=1)]
            total=0
            for w in U:
                seen+=1
                if seen>5000 or time.monotonic()-start>269:
                    raise Budget
                W=np.array([w@power(j)//8 for j in js])
                T=S[used:used+len(W)]
                if not np.array_equal(W@W.T,T@T.T):
                    continue
                if i and not np.array_equal(W@Y.T,T@S[:used].T):
                    continue
                total+=walk(i+1,np.concatenate([Y,W]))
                if total and not all_maps:
                    return 1
            return total
        return walk(0,np.empty((0,24),dtype=np.int64))
    c=maps(1,1,True)
    assert c>0
    if maps(1,-1,False):
        c*=2
    units={r for r in range(1,n) if math.gcd(r,n)==1}
    aut={1}
    bad=set()
    for r in sorted(units):
        if r in aut or r in bad:
            continue
        if any(maps(r,e,False) for e in (1,-1)):
            old=set(aut)
            while True:
                more={r*x%n for x in old}
                if more<=aut:
                    break
                aut.update(more)
                old=more
            bad={b*x%n for b in bad for x in aut}
        else:
            bad.update(r*x%n for x in aut)
    assert not bad&aut and aut|bad==units
    assert G%c==0 and c%n==0 and len(units)%len(aut)==0
    return c,len(units)//len(aut)

zeros=[[] for _ in range(3)]
tot=[Fraction() for _ in zeros]
done=set()
for it in range(1800):
    if time.monotonic()-start>257:
        break
    A=random_A()
    n,P=powers(A)
    if n<9:
        continue
    traces=tuple(int(P[j%len(P)].trace())//8 for j in range(1,n+1))
    alt=tuple((-1)**j*t for j,t in enumerate(traces,1))
    fingerprint=(n,min(traces,alt))
    if fingerprint in done:
        continue
    done.add(fingerprint)
    f=fixed(A)
    if all(f):
        continue
    try:
        c,u=rational_class(n,P)
    except Budget:
        print("budget skip",it,n,f,flush=True)
        continue
    mass=Fraction(u,c)
    for i in range(3):
        if not f[i]:
            zeros[i].append(it)
            tot[i]+=mass
    print("word",it,"order",n,"fixed",f,"centralizer",c,
          "ordinary classes",u,"mass",mass,"totals",*tot,flush=True)
    if min(tot)>=target:
        break
for i in range(3):
    print("action",i,"zero words",zeros[i],"certified mass",tot[i],
          "margin",tot[i]-target)
print("elapsed",round(time.monotonic()-start,1))
```
