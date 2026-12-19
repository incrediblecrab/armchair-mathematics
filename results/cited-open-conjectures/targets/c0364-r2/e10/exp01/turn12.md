```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import gcd
import numpy as np
from pysat.solvers import Solver

# Audit the link between the nominal strata and actual fiber dimension.
# Lower bounds come from explicit balanced webs, not the block-cost formula.
start=monotonic()
P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    S=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
ALL=(1<<84)-1
ei={frozenset(e):k for k,e in enumerate(edges)}
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def mod2rank(rows):
    piv={}
    for v in rows:
        while v:
            k=v.bit_length()
            if k not in piv:
                piv[k]=v
                break
            v^=piv[k]
    return len(piv)

star=[]
eqs=[]
base=[]
for k in inside:
    i,j=P[k]
    sp=[ei[frozenset((k,ix[i+x,j+y]))] for x,y in dirs]
    masks=[]
    for a in range(64):
        v=np.array([(a>>i)&1 for i in range(6)])
        if np.any(v@np.array(dirs)):
            base.append([-(e+1) if b else e+1 for b,e in zip(v,sp)])
        else: masks.append(sum(1<<e for b,e in zip(v,sp) if b))
    star.append((sum(1<<e for e in sp),masks))
    for j in range(2):
        z=np.zeros(84,dtype=np.int64)
        z[sp]=np.array(dirs)[:,j]
        eqs.append(z)
E=np.array(eqs)
assert not np.any(E@R)
assert mod2rank([pack(v%2!=0) for v in E])==42
r2=[pack(v!=0) for v in R]
assert mod2rank(r2)==42
# Thus every balanced vector is R*h over Q, since im R = ker E.

walls=[sum(1<<l for l,e in enumerate(edges) if ix[rot((j,0),s)] in e)
       for s in range(3) for j in range(1,8)]
for j,w in enumerate(walls):
    f=85+j
    a,b=[i+1 for i in bits(w)]
    base.extend(([-f,a,b],[-a,f],[-b,f]))
absent=[[sum(w for j,w in enumerate(walls[7*s:7*s+7]) if not m>>j&1) for m in range(128)]
        for s in range(3)]
@lru_cache(maxsize=8192)
def upper(m):
    u=ALL&~(absent[0][m&127]|absent[1][(m>>7)&127]|absent[2][m>>14])
    while True:
        orig=u
        for st,ms in star:
            v=u&st
            if v and v!=st:
                t=0
                for c in ms:
                    if c&v==c: t|=c
                u&=~(v^t)
        if orig==u: return u

# Exact characteristic-zero rank. Pack a whole integer row in one big int.
# The tracked infinity-norm bound proves that decoding each pivot is exact.
W=128
MOD=1<<W
def rowpack(r):
    return sum(int(x)<<(W*j) for j,x in enumerate(r) if x)
drows=list(map(rowpack,D))
@lru_cache(maxsize=100000)
def fiber_dim(u):
    piv={}
    for i in bits(ALL^u):
        v=drows[i]
        h=1
        while v:
            j=((v&-v).bit_length()-1)//W
            x=(v>>(W*j))&(MOD-1)
            if x>=MOD//2: x-=MOD
            assert 0<abs(x)<=h<MOD//2
            if j not in piv:
                piv[j]=(v,x,h)
                break
            p,b,l=piv[j]
            g=gcd(x,b)
            c,d=b//g,x//g
            v=c*v-d*p
            h=abs(c)*h+abs(d)*l
            if h>=MOD//2:
                import sympy as sy
                return 21-sy.Matrix(D[list(bits(ALL^u))].tolist()).rank()
    return 21-len(piv)

# For each low-support boundary record all attainable binary web edges.
# Union of web supports is realized by their sum. Top few support sizes
# are only a library; absence of a library witness is never infeasibility.
N=1<<21
low=np.zeros(N,dtype=np.uint64)
high=np.zeros(N,dtype=np.uint32)
hm=(1<<64)-1
loose={}
sol=None
calls=models=0
for k in range(1,7):
    nmask=equal=0
    for js in combinations(range(21),k):
        if monotonic()-start>88: break
        m=sum(1<<j for j in js)
        known=0
        for j in js: known|=loose.get(m^(1<<j),0)
        u=upper(m)
        assert not known&~u
        if known!=u:
            if sol is None or calls%256==0:
                if sol is not None: sol.delete()
                sol=Solver(name="g4",bootstrap_with=base)
                tag=105
                sol.set_phases(list(range(1,85)))
            calls+=1
            ass=[-(85+j) for j in range(21) if not m>>j&1]
            while known!=u:
                tag+=1
                sol.add_clause([-tag]+[i+1 for i in bits(u&~known)])
                ok=sol.solve(assumptions=ass+[tag])
                if ok:
                    md=sol.get_model()
                    v=np.array(md[:84])>0
                    z=pack(v)
                    assert not z&~u and z&~known and not np.any(E@v.astype(int))
                    known|=z
                    models+=1
                sol.add_clause([-tag])
                if not ok: break
        if known: loose[m]=known
        low[m]=known&hm
        high[m]=known>>64
        equal+=int(known==u)
        nmask+=1
    print("binary web seeds:",k,nmask,"matched support upper bound:",equal,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>88: break
if sol is not None: sol.delete()
for j in range(21):
    t=1<<j
    for ar in (low,high):
        b=ar.reshape(-1,2*t)
        b[:,t:]|=b[:,:t]
print("Exact web witnesses",models,"nontrivial seed queries",calls,flush=True)

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def cat(q): return q[0]|q[1]<<7|q[2]<<14
stats=Counter()
samples={}
unseen=Counter()
pats=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
# Prioritize checking that no other nominal stratum can hide a low-dimensional
# exception. For actual Horn-strict boundaries b one may subtract epsilon*b0
# for any realizable same-wall b0, so its support gives a lower dimension bound.
pats.sort(key=lambda p:(-(21-sum(C[m] for m in p)),p))
for no,p in enumerate(pats):
    if monotonic()-start>264: break
    d=21-sum(C[m] for m in p)
    lb=0
    ub=21
    invalid=False
    gaps=sum(m.bit_count() for m in p)
    for q in ([p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]):
        m=cat(q)
        l=int(low[m])|(int(high[m])<<64)
        h=upper(m)
        assert not l&~h
        a=fiber_dim(h)
        proj=42-mod2rank(r2[i] for i in bits(ALL^h))-a
        if proj<gaps:
            invalid=True
            break
        ub=min(ub,a)
        lb=max(lb,fiber_dim(l))
        if lb==d==ub: break
    if invalid: typ="strict impossible (projection)"
    elif lb==ub: typ="exact nominal" if lb==d else "exact different"
    elif lb>=7: typ="at least seven"
    else: typ="residual interval"
    stats[d,typ]+=1
    if typ in ("exact different","residual interval"):
        unseen[d,lb,ub]+=1
        samples.setdefault((d,lb,ub),p)
print("Audited",sum(stats.values()),"/",len(pats),"last",p,"seconds",round(monotonic()-start,1),flush=True)
for d in sorted({d for d,t in stats},reverse=True):
    print(d,{t:v for (e,t),v in stats.items() if d==e})
print("Low-dimension ambiguities (nominal,lower,upper), count and example:",
      [(k,v,samples[k]) for k,v in sorted(unseen.items()) if k[1]<=6][:100])
```
