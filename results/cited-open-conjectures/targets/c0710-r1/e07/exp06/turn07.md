```python
from itertools import combinations
from functools import lru_cache, reduce
from math import gcd, prod, lcm
from collections import Counter
from time import monotonic
from hashlib import sha256
import numpy as np
from sympy import factorint, primerange
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Close extensions in the remaining n == +/-1 mod M classes. At each prime
# below, every such slope is 0 mod p. This persists after translating,
# reflecting or dilating an index pattern: t' = h*t/(1+b*t).
start = monotonic()
M = lcm(*range(1,161))
def ordP(p):
    x,y = 24%p,168%p
    a,b = x,y
    for n in range(1,2*p+5):
        if a==x and (b+y)%p==0: return n+1
        s = ((3*a*a+58*a-96)*pow(2*b,-1,p) if a==x
             else (y-b)*pow(x-a,-1,p))%p
        z = (s*s-29-a-x)%p
        a,b = z,(s*(a-z)-b)%p
    raise AssertionError
ps = [int(p) for p in primerange(11,74) if M%ordP(int(p))==0]
print("disk primes and orders:", [(p,ordP(p)) for p in ps], flush=True)

def canonical(S):
    S = sorted(S)
    d = gcd(*(a-S[0] for a in S[1:]))
    A = tuple((a-S[0])//d for a in S)
    return min(A,tuple(A[-1]-a for a in A[::-1]))

# Split 2-descent, valid for either three or five finite branch points.
@lru_cache(None)
def fac(n): return tuple((int(p),int(k)) for p,k in factorint(n).items())
def red(a,B):
    for k in sorted(B,reverse=True):
        if a>>k&1: a ^= B[k]
    return a
def put(a,B):
    a=red(a,B)
    if a: B[a.bit_length()-1]=a
def val(a,p):
    k=0
    while a%p==0:
        k+=1
        a//=p
    return k,a
@lru_cache(None)
def residues(p): return {a*a%p for a in range(p)}
def loc(a,p):
    if not p: return int(a<0)
    k,u=val(a,p)
    if p==2: return (k&1)|((u%4==3)<<1)|((u%8 in (3,5))<<2)
    return (k&1)|((u%p not in residues(p))<<1)
def branch(e,x):
    return [x-a if x!=a else prod(x-z for z in e if z!=x) for a in e]
@lru_cache(None)
def rank_bound(S):
    V=S[1:]
    c=prod(V)
    E=sorted(-c//v for v in V)
    d=gcd(*(a-E[0] for a in E[1:]))
    h=prod(p**(j//2) for p,j in fac(d))
    e=tuple((a-E[0])//(h*h) for a in E)
    dif=[b-a for a,b in combinations(e,2)]
    bad=sorted({2}|{p for v in dif for p,j in fac(v)})
    G=[-1]+bad
    g=len(V)//2
    cols=[0]*(2*g*len(G))
    shift=0
    for p in [0]+bad:
        w=1 if not p else 3 if p==2 else 2
        B={}
        def sample(z):
            v=[loc(q,p) for q in z]
            if reduce(int.__xor__,v)==0:
                put(sum(q<<(w*j) for j,q in enumerate(v[:-1])),B)
        for a in e: sample(branch(e,a))
        if p==2:
            for a in (1,3,5,7): sample([a-4*b for b in e])
        if p and len(B)<g*w:
            for k in range(max(val(v,p)[0] for v in dif)+5):
                if len(B)==g*w: break
                for a in e:
                    for j in range(1,8 if p==2 else p):
                        if j%p: sample(branch(e,a+j*p**k))
                    if len(B)==g*w: break
        assert len(B)<=g*w
        if len(B)!=g*w: continue  # Omit, never strengthen, an incomplete image.
        for i in range(2*g):
            for j,a in enumerate(G):
                cols[i*len(G)+j] |= red(loc(a,p)<<(w*i),B)<<shift
        shift+=2*g*w
    B={}
    for v in cols: put(v,B)
    return len(cols)-len(B)-2*g

@lru_cache(None)
def field(p):
    L=np.array([0 if not x else 1 if x in residues(p) else -1 for x in range(p)],
               dtype=np.int64)
    d=next(x for x in range(2,p) if x not in residues(p))
    a=np.arange(p,dtype=np.int64)
    return a,d,L

# For C:y²=prod(1+v*t), P0=(0,1), D=[P0-infinity]. Count J(Fp)
# via Sym² C. Full rational 2-torsion implies m=#J(Fp)/8 kills J(Fp).
def multiplier(V,p):
    a,d,L=field(p)
    f=np.ones(p,dtype=np.int64)
    F=np.ones((p,p),dtype=np.int64)
    for v in V:
        z=(1+v*a)%p
        f=f*z%p
        F=F*(z[:,None]**2-d*((v*a)%p)[None,:]**2)%p
    n1=p+1+int(L[f].sum())
    n2=p*p+1+int(L[F].sum())
    J=(n1*n1+n2)//2-p
    assert (n1*n1+n2)%2==0 and J%16==0
    return J//8

# Test whether mD modulo p² lies in the tangent line of C at P0.
# This is equivalent to (m-1)P0+P(ph) ~ m*infinity for some h mod p.
# In L(m*infinity) a primitive function must vanish to order m-1 at P0;
# conversely its remaining zero then specializes to P0 since mD=0 mod p.
# Eliminate the polynomial columns of the (m-1)-jet matrix; the remaining
# square matrix is built from sqrt(f) at 0. Its nullity mod p is exactly 1
# (the residual divisor has degree 1). A simple p in its determinant rules
# out a lift. For rank <=1 this excludes every other rational point in the
# disk: a nonzero formal logarithm of a disk difference starts along that
# tangent line, but log(mD), which would span it over Qp, does not.
def transverse(V,p,m):
    q=p*p
    poly=[1]
    for v in V: poly=[(a+v*b)%q for a,b in zip(poly+[0],[0]+poly)]
    s=np.zeros(m-1,dtype=np.int64)
    s[0]=1
    inv2=(q+1)//2
    for j in range(1,len(s)):
        conv=int(np.dot(s[1:j],s[1:j][::-1]))
        s[j]=((poly[j] if j<len(poly) else 0)-conv)*inv2%q
    h=(m-5)//2+1
    assert h>0
    A=s[np.arange(m//2+1,m-1)[:,None]-np.arange(h)[None,:]].copy()
    assert A.shape==(h,h)
    for j in range(h-1):
        col=j
        nz=np.flatnonzero(A[j:,col]%p)
        while not nz.size:
            col+=1
            assert col<h
            nz=np.flatnonzero(A[j:,col]%p)
        row=j+int(nz[0])
        if row!=j: A[[j,row]]=A[[row,j]]
        if col!=j: A[:,[j,col]]=A[:,[col,j]]
        scale=A[j+1:,j]*pow(int(A[j,j]),-1,q)%q
        A[j+1:,j+1:]=(A[j+1:,j+1:]-scale[:,None]*A[j,j+1:])%q
    last=int(A[-1,-1])%q
    assert last%p==0
    return last//p

@lru_cache(None)
def cert(S):
    r=rank_bound(S)
    if r>1 or (r==1 and len(S)==4): return None
    for p in ps:
        if len({x%p for x in S})!=len(S): continue
        if r==0: return (0,p,0,0)  # Good odd reduction is injective on torsion.
        m=multiplier(S[1:],p)
        v=transverse(S[1:],p,m)
        if v: return (1,p,m,v)
    return None

anchors={0,1,3,7,8}
extra=sorted(set(range(-48,57))-anchors)
idx={z:i+1 for i,z in enumerate(extra)}
ban={(-idx[a],-idx[b]) for a,b in combinations(extra,2) if b-a>56}
used={}
def install(S,C,solver=None):
    if S in used: return
    used[S]=C
    for Z in {S,tuple(S[-1]-a for a in S[::-1])}:
        for h in range(1,56//Z[-1]+1):
            for b in range(-48,57-h*Z[-1]):
                V=[b+h*a for a in Z]
                clause=tuple(-idx[a] for a in V if a not in anchors)
                if clause not in ban:
                    ban.add(clause)
                    if solver is not None: solver.add_clause(list(clause))

for b in range(1,28):
    for c in range(b+1,57-b):
        if gcd(b,c)==1:
            S=(0,b,c,b+c)
            C=cert(S)
            if C: install(S,C)
print("rank-zero symmetric shapes installed:",len(used),flush=True)

singles={}
for k in extra:
    S=canonical(anchors|{k})
    C=cert(S)
    if C:
        singles[k]=C
        install(S,C)
print("directly excluded sixth offsets (k: rank bound, p, m, final pivot/p):",
      singles,flush=True)
print("elapsed before mask search:",round(monotonic()-start,1),flush=True)

# Exact cover check. A containing window exists iff the diameter of all
# 13 positions is <=56. Learn only affine-pattern clauses with certificates.
for target in [13,12]:
    count=0
    outcome="time limit"
    while_start=len(used)
    card=CardEnc.equals(list(idx.values()),target-5,encoding=EncType.seqcounter)
    with Solver(name='m22',bootstrap_with=card.clauses) as so:
        for cl in sorted(ban): so.add_clause(list(cl))
        while monotonic()-start<225:
            if not so.solve():
                outcome="UNSAT, all such extensions excluded"
                break
            mask=anchors|{extra[i-1] for i in so.get_model() if 1<=i<=len(extra)}
            assert len(mask)==target and max(mask)-min(mask)<=56
            count+=1
            # First try to eliminate pairs of extra offsets, then triples.
            tests={}
            for V in combinations(sorted(mask),6):
                S=canonical(V)
                tests[S]=min(tests.get(S,7),len(set(V)-anchors))
            learned=False
            for S in sorted(tests,key=lambda s:(tests[s],s[-1],s)):
                if monotonic()-start>=225: break
                C=cert(S)
                if C:
                    assert S not in used
                    install(S,C,so)
                    learned=True
                    break
            if not learned:
                outcome="unresolved mask "+str(sorted(mask))
                break
    print("target, outcome, masks tested, new shape certificates, clauses:",
          target,outcome,count,len(used)-while_start,len(ban),flush=True)
    if not outcome.startswith("UNSAT"): break

print("certificate counts by (shape size, rank bound):",
      sorted(Counter((len(s),c[0]) for s,c in used.items()).items()))
print("certificate bank SHA256 (ASCII repr of sorted (shape,certificate) tuples):",
      sha256(repr(sorted(used.items())).encode()).hexdigest())
print("elapsed:",round(monotonic()-start,1))
```
