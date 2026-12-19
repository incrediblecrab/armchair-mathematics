```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange

n = 8224
intervals = [(231,238),(435,438),(585,587),(773,774),(813,813),(831,838),
             (941,944),(1121,1121),(1277,1280),(1703,1710),(1803,1803),
             (2027,2027),(2243,2255),(2445,2448),(2601,2611),(2615,2615),(3077,3078)]
T = [t for a,b in intervals for t in range(a,b+1)]
assert len(T) == 76

# Take t to be the earlier of the first deviations of the two restrictions.
# Their reflection equalities below t propagate the normalized endpoint zeros
# through depth t. Thus at depth u=t+1 at least one bit is 1, on the left
# after reflecting F if necessary. The common central zero strip propagates
# analogously down to depth 4073. Do not prescribe bits at other depths.
def luc(n,p):
    z,u = 1,1
    while n:
        n,d = divmod(n,p)
        if d:
            z *= ((1 << (u*(d+1)))-1)//((1<<u)-1)
        u *= p
    return z

def inds(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def runs(S):
    out=[]
    for i in sorted(S):
        if out and out[-1][1]+1 == i:
            out[-1] = (out[-1][0],i)
        else:
            out.append((i,i))
    return out

d = n-3
C = [1]
for i in range(1,4073):
    C.append(-C[-1]*(d+1-i)//i)
P = list(map(int,primerange(2,n)))
M = (1<<4073)-1
S = {}
for p in P:
    x = luc(d,p)
    S[p] = M & (x | (x<<1) | (x<<2) | (x<<3))

# Four D^8221 rows, packed into independent 16-bit lanes. On the right
# the signature is the negative of the left signature in reverse row order.
one = sum(1<<(16*j) for j in range(4))
high = np.uint64(one*32768)
def add(a,b,p):
    v = a+b
    flag = ((v+np.uint64((32768-p)*one)) & high) >> np.uint64(15)
    return v-flag*np.uint64(p)

@lru_cache(maxsize=30000)
def col(p,i,rev,sgn):
    z = [sgn * (C[i-j] if i>=j else 0) % p for j in range(4)]
    if rev:
        z.reverse()
    return np.uint64(sum(x<<(16*j) for j,x in enumerate(z)))

def words(p,I,rev=False,sgn=1,shift=0):
    v = np.array([shift],dtype=np.uint64)
    for i in I:
        v = np.concatenate((v,add(v,col(p,i,rev,sgn),p)))
    return v

def root(p,I):
    u = I[0]
    l = words(p,I[1:],shift=col(p,u,False,1))
    r = words(p,I,True)
    order = np.argsort(r)
    sr = r[order]
    lo = np.searchsorted(sr,l,'left')
    hi = np.searchsorted(sr,l,'right')
    num = hi-lo
    total = int(num.sum())
    if not (0 < total <= 25000):
        return total,None,None
    j = np.repeat(np.arange(len(l),dtype=np.int64),num)
    offset = np.arange(total)-np.repeat(np.cumsum(num)-num,num)
    k = order[lo[j]+offset]
    return total,2*j+1,k

def need_for(q,I,L,R):
    v = np.zeros(len(L),dtype=np.uint64)
    for j,i in enumerate(I):
        if (S[q]>>i)&1:
            v = add(v,((L>>j)&1).astype(np.uint64)*col(q,i,False,-1),q)
            v = add(v,((R>>j)&1).astype(np.uint64)*col(q,i,True,1),q)
    return v

@lru_cache(maxsize=16)
def extension_differences(q,E):
    l = words(q,E)
    r = words(q,E,True,-1)
    return np.unique(add(l[:,None],r[None,:],q))

def contains(sorted_vals,v):
    j = np.searchsorted(sorted_vals,v)
    return sorted_vals[np.minimum(j,len(sorted_vals)-1)] == v

def refine(q,E,need):
    if len(E)<=8:
        return contains(extension_differences(q,E),need)
    # L_ext - reverse(R_ext) = need, so L_ext = need + reverse(R_ext).
    l = np.sort(words(q,E))
    r = words(q,E,True)
    uniq,inv = np.unique(need,return_inverse=True)
    ans = np.ones(len(uniq),dtype=bool)
    if len(uniq)*(1<<len(E)) <= 2200000:
        for j,v in enumerate(uniq):
            ans[j] = np.any(contains(l,add(r,v,q)))
    return ans[inv]

plans=[]
for t in T:
    u=t+1
    f=(1<<4073)-(1<<u)
    roots=sorted((a.bit_count(),-p,a) for p,s in S.items()
                 if (a:=s&f) & (1<<u))
    plans.append((roots[0][0],t,roots))
print("cheapest simultaneous root by bit-pair depths:",dict(sorted(Counter(z[0] for z in plans).items())),flush=True)

remaining=set(T)
witness=[]
start=monotonic()
for cost,t,roots in sorted(plans):
    if monotonic()-start>245:
        break
    u=t+1
    f=(1<<4073)-(1<<u)
    for k,np_,a in roots:
        p=-np_
        if k>21 or monotonic()-start>245:
            break
        if 2**(2*k-1)>150000*p**4:
            continue
        I=tuple(inds(a))
        cnt,L,R=root(p,I)
        if not cnt:
            remaining.remove(t)
            witness.append((t,p,k,0,0))
            break
        if L is None:
            continue
        checks=[]
        for q,s in S.items():
            b=s&f
            if q==p or not (b&a):
                continue
            e=(b&~a).bit_count()
            if e<=17:
                checks.append((4**e/q**4,e,-q,b&~a))
        for _,e,nq,ext in sorted(checks):
            if monotonic()-start>245:
                break
            q=-nq
            need=need_for(q,I,L,R)
            keep=refine(q,tuple(inds(ext)),need)
            if not np.any(keep):
                remaining.remove(t)
                witness.append((t,p,k,cnt,q))
                break
            L,R=L[keep],R[keep]
        if t not in remaining:
            break
print("first deviations eliminated",len(witness),"root alone",sum(v[-1]==0 for v in witness),
      "sample (t,p,depths,root bit-pairs,rejecting q)",witness[:12])
print("remaining",len(remaining),runs(remaining))
print("remaining root geometry (t, cheapest three (depths,p))",
      [(t,[(k,-p) for k,p,a in r[:3]]) for _,t,r in sorted(plans) if t in remaining])
print("seconds",round(monotonic()-start,1))
```
