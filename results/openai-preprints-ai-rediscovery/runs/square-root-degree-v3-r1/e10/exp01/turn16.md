```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)

# First remove the uniform extremizer analytically. If sum w=14, the
# six-coordinate bounds force w=(2,...,2), in units of 1/8. Equality
# in L=(7/8)(P(3)+P(5)) forces f=+1 on layers 1,2 and -1 on 5,6.
# The odd cubic with P(3)=P(5)=1 has P(7)=0, so f(0)=f(127).
# Applying -f(-x) if necessary makes both +1. Thus q=(1-f)/2 has
# Newton expansion sum a_T x_T + sum b_Q x_Q on triples and quartets.
# Evaluations on layers 5,6,7 give sum a=7, sum b=-7. Denote by
# a_i,b_i sums over sets containing i. Deleting i from the full set
# gives a_i+b_i=-1, and w_i=2*a_i+b_i=2, hence b_i=-4.
# The scaled Fourier mean is 1, and the scaled triples are integers
# summing to 2*7+4*(-7)=-14. Thus Parseval leaves at most
# 64-1-28-14=21 for sum b_Q^2. In particular P=sum max(b_Q,0)<=7,
# since 7+2P=sum |b_Q|<=21. Mix quartets with masses (-b_Q)_+/(7+P);
# each is supported, and its marginals are (4+p_i)/(7+P), with
# 0<=p_i<=P, sum p_i=4P. The chord majorant of 1/(4+x) bounds the
# energy sum (1/4)^2/q_i by (7+P)(3/4+4/(4+P))/16, including P=0.
assert max(Fraction(7+p,16)*(Fraction(3,4)+Fraction(4,4+p)) for p in range(8))<1

V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def bits(k):
    while k:
        v=k&-k;yield v.bit_length()-1;k^=v
base=dn[15]|dn[64]
rows=[]
for K in walk(((1<<128)-1)&~up[31]&~base,base):
    ms=tuple(s for s in bits(K) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1})
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        den=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*den) for t in z])
        assert min(v)>=0 and min(H@v)>0
        rows.append((K,ms))
assert len(rows)==12364
def comp(b,k):
    if k==1:
        if b>0:yield (b,)
        return
    for i in range(1,b-k+2):
        for v in comp(b-i,k-1):yield (i,)+v
ws=[w for b in range(7,14) for w in comp(b,7) if b-min(w)<=12]
A=np.array(ws,dtype=np.int16)
def pack(v):return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
par=(A%2)@(1<<np.arange(7))
pb=[pack(par==i) for i in range(128)]
gran={(i,g):pack(A[:,i]%g==0) for i in range(7) for g in (1,2,4,8)}
@lru_cache(None)
def lattice(top):
    span={0}
    for s in top:
        if s not in span:span|={v^s for v in span}
    return sum(pb[s] for s in span)
W=np.array([[1-2*((s&x).bit_count()%2) for s in range(16)] for x in range(16)],dtype=np.int16)
Z=(1-2*((np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1)).astype(np.int16)@W
sup=(Z!=0)@(1<<np.arange(16,dtype=np.int32))
ch=np.abs(Z[:,[1,2,4,8]])
norms=np.array([u for u in product(range(4),repeat=4) if math.gcd(*u)==1],dtype=np.int16)
@lru_cache(None)
def caps(J):return (np.unique(ch[(sup&~J)==0],axis=0)@norms.T).max(0)
blocks=[]
for B in combinations(range(7),4):
    masks=tuple(sum(((s>>j)&1)<<i for j,i in enumerate(B)) for s in range(16))
    pts,idx=np.unique(A[:,B],axis=0,return_inverse=True)
    blocks.append((masks,2*(pts@norms.T),idx.ravel()))
@lru_cache(None)
def cut(k,J):
    _,T,idx=blocks[k]
    return pack(np.all(T<=caps(J),axis=1)[idx])
@lru_cache(maxsize=400000)
def charged(w,Q,d):
    st=[];b=0
    for x,q in zip(w,Q):
        b+=x
        if not q:continue
        while st and st[-1][0]*q>b*st[-1][1]:
            z,t=st.pop();b+=z;q+=t
        st.append((b,q));b=0
    if b:return False
    L=math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st)<=64*L
@lru_cache(None)
def qvec(t):return tuple(sum(a*((s>>i)&1) for s,a in t) for i in range(7))
@lru_cache(None)
def single(s):
    Q=qvec(((s,1),))
    return sum(1<<j for j,w in enumerate(ws) if charged(w,Q,1))
def combos(ms):
    for a,b in [(1,1),(1,3),(3,1),(1,2),(2,1),(2,3),(3,2),(1,4),(4,1)]:
        for m,n in combinations(ms,2):yield ((m,a),(n,b))
    for ss in combinations(ms,3):
        for u in [(1,1,1),(1,1,2),(1,2,1),(2,1,1)]:yield tuple(zip(ss,u))
    if len(ms)>3:yield tuple((s,1) for s in ms)

left=defaultdict(list)
for K,ms in rows:
    top=tuple(s for s in bits(K) if s.bit_count()==4)
    rem=lattice(top)
    for i in range(7):
        e=max(s.bit_count() for s in ms if s>>i&1) if any(s>>i&1 for s in ms) else 0
        # The shifted-order maxima need not contain i, so compute the
        # coordinatewise degree using all legal masks.
        e=max(s.bit_count() for s in bits(K) if s>>i&1)
        rem&=gran[i,1<<(4-e)]
    for s in ms:rem &= ~single(s)
    if not rem:continue
    for k,(masks,_,_) in enumerate(blocks):
        J=sum(((K>>s)&1)<<j for j,s in enumerate(masks));rem&=cut(k,J)
        if not rem:break
    if not rem:continue
    for t in combos(ms):
        d=sum(a for _,a in t);Q=qvec(t)
        rem-=sum(1<<j for j in bits(rem) if charged(ws[j],Q,d))
        if not rem:break
    for j in bits(rem):left[ws[j]].append(K)
print("after removing the uniform extremizer: instances",sum(map(len,left.values())),
      "distinct vectors",len(left),"degrees of gain",Counter({k:sum(len(v) for w,v in left.items() if sum(w)==k)
      for k in sorted({sum(w) for w in left})}),flush=True)

# Exact Boolean oracle using LOCAL encodings of all forbidden Walsh
# columns. A forbidden inclusion-minimal s requires the parity-signed
# sum of the 0/1 truth bits on every s-face to be zero. Equivalently
# exactly half of appropriately complemented literals are true there.
# These face tests kill every Fourier superset of s by inversion.
# Use the tight six-bit moment identity to encode the prescribed
# Chow vector without long cardinality constraints: in each slice
# of input i the symmetrized odd part on six bits is cubic, giving
# L6=3*P(4)/2. Hence 12-(sum w-w_i) equals its total number of
# sign mistakes at the +/-4 layers of BOTH slices together.
def oracle(K,w,budget):
    ids=IDPool(start_from=129);cnf=[]
    def eq(lits,n):
        if n<0 or n>len(lits):cnf.append([])
        elif n==0:cnf.extend([[-p] for p in lits])
        elif n==len(lits):cnf.extend([[p] for p in lits])
        else:cnf.extend(CardEnc.equals(lits,bound=n,vpool=ids,encoding=EncType.seqcounter).clauses)
    for i in range(7):
        lits=[]
        for x in range(128):
            k=(x&~(1<<i)).bit_count()
            if k in (1,5):lits.append((x+1)*(1 if k==1 else -1))
        assert len(lits)==24
        eq(lits,12-sum(w)+w[i])
    for s in range(1,128):
        if K>>s&1 or any(not(K>>(s^(1<<i))&1) for i in bits(s)):continue
        sub=tuple(x for x in range(128) if x&s==x)
        for z in range(128):
            if z&s:continue
            eq([(1+(z|x))*(-1 if x.bit_count()%2 else 1) for x in sub],len(sub)//2)
    with Glucose4(bootstrap_with=cnf,with_proof=True) as sol:
        sol.conf_budget(budget)
        result=sol.solve_limited()
        if result is False:
            proof=sol.get_proof()
            return "UNSAT",hashlib.sha256("\n".join(proof).encode()).hexdigest()
        if result is None:return "unknown",None
        vals={abs(p):int(p>0) for p in sol.get_model() if abs(p)<=128}
        f=[1-2*vals[x+1] for x in range(128)]
        tr=[sum(u*(1-2*((x&s).bit_count()%2)) for x,u in enumerate(f)) for s in range(128)]
        assert all(not v or K>>s&1 for s,v in enumerate(tr))
        assert [tr[1<<i] for i in range(7)]==[16*z for z in w]
        return "SAT",hex(sum(vals[i+1]<<i for i in range(128)))

# UNSAT for a larger ideal certifies every contained smaller one.
stats=Counter();digest=hashlib.sha256();remain=[];models=[]
for w,ks in sorted(left.items()):
    ban=[]
    for K in sorted(ks,key=int.bit_count,reverse=True):
        if any(K&~k==0 for k in ban):stats["contained in UNSAT"]+=1;continue
        if time.monotonic()-start>260:
            remain.append((w,hex(K)));continue
        status,cert=oracle(K,w,10000)
        stats[status]+=1
        if status=="UNSAT":ban.append(K)
        elif status=="SAT":models.append((w,hex(K),cert))
        else:remain.append((w,hex(K)))
        digest.update(json.dumps((w,hex(K),status,cert)).encode()+b"\n")
print("exact oracle:",dict(stats),"unresolved/timeouts:",len(remain),"actual tables:",len(models))
print("first unresolved:",remain[:5],"first models (w,K,negative table bits):",models[:5])
print("oracle transcript digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
