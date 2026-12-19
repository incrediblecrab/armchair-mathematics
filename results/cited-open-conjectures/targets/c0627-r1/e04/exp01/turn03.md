```python
import itertools, time, threading, math
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Self-contained: no files from earlier runs are needed.
start = time.monotonic()
deadline = start + 255
P = IDPool()
s = Glucose4()
TRUE = P.id()
s.add_clause([TRUE])

@lru_cache(None)
def AND(a,b):
    if a == -TRUE or b == -TRUE or a == -b: return -TRUE
    if a == TRUE or a == b: return b
    if b == TRUE: return a
    z=P.id()
    for cl in [[-z,a],[-z,b],[z,-a,-b]]: s.add_clause(cl)
    return z
def OR(a,b): return -AND(-a,-b)
@lru_cache(None)
def XOR(a,b):
    if a == -TRUE: return b
    if b == -TRUE: return a
    if a == TRUE: return -b
    if b == TRUE: return -a
    if a == b: return -TRUE
    if a == -b: return TRUE
    z=P.id()
    for cl in [[a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]]: s.add_clause(cl)
    return z
def cardinal(xs,k,rel="equals"):
    cnf=getattr(CardEnc,rel)(lits=xs,bound=k,vpool=P,encoding=EncType.seqcounter)
    s.append_formula(cnf.clauses)
def add(a,b,width):
    carry=-TRUE
    out=[]
    for i in range(width):
        x=a[i] if i<len(a) else -TRUE
        y=b[i] if i<len(b) else -TRUE
        e=XOR(x,y)
        out.append(XOR(e,carry))
        carry=OR(AND(x,y),AND(e,carry))
    return tuple(out)
def le(a,b):
    v=TRUE
    for i in range(max(len(a),len(b))):
        x=a[i] if i<len(a) else -TRUE
        y=b[i] if i<len(b) else -TRUE
        v=OR(AND(-x,y),AND(-XOR(x,y),v))
    return v

cells=[tuple(P.id() for _ in range(4)) for i in range(25)]
S=[]; B=[]; D=[]; small=[]
for a,b,c,d in cells:
    qb=OR(c,d); live=OR(OR(a,b),qb)
    S.append(live); B.extend([qb,d,AND(c,d)])
    small.append(AND(live,-qb))
    D.extend([AND(live,-AND(a,b)),AND(live,-b),AND(live,-OR(a,b))])
cardinal(S,17); cardinal(B,35); cardinal(D,5); cardinal(small,2,"atmost")
# These constraints imply |M|=4*35+3*17-5=186.
@lru_cache(None)
def rectbits(i,j):
    n=i.bit_count()*j.bit_count()
    if not n: return ()
    if i&(i-1):
        p=i&-i
        return add(rectbits(p,j),rectbits(i-p,j),(15*n).bit_length())
    if j&(j-1):
        p=j&-j
        return add(rectbits(i,p),rectbits(i,j-p),(15*n).bit_length())
    return cells[5*(i.bit_length()-1)+j.bit_length()-1]
@lru_cache(None)
def cap_at_most(i,j,k):
    if k<0: return -TRUE
    if k>=15*i.bit_count()*j.bit_count(): return TRUE
    bits=rectbits(i,j)
    return le(bits,tuple(TRUE if k>>z&1 else -TRUE for z in range(len(bits))))

# Free sorting is safe only if the positions of 000 and 111 are remembered.
# The other three labels have identical coefficients in the kernel vector.
for i in range(4):
    s.add_clause([le(rectbits(1<<i,31),rectbits(2<<i,31))])
    s.add_clause([le(rectbits(31,1<<i),rectbits(31,2<<i))])
roles=[]
for side in range(2):
    x=[P.id() for _ in range(5)]; y=[P.id() for _ in range(5)]
    cardinal(x,1); cardinal(y,1)
    for a,b in zip(x,y): s.add_clause([-a,-b])
    roles.append((x,y))

H=np.array([[(i>>j)&1 for j in range(5)] for i in range(32)],dtype=np.int16)
sing=[1,2,4,8,16]
def comp(n,k):
    if k==1: yield (n,); return
    for i in range(n+1):
        for v in comp(n-i,k-1): yield (i,)+v
@lru_cache(None)
def margins(x,y):
    V=np.ones(5,dtype=int); V[x]=-1; V[y]=-2
    us=[]; ts=[]
    for t in range(16):
        v=t*V%16
        for z in comp((96-int(v.sum()))//16,5):
            us.append(v+16*np.array(z)); ts.append(t)
    u=np.array(us,dtype=np.int16)
    assert len(u)==1015 and (u.sum(1)==96).all()
    return u,u@H.T,np.array(ts)
def fit(M,keys):
    L=H@M@H.T
    sides=[]
    for key,cap in zip(keys,(M.sum(1),M.sum(0))):
        u,t,res=margins(*key)
        idx=np.flatnonzero(np.all(u<=cap,axis=1))
        # Prefer pairs with no dependence on the two distinguished labels.
        idx=idx[np.argsort(((u[idx].astype(float)-cap*(96/186))**2).sum(1),
                           kind='stable')]
        sides.append((u,t,res,idx))
    u,tr,ar,ri=sides[0]; v,tc,ac,ci=sides[1]
    for rm,cm in [(0,0),(0,8),(8,0),(8,8),(0,16),(16,0),(16,16)]:
        rr=ri if rm==16 else ri[ar[ri]==rm]
        cc=ci if cm==16 else ci[ac[ci]==cm]
        if not len(cc): continue
        vals=tc[cc]
        for r in rr:
            bounds=(96+L-tr[r,:,None]).min(0)
            match=np.flatnonzero(np.all(vals<=bounds,axis=1))
            if len(match):
                c=cc[match[0]]
                assert np.all(tr[r,:,None]+tc[c,None,:]<=96+L)
                return u[r],v[c],int(ar[r]),int(ac[c])
    return None

def block(R,C,t,u,keys):
    # A model survives exactly if it has a violating cut or different labels.
    clause=[]
    for h,(scalar,(x,y)) in enumerate(zip((t,u),keys)):
        if scalar:
            clause.append(-roles[h][1][y])
            if scalar!=8: clause.append(-roles[h][0][x])
    r=H@R; c=H@C
    for i in range(1,32):
        if any(R[a]==0 and i>>a&1 for a in range(5)): continue
        for j in range(1,32):
            k=int(r[i]+c[j])-97
            if k<max(0,186-15*(25-i.bit_count()*j.bit_count())): continue
            if any(C[a]==0 and j>>a&1 for a in range(5)): continue
            # Adding an omitted row of demand >= its maximum additional cut
            # capacity preserves violation; likewise for an omitted column.
            if any(not (i>>a&1) and R[a]>=15*j.bit_count() for a in range(5)): continue
            if any(not (j>>a&1) and C[a]>=15*i.bit_count() for a in range(5)): continue
            clause.append(cap_at_most(i,j,k))
    s.add_clause(list(set(clause)))

def labels(key):
    x,y=key
    return [x]+[z for z in range(5) if z not in key]+[y]
bank=[]; cnt=Counter(); seen=set()
print("Exact global blocking search: 17 cells, b=35, at least 15 quarter-positive.",
      flush=True)
while time.monotonic()<deadline:
    remaining=deadline-time.monotonic()
    timer=threading.Timer(max(0.01,remaining),s.interrupt)
    timer.start()
    try: sat=s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if sat is not True:
        print("master result:",sat,"(False=proved infeasible; None=timeout)",flush=True)
        break
    pos=set(z for z in s.get_model() if z>0)
    M=np.array([sum((v in pos)<<j for j,v in enumerate(cell)) for cell in cells],
               dtype=np.int16).reshape(5,5)
    keys=tuple(tuple(next(i for i,v in enumerate(role) if v in pos)
                     for role in side) for side in roles)
    assert M.sum()==186 and (M>0).sum()==17 and (M//4).sum()==35 and (M>=4).sum()>=15
    assert np.all(np.diff(M.sum(1))>=0) and np.all(np.diff(M.sum(0))>=0)
    state=(M.tobytes(),keys)
    assert state not in seen
    seen.add(state)
    f=fit(M,keys)
    if f is None:
        reorder=[labels(key) for key in keys]
        orig=M[np.ix_(*reorder)]
        print("POTENTIAL COMPLETE BLOCKER in original A order:",orig.tolist(),flush=True)
        # Independently certify, one violating row mask for every pair.
        U,_,_=margins(0,4); RU=U@H.T
        cuts=np.stack([np.minimum(U,(H@orig)[i]).sum(1) for i in range(32)],axis=1)
        import hashlib
        digest=hashlib.sha256(); tally=np.zeros(32,dtype=int)
        for sums in RU:
            bad=sums>cuts
            assert np.all(bad.any(1))
            first=bad.argmax(1).astype(np.uint8)
            digest.update(first.tobytes())
            tally+=np.bincount(first,minlength=32)
        print("certified N96=0; row-mask counts",tally.tolist(),"sha256",digest.hexdigest())
        break
    R,C,t,u=f
    block(R,C,t,u,keys)
    # Store canonical-coordinate pairs; roles only matter as indicated in block().
    bank.append((R.tolist(),C.tolist(),t,u,keys)); cnt[(t,u)]+=1
    if len(bank)<=3 or len(bank)%50==0:
        print("iterations",len(bank),"last pair",bank[-1],"elapsed",
              round(time.monotonic()-start,1),"variables",P.top,flush=True)
print("bank size",len(bank),"scalar pair counts",sorted(cnt.items()),
      "solver statistics",s.accum_stats(),flush=True)
# Compact reproducible bank for a fresh interpreter, without assuming shared /tmp.
import zlib, base64, json
archive=base64.b85encode(zlib.compress(json.dumps(bank,separators=(',',':')).encode(),9))
if len(archive)<30000: print("bank zlib-json b85:",archive.decode(),flush=True)
```
