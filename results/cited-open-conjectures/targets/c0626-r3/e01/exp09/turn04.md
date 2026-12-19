```python
import itertools as it
import time, math
from collections import Counter
import numpy as np

def margins(m):
    def rec(j,t,p):
        if j==0:
            if t==0: yield p
            return
        for d in range(-(t//9),t//9+1):
            a,b=max(9*d,0),max(-9*d,0)
            for x in range((t-a-b)//2+1):
                yield from rec(j-1,t-a-b-2*x,p+(a+x,b+x))
    return np.array(sorted(rec(m,45,()),key=lambda x:(max(x),sum(i*i for i in x),x)),dtype=np.int16)
R,C=margins(2),margins(3)
subs=sorted(range(1,63),key=lambda s:(min(s.bit_count(),6-s.bit_count()),s))
P=np.array([[(s>>j)&1 for j in range(6)] for s in subs],dtype=np.int16)
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
cm=[[pack(r<=i) for i in range(46)] for r in P@C.T]
sing=[subs.index(1<<j) for j in range(6)]
full=(1<<len(C))-1
def query(M,other=None):
    if M.sum()<45: return None
    r=M.sum(1); c=M.sum(0); mk=M@P.T
    if other is not None:
        r=np.minimum(r,other.sum(1)); c=np.minimum(c,other.sum(0))
    z=full
    for j in range(6): z &= cm[sing[j]][min(int(c[j]),45)]
    if not z: return None
    rows=R[(R<=r).all(1)]
    cap=np.minimum(rows[:,:,None],mk).sum(1,dtype=np.int16)
    if other is not None:
        cap=np.minimum(cap,np.minimum(rows[:,:,None],other@P.T).sum(1,dtype=np.int16))
    for i,rr in enumerate(cap.tolist()):
        zz=z
        for tab,x in zip(cm,rr):
            zz &= tab[x]
            if not zz: break
        if zz: return rows[i].tolist(), C[(zz&-zz).bit_length()-1].tolist()
    return None

def signed(m):
    return [tuple(2*i+(((s>>j)&1)^b) for j,i in enumerate(p) for b in (0,1))
            for p in it.permutations(range(m)) for s in range(1<<m)]
acts=list(it.product(signed(2),signed(3)))
lut=np.empty((4,64,len(acts)),dtype=np.uint32)
for k,(u,v) in enumerate(acts):
    cc=np.array([sum(((s>>j)&1)<<v[j] for j in range(6)) for s in range(64)],dtype=np.uint32)
    for i in range(4): lut[i,:,k]=cc<<(6*u[i])
def orbit(n):
    return lut[0,n&63]|lut[1,(n>>6)&63]|lut[2,(n>>12)&63]|lut[3,n>>18]
pairs=sorted((i<<6)|j for i in range(64) for j in range(i,64))
seen=np.zeros(1<<24,dtype=np.bool_)
levels=[[] for _ in range(25)]
for i,hi in enumerate(pairs):
    for lo in pairs[i:]:
        n=(hi<<12)|lo
        if not seen[n]:
            o=np.unique(orbit(n)); seen[o]=True
            levels[n.bit_count()].append((n,len(o)))
assert seen.all()
del seen
sh=np.arange(24,dtype=np.uint32)
def graph(n): return ((n>>sh)&1).astype(np.int16).reshape(4,6)
def subm(n):
    while n:
        x=n&-n; n-=x; yield x

# U[S] is the maximum total avoiding EVERY uniform subtable certificate.
# Sort cells by capacity, largest first. The allowed kth capacity on a
# prefix A is at most b[A]-1. These bounds are nonincreasing down the chain.
b=np.full(1<<24,9,dtype=np.uint8)
U=np.zeros(1<<24,dtype=np.uint8)
for k,lv in enumerate(levels[1:],1):
    for n,size in lv:
        children=[n^x for x in subm(n)]
        lo=(45+k-1)//k-1
        hi=int(b[children].min())
        if hi-lo>1:
            B=graph(n)
            while hi-lo>1:
                mid=(hi+lo)//2
                if query(mid*B): hi=mid
                else: lo=mid
        o=orbit(n)
        b[o]=hi
        U[o]=hi-1+int(U[children].max())
print("uniform-only maximum totals by support allowance:",[max(int(U[n]) for n,_ in v) for v in levels],flush=True)

# Lift all q=9 polytope vertices to all odd parameters. For fixed core B
# and exceptional cell e, use the same normalized margins for X0 <= 8B+5e
# and Y <= 9B. Then X0+(q/9-1)*Y fits (q-1)B+5e.
exceptions=Counter(); fail=[]
for n,size in levels[10]:
    if b[n]<=8: continue
    B=graph(n)
    for j in range(24):
        if (n>>j)&1: continue
        M=8*B; M.flat[j]=5
        w=query(M,9*B)
        exceptions[w is not None]+=size
        if w is None: fail.append((hex(n),j))
print("all-q vertex lift: exceptions to uniform cap 8, classified by common margin success:",
      dict(exceptions),"unlifted reps",fail[:30],flush=True)

# Exhaust all non-uniform integer tables at q=9, starting with the sparse
# supports. Partition by their least entry and its first attaining cell.
# Each branch also gets the uniform-chain upper bound on the residual
# support. The lower table at a node is an exact flow certificate when it works.
Q=85
stop=time.monotonic()+210
class Timeout(Exception): pass
bad=None
calls=0; nodes=0
def search(n,t,M,low):
    global calls,nodes,bad
    nodes+=1
    if nodes%512==0 and time.monotonic()>stop: raise Timeout
    if t>int(U[n]): return False
    if n==0:
        if t!=0: return False
        calls+=1
        if query(M): return False
        bad=M.tolist(); return True
    cells=[x.bit_length()-1 for x in subm(n)]
    k=len(cells)
    first=max(t-8*(k-1),min(low[j] for j in cells))
    last=min(int(b[n])-1,t//k)
    if first>last: return False
    for v in range(first,last+1):
        for j in cells: M.flat[j]=max(v,low[j])
        if M.sum()>Q: break
        calls+=1
        if query(M): break
        if M.sum()==Q:
            bad=M.tolist(); return True
        eligible=[j for j in cells if low[j]<=v]
        ll=low.copy()
        for j in cells: ll[j]=max(ll[j],v)
        for j in eligible:
            child=n^(1<<j)
            if t-v<=int(U[child]):
                if search(child,t-v,M,ll): return True
            ll[j]=v+1
        for j in cells: M.flat[j]=0
    for j in cells: M.flat[j]=0
    return False

# On returning, only the coordinates on the child's support may have
# changed; the parent must reinstall the chosen outside entry for each call.
# Setting cells in a child to zero is harmless at its caller because each
# newly chosen minimum is installed explicitly.
# Replace the shared-array call by a copy to retain all sibling minima.
def scan(n,t,M,low):
    global calls,nodes,bad
    nodes+=1
    if nodes%256==0 and time.monotonic()>stop: raise Timeout
    if t>int(U[n]): return False
    cells=[x.bit_length()-1 for x in subm(n)]
    if not cells:
        assert t==0 and M.sum()==Q
        calls+=1
        if query(M): return False
        bad=M.tolist(); return True
    k=len(cells)
    first=max(t-8*(k-1),min(low[j] for j in cells))
    last=min(int(b[n])-1,t//k)
    if first>last: return False
    for v in range(first,last+1):
        A=M.copy()
        for j in cells: A.flat[j]=max(v,low[j])
        length=int(A.sum())
        if length>Q: break
        calls+=1
        if query(A): break
        if length==Q:
            bad=A.tolist(); return True
        ll=low.copy()
        for j in cells: ll[j]=max(ll[j],v)
        for j in cells:
            if low[j]>v: continue
            child=n^(1<<j)
            if t-v<=int(U[child]) and scan(child,t-v,A,ll): return True
            ll[j]=v+1
    return False
for k in range(11,25):
    fast=sum(size for n,size in levels[k] if U[n]<Q)
    hard=[(n,size) for n,size in levels[k] if U[n]>=Q]
    done=0; count=0; before=nodes; c0=calls
    try:
        for n,size in hard:
            if time.monotonic()>stop: raise Timeout
            if scan(n,Q,np.zeros((4,6),np.int16),[1]*24): break
            done+=1; count+=size
    except Timeout: pass
    print("q=9 size",k,"supports certified",fast+count,"of",math.comb(24,k),
          "hard orbits closed",done,"of",len(hard),"nodes",nodes-before,
          "cut queries",calls-c0,"bad",bad,flush=True)
    if done<len(hard) or bad is not None: break
```
