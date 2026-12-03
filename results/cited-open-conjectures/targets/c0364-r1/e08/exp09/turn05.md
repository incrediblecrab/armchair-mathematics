```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate, combinations, combinations_with_replacement
from operator import add
import time, numpy as np

start=time.monotonic()
def sec(): return round(time.monotonic()-start,1)
def plus(a,b): return bytes(map(add,a,b))
def arr(b): return np.frombuffer(b,dtype=np.uint8).astype(np.int16)
def bits(x): return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

@lru_cache(maxsize=60000)
def rowopts(u,d):
    r=len(u)
    t=d-u[-1]
    if not 0<=t<=u[0]-u[-1]: return ()
    out=[]
    x=[0]*r
    x[-1]=u[-1]
    def gen(j,left):
        if j==r-1:
            if not left:
                out.append((tuple(u[k]-x[k] for k in range(r-1)),
                            bytes(x),tuple(accumulate(x))))
            return
        for a in range(max(0,left-u[j+1]+u[-1]),min(left,u[j]-u[j+1])+1):
            x[j]=a
            gen(j+1,left-a)
    gen(0,t)
    return tuple(out)

def lr(l,m,n,cap):
    d=tuple(b-a for a,b in zip(l,n))
    if min(d)<0 or sum(d)!=sum(m): return []
    pref=tuple(accumulate(d))
    rows=[None]*len(d)
    out=[]
    def visit(i,u,below):
        if i<0:
            out.append(b''.join(rows))
            return len(out)>=cap
        g=l[i]-l[i+1] if below else 0
        if below and below[0]>g: return False
        s=0
        for j in range(i):
            s+=u[j]
            if s<pref[j]: return False
        need=tuple(below[k+1]-g for k in range(i)) if below else ()
        for prev,w,c in rowopts(u,d[i]):
            if any(c[k]<y for k,y in enumerate(need)): continue
            rows[i]=w
            if visit(i-1,prev,c): return True
        return False
    visit(len(d)-1,tuple(m),())
    return out
def fb(b,cap): return lr(b[:8],b[8:16],b[16:],cap)
def deficits(b): return tuple(accumulate(b[i]+b[8+i]-b[16+i] for i in range(7)))
def costs(b): return tuple(sum(b[j+i]==b[j+k] for i in range(8) for k in range(i+1,8))
                           for j in (0,8,16))

R=sorted({bytes([int(i<a) for i in range(8)]+[int(i<b) for i in range(8)]
                +[int(i<k)+int(i<a+b-k) for i in range(8)])
          for a in range(8) for b in range(8) if a+b
          for k in range(max(0,a+b-8),min(a,b)+1)})
Z=[b for b in R if deficits(b)[1]==0]
O=[b for b in R if deficits(b)[1]==1]
root2={b for a in Z for c in O for b in (plus(a,c),) if len(fb(b,3))==2}
inherited={plus(a,z) for a in root2 for z in Z}
zz={plus(a,b) for a,b in combinations_with_replacement(Z,2)}
all3={plus(a,b) for a in zz for b in O}
reduced=all3-inherited-root2
catalog={}
groups=defaultdict(list)
for B in sorted(root2|reduced):
    pts=fb(B,3)
    if len(pts)!=2: continue
    a,b=sorted(pts)
    v=bytes(y-x+64 for x,y in zip(a,b))
    assert np.gcd.reduce(np.abs(arr(v)-64))==1
    groups[v].append(B)
    catalog[B]=a
print("distinct three-ray boundaries",len(all3),"removed explicit two-ray descendants",
      len(all3&inherited),"two-ray roots",len(root2),"additional exact-two roots",
      len(catalog)-len(root2),"directions",len(groups),"unordered matched pairs",
      sum(len(g)*(len(g)+1)//2 for g in groups.values()),"seconds",sec(),flush=True)

# Faces of the LR boundary cone: proper coefficient-one Horn inequalities
# plus partition walls. Lower bounds on lambda_8,mu_8 are identically tight.
T=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    P={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    by=defaultdict(list)
    for s in S: by[sum(P[s])].append(s)
    for i in S:
        for j in S:
            for k in by[sum(P[i])+sum(P[j])]:
                if len(lr(P[i],P[j],P[k],2))==1:
                    h=np.zeros(24,dtype=np.int16)
                    h[list(i)]=1
                    h[[8+t for t in j]]=1
                    h[[16+t for t in k]]=-1
                    T.append(h)
assert len(T)==8499
for j in (0,8,16):
    for i in range(7):
        h=np.zeros(24,dtype=np.int16)
        h[j+i]=1
        h[j+i+1]=-1
        T.append(h)
T=np.array(T)

ij=[(i,j) for i in range(8) for j in range(i+1)]
idx={t:k for k,t in enumerate(ij)}
def slack(l,n):
    x=lambda i,j: int(n[idx[i,j]]) if (i,j) in idx else 0
    s=list(map(int,n))
    for i in range(1,8):
        for j in range(i+1):
            s.append(l[i-1]-l[i]+sum(x(i-1,t) for t in range(j))
                     -sum(x(i,t) for t in range(j+1)))
    for i in range(1,8):
        for j in range(1,i+1):
            s.append(sum(x(k,j-1)-x(k,j) for k in range(i))-x(i,j))
    return np.array(s,dtype=np.int16)
U=[]
for i in range(1,7):
    for j in range(i):
        d=np.zeros(36,dtype=np.int16)
        for t,sg in [((i,j),1),((i,j+1),-1),((i+1,j),-1),((i+1,j+1),1)]:
            d[idx[t]]=sg
        U.extend([d,-d])
unit=[(u,bits(slack([0]*8,u)<0)) for u in U]
vs={v:slack([0]*8,arr(v)-64) for v in groups}
units={v:tuple(m for u,m in unit if not np.array_equal(u,arr(v)-64)
               and not np.array_equal(u,64-arr(v))) for v in groups}
meta={}
for v,g in groups.items():
    for a in g:
        s=2*slack(a[:8],catalog[a])+vs[v]
        assert s.min()>=0
        ts=T@arr(a)
        assert ts.min()>=0
        meta[a]=(bits(ts==0),bits(s==0))

# If A lies in the minimal face of B, then k B - A is feasible for large k.
# For any feasible increment X, F(A+B+X)=3 forces F(B+X)<=2 by adding
# the two points of A. Since a stretch of B+X absorbs A+B+X, its linear
# stretching bound rules out a counterexample for every such X.
stats=Counter()
Q={}
examples=[]
@lru_cache(maxsize=160000)
def fourth(v,tight): return any(not (m&tight) for m in units[v])
@lru_cache(maxsize=150000)
def f4(b): return len(fb(b,4))
complete=True
for v,g in groups.items():
    for i,a in enumerate(g):
        if sec()>265:
            complete=False
            break
        fa,sa=meta[a]
        for j in range(i+1):
            b=g[j]
            stats["matched"]+=1
            f,s=meta[b]
            shared=fa&f
            if shared==fa or shared==f:
                stats["comparable faces: every extension safe"]+=1
                continue
            if fourth(v,sa&s):
                stats["fourth from midpoint unit"]+=1
                continue
            B=plus(a,b)
            c=f4(B)
            if c==4:
                stats["fourth from full LR enumeration"]+=1
                continue
            assert c==3
            stats["incomparable exact-three pairs"]+=1
            if B in Q: continue
            Q[B]=(a,b,v)
            t=T@arr(B)
            eta=int(t[:8499].min())
            w=costs(B)
            residual=eta==2 and max(w)<=9 and sum(w)<=13 and max(deficits(B))>=4
            if residual:
                stats["residual exact-three sums"]+=1
                p=arr(plus(catalog[a],catalog[b]))
                d=arr(v)-64
                assert set(fb(B,4))=={(p+k*d).astype(np.uint8).tobytes() for k in range(3)}
                pts=fb(plus(B,B),7)
                print("RESIDUAL BASE THREE",list(B),"summands",list(a),list(b),
                      "doubled cap7",[x.hex() for x in pts],flush=True)
            if len(examples)<2: examples.append((list(a),list(b),eta,w))
    if not complete: break
print("complete",complete,"pair classification",dict(stats),
      "distinct incomparable exact-three sums",len(Q),"examples",examples,
      "seconds",sec(),flush=True)

# Unbounded extensions of the incomparable cases: search for a smaller
# exact-two root C such that D=B-C is in the SAME face as B. Then the
# preceding absorption proof applies with C and D, also after adding X.
unresolved=[]
if complete:
    BB=list(Q)
    seeds=list(catalog)
    seedarr=np.stack([arr(a) for a in seeds])
    for h,B in enumerate(BB):
        if sec()>273: break
        y=arr(B)
        ts=T@y
        fbmask=bits(ts==0)
        found=False
        for j in np.flatnonzero((seedarr<=y).all(axis=1)):
            a=seeds[j]
            if fbmask&~meta[a][0]: continue
            d=ts-T@seedarr[j]
            if d.min()>=0 and bits(d==0)==fbmask:
                found=True
                break
        if found: stats["distinct sums with absorbing two-root"]+=1
        else: unresolved.append(B)
    print("absorption checks completed",len(unresolved)+stats["distinct sums with absorbing two-root"],
          "absorbed",stats["distinct sums with absorbing two-root"],
          "not absorbed",len(unresolved),"first nonabsorbed",
          list(unresolved[0]) if unresolved else None,"seconds",sec(),flush=True)
```
