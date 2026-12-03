```python
# Combine the marked recurrence with stationary flow at N=60,61.
# Count only irreparable losses: A is irreparable at y=x^i when it has
# no sensitive nonempty subset there. Then A+i is itself minimal at y.
# With >=2 irreparable losses, try recovering EACH of them in turn:
# both the shortened donor and the enlarged recipient are locked.
from collections import Counter
from functools import lru_cache as memo
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

C=(22,20,18,16,13,10)
M=(0,20,18,16,13,9)
W=np.array([v for v in product(range(4),repeat=5) if 1 in v],
           dtype=np.int64).T
J=range(1,6)

def change(c,j,d=-1):
    v=list(c)
    v[j-1]+=d
    return tuple(v)

def shorten(c,j):
    return change(change(c,j),j-1,1)

def over(c,m):
    return c[0]>5 or c[1]>(M if m==1 else C)[c[0]]

@memo(None)
def H(c,m,R):
    if sum(c)==26 or over(c,m): return False
    return E(c,m,R) or any(H(shorten(c,j),m,R)
                            for j in range(2,6) if c[j-1]>(j==m))

def frontier(lim,predicate):
    out=[]
    def visit(o,start):
        if predicate(o):
            out.append(o)
            return
        for j in range(start,len(o)):
            if o[j]<lim[j]:
                visit(o[:j]+(o[j]+1,)+o[j+1:],j)
    visit((0,)*len(lim),0)
    return out

@memo(None)
def E(c,m=0,R=0):
    if over(c,m) or (m and not E(c)): return False
    if any(not E(change(c,j),m,R) for j in J if c[j-1]>(j==m)): return False
    if m and not E(change(c,m)): return False
    cap=tuple((5-j)*(c[j-1]-(m==j)) for j in range(1,5))+(5-R if m else 0,)
    types=(1,2,3,4,m)
    hall=[(0,0)]
    unit=True
    pending=[]
    for r in range(2,6):
        for marked,n in ((0,c[r-1]-(r==m)),(1,int(r==m))):
            if not n: continue
            v=shorten(c,r)
            R1=R if marked else r
            if H(v,r-1,R1): continue
            lim=tuple(min(cap[j-1],c[j-1]-(m==j)-(not marked and r==j))
                      for j in range(1,5))+(int(m and not marked and cap[4]>0),)
            d=n*r
            pending.append((d,v,r-1,R1,lim))
            if unit:
                mask=sum(1<<j for j in range(5) if lim[j] and
                         H(change(v,types[j]),r-1,R1))
                ext=[(t+d,b|mask) for t,b in hall]
                if any(t>sum(vv for j,vv in enumerate(cap) if b>>j&1) for t,b in ext):
                    unit=False
                else: hall+=ext
    if unit: return True
    left=np.array(cap)@W
    for d,v,nm,R1,lim in pending:
        def ok(o):
            u=list(v)
            for k,b in zip(types,o):
                if b: u[k-1]-=b
            return H(tuple(u),nm,R1)
        os=frontier(lim,ok)
        if not os: return False
        left-=d*(np.array(os)@W).min(axis=0)
        if left.min()<0: return False
    return True  # permissive if no integer cut was found

@memo(None)
def locked(c,b,k):
    if not H(c,0,0): return False
    return E(c) or any(locked(shorten(c,j),b,k) for j in range(2,6)
                        if c[j-1]>int(j==b)+int(j==k))

def profiles(N):
    for a in range(6):
        if 2*N>130+a: continue
        for d in range(C[a]+1):
            for e in range(27-a-d):
                u=26-a-d-e
                g=N-a-2*d-3*e-4*u
                if 0<=g<=u: yield (a,d,e,u-g,g)

@memo(None)
def opts(c,r):
    v=shorten(c,r)
    lim=tuple(c[j-1]-(r==j) for j in range(1,5))
    units={}
    def ok(o):
        n=sum(o)
        if not n: return False
        h=tuple(a-b for a,b in zip(v,o+(0,)))
        if not H(h,r-1,r): return False
        if n==1:
            j=o.index(1)+1
            units[j]=change(h,j+1,1)
            return False  # still enumerate multiple-loss alternatives
        return all(locked(change(h,j+1,1),r-1,j+1)
                   for j in range(1,5) if o[j-1])
    os=frontier(lim,ok)
    return units,os

@memo(None)
def fingerprints(c,q):
    # At x^A, record for EACH other block with a sensitive direction
    # (its size r, its number h of such directions), as a multiset.
    atoms=[(r,h) for r in J for h in range(1,min(r,5-q)+1)
           if c[r-1]>(r==q)]
    out=[]
    def rec(t,start,room):
        out.append(t)
        for k in range(start,len(atoms)):
            r,h=atoms[k]
            if h<=room and sum(rr==r for rr,_ in t)<c[r-1]-(r==q):
                rec(t+((r,h),),k,room-h)
    rec((),0,5-q)
    return out

def run(N):
    cs={c for c in profiles(N) if E(c)}
    trace=[len(cs)]
    while cs:
        keep=set()
        for c in cs:
            left=np.array([(5-j)*c[j-1] for j in range(1,5)]+[0])@W
            for r in range(2,6):
                if not c[r-1]: continue
                us,ms=opts(c,r)
                os=ms+[tuple(int(j==k) for k in range(1,5)) for j,t in us.items()
                       if t in cs and opts(t,j+1)[0].get(r-1)==c]
                if not os: break
                left-=r*c[r-1]*(np.array(os)@W[:4]).min(axis=0)
                if left.min()<0: break
            else: keep.add(c)
        if keep==cs: break
        cs=keep
        trace.append(len(cs))
    print(N,"local exact-cut trace:",trace,flush=True)
    if not cs: return

    eq,ub={},{}
    ed,bd=[],[]
    nc=0
    def col():
        nonlocal nc
        nc+=1
        return nc-1
    def e(row,k,v):
        ed.append((eq.setdefault(row,len(eq)),k,v))
    def b(row,k,v):
        bd.append((ub.setdefault(row,len(ub)),k,v))
    z={}
    point={}
    units={}
    for c in sorted(cs):
        k=z[c]=col()
        b(('norm',),k,1)
        for q in J:
            n=c[q-1]
            if not n: continue
            e(('point',c,q),k,n)
            if q>=2: e(('d',c,q),k,q*n)
            for t in fingerprints(c,q):
                p=point[c,q,t]=col()
                e(('point',c,q),p,-1)
                if q>=2: b(('shrink',c,q,t),p,-q)
                cnt=Counter(t)
                for r in J:
                    if r>=2:
                        budget=sum(h*n1 for (r1,h),n1 in cnt.items() if r1==r)
                        if budget: b(('loss',c,r,q),p,-budget)
                    # Ordered block-pair marginals, including zero incidence.
                    base=c[r-1]-(r==q)
                    if not base: continue
                    nonzero=0
                    for h in range(1,min(r,5-q)+1):
                        val=cnt[r,h]
                        if val:
                            e(('pair',c,r,q,h),p,-val)
                            nonzero+=val
                            if r>=2: b(('grow',c,q,t,r,h),p,-h*val)
                    if base>nonzero: e(('pair',c,r,q,0),p,nonzero-base)
        for r in range(2,6):
            if not c[r-1]: continue
            us,ms=opts(c,r)
            for o in ms:
                p=col()
                e(('d',c,r),p,-1)
                for q,v in enumerate(o,1):
                    if v: b(('loss',c,r,q),p,v)
            units.update({(c,r,q):t for q,t in us.items() if t in cs})

    # For D,A of sizes r,q let h count D directions sensitive at x^A,
    # and l count A directions sensitive at x^D. Each ordered pair can
    # contribute at most h exchanges D->A. Its swap has incidences l,h.
    for c in sorted(cs):
        for r in J:
            for q in J:
                if not c[q-1] or c[r-1]<1+(r==q): continue
                for h,l in product(range(min(r,5-q)+1),range(min(q,5-r)+1)):
                    if (r,q,h,l)>(q,r,l,h): continue
                    if r==q==1 and h!=l: continue
                    p=col()
                    for R,Q,H,L in {(r,q,h,l),(q,r,l,h)}:
                        e(('pair',c,R,Q,H),p,1)
                        if R>=2 and H:
                            b(('pairCap',c,R,Q,H,L),p,-H)

    used=set()
    for (c,r,q),t in units.items():
        if units.get((t,q+1,r-1))!=c: continue
        for h,l in product(range(1,min(r,5-q)+1),range(min(q,5-r)+1)):
            key=(c,r,q,h,l)
            # Both endpoints stay fixed. Transferred i leaves h-1
            # sensitive directions in D-i and gives l+1 in A+i.
            rev=(t,q+1,r-1,l+1,h-1)
            if key>rev: continue
            p=col()
            for a,R,Q,H,L in {key,rev}:
                e(('d',a,R),p,-1)
                b(('loss',a,R,Q),p,1)
                b(('pairCap',a,R,Q,H,L),p,1)
                e(('flow',a,R,Q,H),p,-1)
                used.add((a,R,Q,H))

    for c,r,q,h in sorted(used):
        dest=units[c,r,q]
        for t in fingerprints(c,q):
            if (r,h) not in t: continue
            v=list(t)
            v.remove((r,h))
            if h>1: v.append((r-1,h-1))
            u=tuple(sorted(v))
            assert (dest,q+1,u) in point
            p=col()
            e(('flow',c,r,q,h),p,1)
            b(('grow',c,q,t,r,h),p,1)
            b(('shrink',dest,q+1,u),p,1)

    def mat(data,rows):
        i,j,v=zip(*data)
        return coo_matrix((np.array(v,dtype=np.int64),(i,j)),shape=(rows,nc)).tocsr()
    A,U=mat(ed,len(eq)),mat(bd,len(ub))
    rhs=np.zeros(len(ub))
    rhs[ub['norm',]]=1
    print(N,"LP dimensions:",len(eq),len(ub),nc,flush=True)
    sol=linprog(-np.ones(nc),A_eq=A,b_eq=np.zeros(len(eq)),
                A_ub=U,b_ub=rhs,method='highs',options={'time_limit':80})
    if not sol.success:
        print(N,"no verdict:",sol.message,flush=True)
        return
    if sol.fun<-.5:
        print(N,"numerically feasible, profile support:",
              [c for c,k in z.items() if sol.x[k]>1e-8],flush=True)
        return
    for scale in (10**4,10**6,10**8):
        yf=np.rint(-scale*sol.eqlin.marginals)
        wf=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals))
        wf[ub['norm',]]=0
        # Every column has absolute coefficient sum < 1000.
        if max(np.abs(yf).max(),wf.max())>10**14: break
        y,w=yf.astype(np.int64),wf.astype(np.int64)
        slack=A.T@y+U.T@w
        if slack.min()>0:
            print(N,"EXACT exclusion; minimum integer column slack:",slack.min(),flush=True)
            return
    print(N,"numerical exclusion, dual not certified",flush=True)

for N in (60,61):
    run(N)
```
