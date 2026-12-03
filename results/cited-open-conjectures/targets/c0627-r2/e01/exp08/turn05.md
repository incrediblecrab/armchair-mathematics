```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import deque
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# At q=9, the K5 maxima from turn 4 reduce the whole bridge problem
# to four universal K7 tests. For left lengths 18..48,49..56,57..60,
# 61..68 use left totals 0,4,6,10. For 69..80 use left total 12:
# a K7 of length 106 has a K6 of length >=ceil(5*106/7)=76, and
# turn 3 guarantees total 10 there. The bridge need never be selected
# if all four universal tests below pass.
E = list(combinations(range(7), 2))
V = ((np.arange(128)[:, None] >> np.arange(7)) & 1).astype(np.int32)
A = np.array([[int(v in e) for e in E] for v in range(7)], dtype=np.int32)
F = np.vstack((-A, A, A[:-1]-A[1:])).astype(np.int64)
edge_inside = ((V @ A) == 2).astype(np.int32)
edge_outside = edge_inside[::-1].copy()
edge_neither_or_one = 1-edge_inside
ALL = (1 << 21)-1

@lru_cache(None)
def parts(r):
    if not r:
        return [()]
    bit = r & -r
    out = []
    for p in parts(r ^ bit):
        out.append((bit,) + p)
        for j in range(len(p)):
            out.append(p[:j] + (p[j] | bit,) + p[j+1:])
    return out

@lru_cache(None)
def inside_edges(m):
    return sum(1 << i for i,(u,v) in enumerate(E) if (m>>u)&(m>>v)&1)

coarse = np.array(list(combinations_with_replacement(range(6),7)), dtype=np.int32)
all_h = np.array(list(product(range(6),repeat=7)), dtype=np.int8)
end = monotonic()+265

def run(L, t, stop):
    # A row assumes the listed blocks are the components of R=V\(S U T).
    # All cross-block edges have capacity zero. We need not assume any
    # lower bound on edges within a block. This only enlarges the LP boxes.
    svec, tvec, rvec, top, num, blocks = [], [], [], [], [], []
    gids = {}
    for r in range(128):
        for p in parts(r):
            forbidden = inside_edges(r) ^ sum(inside_edges(m) for m in p)
            mask = ALL ^ forbidden
            if 8*mask.bit_count() < L:
                continue
            idx = gids.setdefault(mask,len(gids))
            rem = 127 ^ r
            s = rem
            while True:
                svec.append(s); tvec.append(rem ^ s); rvec.append(r); top.append(idx)
                num.append(len(p)); blocks.append(p)
                if s==0:
                    break
                s=(s-1)&rem
    S,T,R,G,nc = [np.array(x,dtype=np.int32) for x in (svec,tvec,rvec,top,num)]
    avail = ((np.array(list(gids))[:,None] >> np.arange(21)) & 1).astype(np.int32)
    n0 = avail @ edge_outside.T
    n01 = avail @ edge_neither_or_one.T
    mindegsub = np.maximum(0,L-8*n0) + np.maximum(0,L-8*n01)
    # b=d(T)-e(S,T) is the edge-capacity part of Tutte's slack.
    dt = V[T] @ A
    ds = V[S] @ A
    dr = V[R] @ A
    w = dt - ((dt==1)&(ds==1))
    sel = avail[G].astype(bool)
    groups = (S,T,R)
    npart=len(S)
    zeroT = np.flatnonzero(T==0)
    zero_blocks = np.zeros((len(zeroT),7),dtype=np.int32)
    for i,j in enumerate(zeroT):
        zero_blocks[i,:len(blocks[j])] = blocks[j]
    # Fast rigorous lower bounds on b: choose degree multipliers constant
    # on S,T,R and greedily fill the cheapest allowed edges to length L.
    duals = []
    for a in product((-1,0,1),repeat=3):
        if 0 not in a:
            continue
        cost = w-a[0]*ds-a[1]*dt-a[2]*dr
        cost = np.sort(np.where(sel,cost,50),axis=1)
        base = 8*cost[:,:L//8].sum(axis=1,dtype=np.int32)
        if L%8:
            base += (L%8)*cost[:,L//8]
        duals.append((a,base))
    hs = all_h[all_h.sum(axis=1)==t].astype(np.int32)
    h2 = (hs**2).sum(axis=1)
    # LP is only a multiplier generator. The accepted bound is recomputed
    # in integer arithmetic, even if the numerical optimizer is inaccurate.
    soft = np.hstack((F,-np.eye(len(F),dtype=int)))
    eq = np.array([[1]*21+[0]*len(F)])
    bounds_by_graph = [list(zip(np.zeros(21,dtype=int),8*row))+[(0,None)]*len(F)
                       for row in avail]
    lpcount=0
    def rigorous_lp(i,rhs):
        nonlocal lpcount
        lpcount+=1
        res=linprog(np.r_[w[i],np.full(len(F),500)],A_ub=soft,b_ub=rhs,
                    A_eq=eq,b_eq=[L],bounds=bounds_by_graph[G[i]],method="highs")
        if not res.success:
            raise RuntimeError(res.message)
        den=4096
        lam=np.maximum(0,np.rint(-den*res.ineqlin.marginals).astype(np.int64))
        c=np.sort((den*w[i]+lam@F)[sel[i]])
        lb=8*sum(map(int,c[:L//8]))-int(lam@rhs)
        if L%8:
            lb+=(L%8)*int(c[L//8])
        return -((-lb)//den)

    def test(lo,hi):
        l=V@lo; u=V@hi
        l,u=np.maximum(l,2*L-u[::-1]),np.minimum(u,2*L-l[::-1])
        possible=(mindegsub<=u).all(axis=1)
        if np.any(l>u) or not possible[gids[ALL]]:
            return True
        lb=np.full(npart,-100000,dtype=np.int32)
        for a,b in duals:
            y=b.copy()
            for v,m in zip(a,groups):
                if v==1:
                    y+=l[m]
                elif v==-1:
                    y-=u[m]
            np.maximum(lb,y,out=lb)
        lb[~possible[G]]=100000
        mask=np.flatnonzero((hs <= (lo//9)).all(axis=1))
        if not len(mask):
            return False
        # Nearest proportional quotient profile first. A proof may use
        # any one profile, so stopping after 32 only loses completeness.
        center=(lo+hi)*(t/(4*L))
        scores=h2[mask]-2*(hs[mask]*center).sum(axis=1)
        order=mask[np.argsort(scores,kind="stable")[:32]]
        done_lp=set()
        rhs=np.r_[-lo,hi,np.zeros(6,dtype=np.int32)]
        for idx in order:
            h=hs[idx]; sub=V@h
            # tau<=nc. Slack has tau's parity, so >=max(0,nc-1)
            # suffices. For T empty the odd components are known exactly.
            need=9*(sub[T]-sub[S])+np.maximum(0,nc-1)
            tau=(sub[zero_blocks]&1).sum(axis=1)
            need[zeroT]=9*(sub[T[zeroT]]-sub[S[zeroT]])+np.maximum(0,tau-1)
            bad=np.flatnonzero(lb<need)
            if not len(bad):
                return True
            if any(i in done_lp for i in bad):
                continue
            for i in bad[np.argsort((lb-need)[bad],kind="stable")]:
                lb[i]=max(lb[i],rigorous_lp(i,rhs))
                done_lp.add(i)
                if lb[i]<need[i]:
                    break
            else:
                return True
        return False

    Q=deque()
    for a in coarse:
        lo=9*a; hi=np.minimum(48,lo+8)
        if lo.sum()<=2*L<=hi.sum():
            Q.append((lo,hi,0))
    ncoarse=len(Q)
    visited=proved=unresolved=0
    first=None
    while Q and monotonic()<stop:
        lo,hi,depth=Q.popleft()
        for j in range(7):
            lo=np.maximum.accumulate(np.maximum(lo,2*L-int(hi.sum())+hi))
            hi=np.minimum.accumulate(np.minimum(hi,2*L-int(lo.sum())+lo)[::-1])[::-1]
            if np.any(lo>hi):
                break
        visited+=1
        if np.any(lo>hi) or test(lo,hi):
            proved+=1
            continue
        width=hi-lo
        if not width.any():
            unresolved+=1
            if first is None:
                first=lo.tolist()
            continue
        j=int(np.argmax(width)); mid=(int(lo[j])+int(hi[j]))//2
        a=hi.copy(); a[j]=mid
        b=lo.copy(); b[j]=mid+1
        Q.append((lo.copy(),a,depth+1)); Q.append((b,hi.copy(),depth+1))
    ok=not Q and not unresolved
    print("K7", "L",L,"quotient total",t,"ALL" if ok else "PARTIAL",
          "initial sorted degree boxes",ncoarse,"visited",visited,
          "certified leaves",proved,"queued",len(Q),"unresolved singletons",unresolved,
          "first unresolved degree sequence",first,"LP multipliers checked",lpcount,
          "Tutte rows",npart,flush=True)
    return ok

answers=[]
for j,(L,t) in enumerate([(138,22),(130,18),(126,16),(118,12)]):
    now=monotonic()
    answers.append(run(L,t,now+(end-now)/(4-j)))
print("all threshold bridge capacities at q=9 certified without bridge:",all(answers))
```
