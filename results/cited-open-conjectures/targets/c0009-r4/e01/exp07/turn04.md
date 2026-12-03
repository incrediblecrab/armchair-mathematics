```python
from functools import lru_cache
from time import monotonic
from pysat.solvers import Glucose4

# Independent base-case check. Cover all reduced profile pairs by boxes.
# Every box carries an actual ten-vertex path, not an endpoint-DP variable.
b, t, a = 5, 8, 10
K = ((0, 2, 5), (0, 3, 5))
n = b*t
def bit(s,x,j):
    return 1 << (3*(s*t+x)+j)

def edge(i,j):
    p,x = divmod(i,t)
    q,y = divmod(j,t)
    if p == q: return ((0,0),)
    if (p,q) == (0,4):
        return tuple((0, bit(0,x,k) | bit(1,7-y,2-k)) for k in range(3))
    if (p,q) == (0,1) or (p,q) == (3,4):
        s,u,v = (0,x,y) if p == 0 else (1,7-y,7-x)
        return tuple((bit(s,u,k),0) for k,r in enumerate(K[s]) if v<=r)
    if q==p+1 and y<=x: return ((0,0),)
    return ()

E = {(i,j):edge(i,j) for i in range(n) for j in range(i+1,n)}
allbits = (1<<48)-1
slot0 = sum(1<<(3*i) for i in range(16))
slot1,slot2 = slot0<<1,slot0<<2
def canon(P,N):
    # Stronger true/false threshold inequalities imply weaker ones.
    P &= ~(((P&(slot1|slot2))>>1) | ((P&slot2)>>2))
    N &= ~(((N&(slot0|slot1))<<1) | ((N&slot0)<<2))
    return P,N

def valid_box(P,N,path):
    assert len(set(path)) == a
    v=sorted(path)
    lohi=tuple(v[k//2] if k%2==0 else v[~(k//2)] for k in range(a))
    hilo=tuple(v[~(k//2)] if k%2==0 else v[k//2] for k in range(a))
    assert path in (lohi,hilo)
    Pc=P|((P&(slot1|slot2))>>1)|((P&slot2)>>2)
    Nc=N|((N&(slot0|slot1))<<1)|((N&slot0)<<2)
    assert not (Pc&Nc)
    for u,v in zip(path,path[1:]):
        assert any(not (p&~Pc or q&~Nc) for p,q in E[min(u,v),max(u,v)])

def witnesses(model):
    usable={ij:[(p,q) for p,q in opts if not (p&~model or q&model)]
            for ij,opts in E.items()}
    found={}
    @lru_cache(None)
    def dp(i,j,m,s):
        if j-i+1<m: return None
        if m==1: return 0,0,(j if s else i,)
        best=dp(i+s,j-1+s,m,s)
        if usable[i,j]:
            sub=dp(i+1-s,j-s,m-1,1-s)
            if sub is not None:
                for p,q in usable[i,j]:
                    P,N=canon(p|sub[0],q|sub[1])
                    if m==a or best is None or (P|N).bit_count() < (best[0]|best[1]).bit_count():
                        path=(j if s else i,)+sub[2]
                        if m==a: found[P,N]=path
                        if best is None or (P|N).bit_count() < (best[0]|best[1]).bit_count():
                            best=P,N,path
        return best
    for i in range(n-a+1): dp(i,n-1,a,0)
    for j in range(a-1,n): dp(0,j,a,1)
    dp.cache_clear()
    return found

def inds(x):
    while x:
        k=x&-x
        yield k.bit_length()
        x-=k

start=monotonic()
boxes={}
done=False
with Glucose4() as sat:
    for row in range(16):
        for j in range(2):
            sat.add_clause([3*row+j+1,-(3*row+j+2)])
    tested=0
    while monotonic()-start<155:
        if not sat.solve():
            done=True
            break
        model=sum(1<<(k-1) for k in sat.get_model() if k>0)
        new=witnesses(model)
        assert new
        tested+=1
        for (P,N),path in new.items():
            if (P,N) in boxes: continue
            valid_box(P,N,path)
            boxes[P,N]=path
            sat.add_clause([-i for i in inds(P)]+list(inds(N)))
print("box search:", "UNSAT" if done else "incomplete",
      "candidate pairs",tested,"verified witness boxes",len(boxes),flush=True)

if done:
    # Check the box union independently of SAT. A node is a set of surviving
    # boxes; stop whenever a whole subcube is covered by one surviving box.
    allboxes=(1<<len(boxes))-1
    allowed=[[0]*4 for _ in range(16)]
    unconstrained=[0]*16
    for h,(P,N) in enumerate(boxes):
        for row in range(16):
            p,q=(P>>(3*row))&7,(N>>(3*row))&7
            if not (p|q): unconstrained[row]|=1<<h
            for digit in range(4):
                z=(1<<digit)-1
                if not(p&~z or q&z): allowed[row][digit]|=1<<h
    rows=sorted(range(16),key=lambda r:unconstrained[r].bit_count())
    free=[allboxes]*17
    for k in reversed(range(16)):
        free[k]=free[k+1]&unconstrained[rows[k]]
    nodes=[0]
    def cover(k,B):
        nodes[0]+=1
        if B&free[k]: return True
        if not B: return False
        if nodes[0]%65536==0 and monotonic()-start>245: raise TimeoutError
        return all(cover(k+1,B&mask) for mask in allowed[rows[k]])
    try:
        assert cover(0,allboxes)
        print("SAT-independent union check: all",4**16,"pairs covered;",
              nodes[0],"tree nodes",flush=True)
    except TimeoutError:
        print("independent union traversal incomplete:",nodes[0],"nodes",flush=True)

# Simple symmetric near-miss, independently counted on the full host.
# Compare the gap to the conjectured cutoff as b increases.
import numpy as np
for b in (5,6,7,8,10):
    t=2*b-2
    n=b*t
    a=2*b
    L=[0,b+1]*(b-1)
    U=[t-1-z for z in reversed(L)]
    def red(i,j):
        p,x=divmod(i,t)
        q,y=divmod(j,t)
        if p==q: return True
        if (p,q)==(0,b-1): return U[y]-L[x]>=b-3
        if q!=p+1: return False
        if p==0: return y<L[x]
        if q==b-1: return x>U[y]
        return y<=x
    B=np.zeros((n,n),dtype=object)
    redmask=[[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            redmask[i][j]=red(i,j)
            B[i,j]=int(not redmask[i][j])
    Z=np.linalg.matrix_power(B,b-1)
    blue=int((Z*B).sum())
    F=[[1]*n for _ in range(n)]
    G=[[1]*n for _ in range(n)]
    counts={}
    for m in range(2,a+2):
        H=[[0]*n for _ in range(n)]
        J=[[0]*n for _ in range(n)]
        for w in range(m-1,n):
            for i in range(n-w):
                j=i+w
                H[i][j]=H[i][j-1]+redmask[i][j]*G[i+1][j]
                J[i][j]=J[i+1][j]+redmask[i][j]*F[i][j-1]
        if m>=a: counts[m]=(sum(row[-1] for row in H),sum(J[0]))
        F,G=H,J
    print("symmetric two-level near-miss:",(a,b),"n",n,
          "red counts by order",counts,"blue cycles",blue,flush=True)
```
