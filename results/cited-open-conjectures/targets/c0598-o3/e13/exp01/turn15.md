```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def add(A,m):
    return [a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A)]+[m]

def component(A,r,M):
    S=F=M&(1<<r)
    while F:
        nb=0
        for v in bits(F): nb|=A[v]
        F=nb&M&~S
        S|=F
    return S

def ispath(A):
    return sorted(m.bit_count() for m in A)==[1,1,2,2,2,2] and component(A,0,63)==63

@lru_cache(None)
def bans(k,code):
    A=[0]*k
    for bit,(i,j) in enumerate(combinations(range(k),2)):
        if code>>bit&1:
            A[i]|=1<<j
            A[j]|=1<<i
    if k==5:
        return [m for m in range(32) if ispath(add(A,m))]
    return [(m,t) for m in range(16) for t in range(16) if ispath(add(add(A,m),t))]

def local(A,k):
    for vs in combinations(range(len(A)),k):
        code=sum(((A[i]>>j)&1)<<p for p,(i,j) in enumerate(combinations(vs,2)))
        no=bans(k,code)
        if no: yield vs,no

def pairs(A):
    b=len(A)
    pool=list(range(1<<(b-1),1<<b))
    for vs,no in local(A,5):
        S=sum(1<<v for v in vs)
        bad={sum(1<<vs[j] for j in bits(p)) for p in no}
        pool=[m for m in pool if m&S not in bad]
    poss=[(1<<len(pool))-1]*len(pool)
    for vs,no in local(A,4):
        pats=[sum(((m>>v)&1)<<p for p,v in enumerate(vs)) for m in pool]
        groups=[0]*16
        for i,p in enumerate(pats): groups[p]|=1<<i
        bad=[0]*16
        for p,q in no: bad[p]|=groups[q]
        for j,p in enumerate(pats): poss[j]&=~bad[p]
    for i,m in enumerate(pool):
        for j in bits(poss[i]&~((1<<i)-1)):
            yield m,pool[j]

def cycles(A):
    def dfs(p,av):
        v=p[-1]; cand=A[v]&av
        if len(p)==5:
            for w in bits(cand&A[p[0]]):
                if p[1]<w: yield p+(w,)
            return
        if len(p)>1: cand&=~A[p[0]]
        for w in bits(cand):
            yield from dfs(p+(w,),av&~(1<<w)&(~A[v] if len(p)>1 else -1))
    for v in range(len(A)):
        yield from dfs((v,),((1<<len(A))-1)^((2<<v)-1))

def fixed(N,a,b):
    safe=((1<<len(N))-1)&~(N[a]|N[b])
    W=[safe&~m for m in N]
    def dil(m):
        d=0
        for v in bits(m): d|=N[v]
        return d
    while True:
        D=list(map(dil,W)); T=W[:]
        for c in range(len(N)):
            for d in bits(N[c]): T[c]&=D[d]
        if W==T: return W
        W=T

def evaluate(A,cs,nbase):
    N=[m|1<<v for v,m in enumerate(A)]
    memo={}
    def safe(a,b,c,r):
        key=tuple(sorted((a,b)))
        if key not in memo: memo[key]=fixed(N,*key)
        return bool(memo[key][c]&(1<<r))
    if not safe(1,2,3,5): return None
    roots={}
    for C in cs:
        for P in (C,C[::-1]):
            for k,v in enumerate(P):
                if v in roots: continue
                q=P[k:]+P[:k]
                if safe(q[1],q[2],q[3],q[5]): roots[v]=q
    return roots

def certify(A):
    n=len(A); full=(1<<n)-1
    def dfs(v,av,k):
        moves=A[v]&av
        if k==1: return moves.bit_count()
        return sum(dfs(w,av&~A[v]&~(1<<w),k-1) for w in bits(moves))
    p6=sum(dfs(v,full^(1<<v),5) for v in range(n))//2
    assert p6==0 and component(A,0,full)==full
    N=[m|1<<v for v,m in enumerate(A)]
    rows=np.array(N,dtype=np.uint64)
    V=np.uint64(full)&~(rows[:,None,None]|rows[None,:,None]|rows[None,None,:])
    I=tuple(map(np.array,zip(*combinations_with_replacement(range(n),3))))
    def dil(m):
        out=0
        for i in bits(m): out|=N[i]
        return out
    hist=[]
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        vals,inv=np.unique(V,return_inverse=True)
        D=np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(3):
            M=D.swapaxes(0,ax)
            D=np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                        for u in N]).swapaxes(0,ax)
        T=V&D
        if np.array_equal(T,V): break
        V=T
    return p6,hist,int(np.count_nonzero(V[I])),len(I[0])

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    b=len(A); n=b+2
    hist=[Counter(),Counter()]
    best=[None,None]
    tested=0
    for m,t in pairs(A):
        H=add(add(A,m),t)
        cs=list(cycles(H))
        if len({v for C in cs for v in C})!=n: continue
        tested+=1
        for dbl in (0,1):
            J=H[:]
            if dbl:
                for v in range(n): J=add(J,J[v])
            # An induced C6 cannot use two false twins. Every cycle in the
            # doubled graph projects to a base cycle, and independent swaps
            # of the two copies make one representative per class sufficient.
            roots=evaluate(J,cs,n)
            if roots is None:
                hist[dbl]['seed fails']+=1
                continue
            nr=len(roots)
            hist[dbl][nr]+=1
            key=(-nr,m,t)
            if best[dbl] is None or key<best[dbl][0]:
                best[dbl]=key,J,sorted(set(range(n))-roots.keys())
    print(name,"two-added-pin graphs covering all vertices by induced C6s",tested)
    for dbl in (0,1):
        print("  double all =",dbl,"root counts conditional on designated seed",dict(hist[dbl]))
        if best[dbl]:
            (neg,m,t),J,miss=best[dbl]
            print("  best traces",m,t,"failed root classes",miss,
                  "P6/triple states/surviving openings/total",certify(J),flush=True)
```
