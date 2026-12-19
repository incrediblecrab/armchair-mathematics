```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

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

def paths(maybe,must):
    def dfs(p,av):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        v=p[-1]
        for w in bits(maybe[v]&av):
            yield from dfs(p+(w,), av&~must[v]&~(1<<w))
    for v in range(len(maybe)):
        yield from dfs((v,),((1<<len(maybe))-1)^(1<<v))

def solve(A,h):
    b=len(A); n=b+h; full=(1<<n)-1
    # In a P6-free extension 4 is complete to L. No old vertex other
    # than 5 both sees 4 and avoids the three closed cop neighborhoods.
    eligible=A[4]&~(14|A[1]|A[2]|A[3])
    assert eligible==32
    Q=(5,b,b+1,b+2)
    last=1
    def var():
        nonlocal last
        last+=1
        return last
    with Solver(name='g4') as s:
        s.add_clause([1])
        def cl(*xs):
            if 1 not in xs: s.add_clause([x for x in xs if x!=-1])
        E=[[1]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            u=None
            if j<b: u=bool(A[i]&(1<<j))
            elif i in Q and j in Q:
                u=(Q.index(i)-Q.index(j))%4 in (1,3)
            elif j in Q and i in (1,2,3,4):
                u=i==4
            E[i][j]=E[j][i]=var() if u is None else (1 if u else -1)
        for t in range(n):
            if t not in Q:
                for z in Q: cl(-E[z][t],E[1][t],E[2][t],E[3][t])
        W={}
        for c in range(n):
            for r in range(n):
                guards=[E[u][r] for u in (1,2,c)]
                if 1 not in guards:
                    W[c,r]=w=var()
                    for a in guards: cl(-w,-a)
        cl(W[3,5])
        for i,z in enumerate(Q): cl(W[z,Q[(i+2)%4]])
        D={}
        for (c,r),w in W.items():
            for d in range(n):
                if c==d or E[c][d]==-1: continue
                if (d,r) not in D:
                    replies=[]
                    for t in range(n):
                        wt=W.get((d,t))
                        if wt is None or E[r][t]==-1: continue
                        if E[r][t]==1: replies.append(wt)
                        else:
                            q=var()
                            cl(-q,wt); cl(-q,E[r][t])
                            replies.append(q)
                    D[d,r]=q=var()
                    cl(-q,*replies)
                cl(-w,-E[c][d],D[d,r])
        maybe=[sum(1<<j for j in range(n) if i!=j and E[i][j]!=-1) for i in range(n)]
        must=[sum(1<<j for j in range(n) if i!=j and E[i][j]==1) for i in range(n)]
        bans=set()
        for p in paths(maybe,must):
            clause=tuple(sorted(x for i,j in combinations(range(6),2)
                                if abs(x:=(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]]))!=1))
            bans.add(clause)
        for xs in bans: cl(*xs)
        while s.solve():
            pos={x for x in s.get_model() if x>0}
            H=[sum(1<<j for j in range(n) if i!=j and E[i][j] in pos) for i in range(n)]
            cc=component(H,0,full)
            if cc==full: return H,Q
            cl(*(E[i][j] for i in bits(cc) for j in bits(full^cc)))
    return None

def certify(H,Q):
    n=len(H); full=(1<<n)-1
    N=[a|1<<i for i,a in enumerate(H)]
    @lru_cache(None)
    def dil(m):
        u=0
        for v in bits(m): u|=N[v]
        return u
    K=component(H,5,full&~(N[1]|N[2]))
    L=component(H,5,K&~N[3])
    B=K&dil(L)&~L
    assert L==sum(1<<z for z in Q)
    W=[K&~m for m in N]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D=list(map(dil,W)); T=W[:]
        for c in range(n):
            for d in bits(N[c]): T[c]&=D[d]
        if W==T: break
        W=T
    assert W[3]&32
    print("P6",sum(1 for _ in paths(H,H)),"edges",sum(m.bit_count() for m in H)//2,
          "guarded",hist,"K,L,boundary",*[list(bits(m)) for m in (K,L,B)])
    for y in bits(B):
        R=N[5]&W[y]
        assert R and not R&~B
        for r in bits(R):
            options=[N[r]&W[z] for z in Q]
            assert all(m&(1<<Q[(i+2)%4]) for i,m in enumerate(options))
            print("  boundary",y,"fixed reply",r,"then replies in cyclic z order",
                  [list(bits(m)) for m in options])
    rows=np.array(N,dtype=np.uint64)
    for k in (1,2,3):
        V=np.full((n,)*k,np.uint64(full))
        for ax in range(k):
            sh=[1]*k; sh[ax]=n
            V&=~rows.reshape(sh)
        I=tuple(map(np.array,zip(*combinations_with_replacement(range(n),k))))
        hist=[]
        while True:
            hist.append(sum(int(x).bit_count() for x in V[I]))
            if not hist[-1]: break
            vals,inv=np.unique(V,return_inverse=True)
            T=np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
            for ax in range(k):
                M=T.swapaxes(0,ax)
                T=np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                            for u in N]).swapaxes(0,ax)
            T&=V
            if np.array_equal(T,V): break
            V=T
        print("  unrestricted",k,hist,"nonempty openings",
              np.count_nonzero(V[I]),"/",len(I[0]),flush=True)

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    for h in range(3,7):
        ans=solve(A,h)
        if ans is None:
            print(name,len(A)+h,"UNSAT for L=C4 with all four opposite replies surviving",flush=True)
            continue
        H,Q=ans
        print(name,len(H),"SAT; append",[H[i]&((1<<i)-1) for i in range(len(A),len(H))],
              "L in cyclic order",Q,flush=True)
        certify(H,Q)
        break
```
