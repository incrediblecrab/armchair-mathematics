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
    f=S=(1<<r)&M
    while f:
        nb=0
        for v in bits(f): nb|=A[v]
        f=nb&M&~S
        S|=f
    return S

def paths(A):
    def dfs(p,av):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        v=p[-1]
        for w in bits(A[v]&av):
            yield from dfs(p+(w,),av&~A[v]&~(1<<w))
    for i in range(len(A)):
        yield from dfs((i,),((1<<len(A))-1)^(1<<i))

@lru_cache(None)
def bad(k,code):
    U=[0]*k
    for bit,(i,j) in enumerate(combinations(range(k),2)):
        if code>>bit&1:
            U[i]|=1<<j
            U[j]|=1<<i
    def fill(H,tail):
        if len(H)==6:
            if sorted(a.bit_count() for a in H)==[1,1,2,2,2,2] and component(H,0,63)==63:
                yield tail
        else:
            for m in range(1<<len(H)):
                yield from fill(add(H,m),tail+(m,))
    return list(fill(U,()))

def local_bans(H):
    for k in (5,4):
        for vs in combinations(range(len(H)),k):
            code=sum(((H[i]>>j)&1)<<p for p,(i,j) in enumerate(combinations(vs,2)))
            for patt in bad(k,code):
                yield vs,patt

def solve(H,rp,h,bans):
    b=len(H); n=b+h; full=(1<<n)-1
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
            E[i][j]=E[j][i]=var() if j>=b else (1 if H[i]>>j&1 else -1)
        for vs,patt in bans:
            for ns in combinations(range(b,n),len(patt)):
                clause=[]
                for l,(v,m) in enumerate(zip(ns,patt)):
                    for j,u in enumerate(vs+ns[:l]):
                        clause.append(-E[v][u] if m>>j&1 else E[v][u])
                s.add_clause(clause)
        for a in range(b,n-1):
            pref=1
            for i in reversed(range(b)):
                x,y=E[a][i],E[a+1][i]
                cl(-pref,x,-y)
                q=var()
                cl(-pref,x,y,q); cl(-pref,-x,-y,q)
                pref=q
        W={}
        for c in range(n):
            for r in range(n):
                guards=[E[u][r] for u in (1,2,c)]
                if 1 in guards: continue
                W[c,r]=w=var()
                for a in guards: cl(-w,-a)
        cl(W[3,5]); cl(W[4,rp])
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
        while s.solve():
            pos={x for x in s.get_model() if x>0}
            A=[sum(1<<j for j in range(n) if i!=j and E[i][j] in pos) for i in range(n)]
            cc=component(A,0,full)
            if cc!=full: cl(*(E[i][j] for i in bits(cc) for j in bits(full^cc)))
            P=list(paths(A))
            if not P and cc==full: return A
            for p in P:
                cl(*[(-E[i][j] if v==u+1 else E[i][j])
                     for u,i in enumerate(p) for v,j in enumerate(p) if u<v])
    return None

def certify(A,rp):
    n=len(A); full=(1<<n)-1
    N=[a|1<<i for i,a in enumerate(A)]
    @lru_cache(None)
    def dil(m):
        out=0
        for v in bits(m): out|=N[v]
        return out
    K=component(A,5,full&~(N[1]|N[2]))
    L=component(A,5,K&~N[3])
    B=K&dil(L)&~L
    W=[K&~m for m in N]
    while True:
        D=list(map(dil,W)); T=W[:]
        for c in range(n):
            for d in bits(N[c]): T[c]&=D[d]
        if W==T: break
        W=T
    assert W[3]&32 and W[4]&N[5]&(1<<rp)
    for y in bits(B):
        R=N[5]&W[y]
        assert R and not R&~B
        assert all(N[t]&W[z] for t in bits(R) for z in bits(L))
    p6=sum(1 for _ in paths(A))
    assert p6==0 and component(A,0,full)==full
    gs=sum(m.bit_count() for m in W)
    rows=np.array(N,dtype=np.uint64)
    def fp(k):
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
            D=np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
            for ax in range(k):
                M=D.swapaxes(0,ax)
                D=np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                            for u in N]).swapaxes(0,ax)
            T=V&D
            if np.array_equal(T,V): break
            V=T
        return hist,bool(np.all(V[I]!=0))
    result=[fp(k) for k in (1,2,3)]
    cn=next((k for k,(_,ev) in enumerate(result,1) if not ev),4)
    return gs,p6,cn,result[-1][0]

cases=[
    ('empty',[42,64,164,146,137,0],
     [552,616,681,745,809,873,937,1001,1896,1897,2025,2921,3049,3945,4073]),
    ('even',[42,85,242,489,0],
     [None,169,233,424,425,488,489,681,745,936,937,1000,1001,1513,2025])]
for name,pins,ys in cases:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    print(name,"trace (None=old pin 9), minimum order, helper masks, "
          "(guarded states,P6,c,unrestricted triple history)",flush=True)
    for y in ys:
        H=A if y is None else add(A,y)
        rp=9 if y is None else len(A)
        bans=list(local_bans(H))
        for h in range(4):
            J=solve(H,rp,h,bans)
            if J is not None:
                helper=[J[i]&((1<<i)-1) for i in range(len(H),len(J))]
                print(y,len(J),helper,certify(J,rp),flush=True)
                break
        else:
            print(y,"UNSAT through order",len(H)+3,flush=True)
```
