```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from time import monotonic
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

def paths(A):
    def dfs(p,av):
        v=p[-1]
        if len(p)==5:
            for w in bits(A[v]&av):
                if p[0]<w: yield p+(w,)
            return
        for w in bits(A[v]&av):
            yield from dfs(p+(w,), av&~A[v]&~(1<<w))
    for v in range(len(A)):
        yield from dfs((v,),((1<<len(A))-1)^(1<<v))

def solve(A,ys,h,phase,limit):
    b=len(A); f=b+len(ys); n=f+h; ids=range(n)
    clock=monotonic(); last=1
    def var():
        nonlocal last
        last+=1
        return last
    with Solver(name='g4') as s:
        s.add_clause([1])
        def cl(*xs):
            if 1 not in xs:
                s.add_clause([x for x in xs if x!=-1])
        def conj(lits):
            if -1 in lits: return -1
            L=set(lits)-{1}
            if not L: return 1
            if len(L)==1: return next(iter(L))
            q=var()
            for u in L: cl(-q,u)
            return q
        E=[[-1]*n for _ in ids]
        for i,j in combinations(ids,2):
            x=None
            if j<b: x=(A[i]>>j)&1
            elif j<f and i<b: x=(ys[j-b]>>i)&1
            E[i][j]=E[j][i]=var() if x is None else (1 if x else -1)
        S=[1 if i in (4,5) or b<=i<f else (-1 if i in (1,2) else var()) for i in ids]
        for i in ids:
            cl(-S[i],-E[i][1]); cl(-S[i],-E[i][2])
        for r in ids:
            for c in ids:
                if r==c or S[c]==1 or E[r][c]==-1 or S[r]==-1: continue
                replies=[conj((S[t],E[r][t],-E[c][t])) for t in ids if t!=c and t!=r]
                cl(-S[r],S[c],-E[r][c],*replies)
        # Exact forbidden choices for edges among the prescribed fresh traces.
        for i,j in combinations(range(b,f),2):
            for e in (0,1):
                T=add(add(A,ys[i-b]),ys[j-b]|(e<<b))
                if next(paths(T),None) is not None:
                    cl(-E[i][j] if e else E[i][j])
        s.set_phases([(E[i][j] if phase[j-b]>>i&1 else -E[i][j])
                      for i,j in combinations(range(b,f),2)])
        rounds=0; cuts=0
        while monotonic()-clock<limit:
            s.conf_budget(3000)
            ok=s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT",rounds,cuts,None
            pos={x for x in s.get_model() if x>0}
            H=[sum(1<<j for j in ids if E[i][j] in pos) for i in ids]
            M=sum(1<<i for i in ids if S[i] in pos)
            full=(1<<n)-1
            cc=component(H,0,full)
            if cc!=full: cl(*(E[i][j] for i in bits(cc) for j in bits(full^cc)))
            bans=set()
            for p in paths(H):
                cut=frozenset(lit for i,j in combinations(range(6),2)
                              if abs(lit:=(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]]))!=1)
                bans.add(cut)
            if not bans and cc==full: return "SAT",rounds,cuts,(H,M)
            # If one cut contains another it is redundant.
            use=[]
            for cut in sorted(bans,key=len):
                if len(use)<100 and any(x<=cut for x in use): continue
                cl(*cut); use.append(cut)
            rounds+=1; cuts+=len(use)
    return "timeout",rounds,cuts,None

def certify(H,M,b,ys):
    A=H[:]
    for v in bits(M): A=add(A,A[v])
    n=len(A); full=(1<<n)-1
    assert n<=64
    N=[a|1<<v for v,a in enumerate(A)]
    @lru_cache(None)
    def dil(m):
        u=0
        for i in bits(m): u|=N[i]
        return u
    K=component(A,5,full&~(N[1]|N[2]))
    L=component(A,5,K&~N[3])
    B=K&~L&dil(L)
    W=[K&~m for m in N]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in W))
        D=list(map(dil,W)); T=W[:]
        for c in range(n):
            for d in bits(N[c]): T[c]&=D[d]
        if T==W: break
        W=T
    assert W[3]&32
    for y in bits(B):
        R=N[5]&W[y]
        assert R and not R&~B
        assert all(N[r]&W[z] for r in bits(R) for z in bits(L))
    replies=N[5]&W[4]
    assert all(replies&(1<<(b+j)) for j in range(len(ys)))
    p6=sum(1 for _ in paths(A))
    print("order/edges/P6",n,sum(a.bit_count() for a in A)//2,p6,
          "guarded",hist,"all first replies to 4",list(bits(replies)),flush=True)
    assert p6==0 and component(A,0,full)==full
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
                F=T.swapaxes(0,ax)
                T=np.stack([np.bitwise_and.reduce(F[list(bits(u))],axis=0)
                            for u in N]).swapaxes(0,ax)
            T&=V
            if np.array_equal(T,V): break
            V=T
        print("unrestricted",k,hist,"nonempty openings",np.count_nonzero(V[I]),"/",len(I[0]),flush=True)

for name,pins,ys,phase in [
    ('empty',[42,64,164,146,137,0],
     [552,809,873,937,1001,1896,1897,2025,3049,3945,4073],
     [552,809,873,937,1001,10088,1897,2025,134121,3945,4073]),
    ('even',[42,85,242,489,0],
     [169,424,425,488,489,681,936,937,1000,1001,1513,2025],
     [169,424,425,488,489,681,936,937,1000,1001,1513,2025])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    for h in range(5):
        status,rounds,cuts,result=solve(A,ys,h,phase,20)
        print(name,"helpers",h,"full trace set carrier template",status,
              "P6 refinement rounds/cuts",rounds,cuts,flush=True)
        if result is None: continue
        H,M=result
        print("append after core",[H[i]&((1<<i)-1) for i in range(len(A),len(H))],
              "then add one false twin for each of",list(bits(M)),flush=True)
        certify(H,M,len(A),ys)
        break
```
