```python
from itertools import combinations
from collections import Counter
import numpy as np

def add(A,m):
    n=len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def build(ms):
    A=()
    for m in ms:
        A=add(A,m)
    return A

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def p6count(A):
    def dfs(i,avail,k):
        s=A[i]&avail
        if k==5:
            return s.bit_count()
        return sum(dfs(j,avail&~s,k+1) for j in bits(s))
    U=(1<<len(A))-1
    return sum(dfs(i,U^(1<<i),1) for i in range(len(A)))//2

def rooted(A,M,escape):
    # Robber confined to H until it reaches ANY unguarded gateway, at
    # which point it wins immediately in the escape game. Only one
    # representative per present gateway type is available to the cops.
    h=len(A)
    g=A
    for j,m in enumerate(M):
        g=add(g,m|(((1<<j)-1)<<h))
    g=add(g,((1<<len(M))-1)<<h)
    n=len(g)
    v=n-1
    U=(1<<h)-1
    N=np.array([a|(1<<i) for i,a in enumerate(g)],dtype=np.uint32)
    R=U if escape else (1<<n)-1
    W=R&~(N[:,None,None]|N[None,:,None]|N[None,None,:])
    L=[list(bits(int(m))) for m in N]
    d=max(map(len,L))
    J=np.array([s+[s[0]]*(d-len(s)) for s in L])
    esc=np.zeros_like(W)
    if escape:
        for j,m in enumerate(M):
            # A cop at a representative need not guard another gateway of
            # that same type. Do not rely on any edges within a type.
            nonguard=np.array([not ((g[h+j]>>i)&1) for i in range(n)])
            esc[np.ix_(nonguard,nonguard,nonguard)] |= np.uint32(m)
    tables=[]
    for off in range(0,R.bit_length(),8):
        k=min(8,R.bit_length()-off)
        T=np.empty(1<<k,np.uint32)
        T[0]=0
        for i in range(k):
            T[1<<i:2<<i]=T[:1<<i]|(int(N[off+i])&R)
        tables.append(T)
    hist=[]
    while True:
        hist.append(int(W[v,v,v]).bit_count())
        if not hist[-1]:
            return hist
        E=esc.copy()
        for j,T in enumerate(tables):
            E|=T[(W>>(8*j))&255]
        for j in range(3):
            E=np.bitwise_and.reduce(np.take(E,J,axis=j),axis=j+1)
        V=E&W
        if np.array_equal(V,W):
            return hist
        W=V

for name,A,L in [
    ('12',build((0,1,2,4,8,21,41,50,192,283,397,342)),
     [277,298,708,1106,2185,3616]),
    ('II',build((0,1,2,4,8,17,42,82,100,73,896,1590,1307,1197,9298,5220,3145)),
     [1066,1109,14400,51593,86692,107282])]:
    h=len(A)
    for k in range(1,7):
        counts=Counter()
        first_fail=None
        hardest=None
        for M in combinations(L,k):
            g=A
            for j,m in enumerate(M):
                g=add(g,m|(((1<<j)-1)<<h))
            g=add(g,((1<<k)-1)<<h)
            if p6count(g):
                counts['impossible']+=1
                continue
            tr=rooted(A,M,True)
            if not tr[-1]:
                counts['no-escape winning depth '+str(len(tr)-1)]+=1
                if hardest is None or len(tr)>len(hardest[1]):
                    hardest=M,tr
            else:
                tr0=rooted(A,M,False)
                counts['escape survives; quotient three-cop win' if not tr0[-1]
                       else 'unrestricted survives from vvv']+=1
                if first_fail is None:
                    first_fail=M,tr,tr0
        print(name,k,dict(counts),'hardest no-escape',hardest,
              'first escape survivor',first_fail,flush=True)
```
