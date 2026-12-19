```python
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter
import numpy as np

# Test whether the two resistant residuals from the stationary-guard
# screen really require that guard to stay, regardless of the graph
# on the other side. Vertices 0..11 form H; vertex 12 is the guard g.
cases = [
    ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(1,8),(1,10),
      (2,7),(2,9),(2,11),(3,4),(3,6),(3,7),(3,10),(4,8),(4,9),
      (4,11),(5,6),(5,9),(5,10),(5,11),(6,7),(6,9),(7,8),(7,11),
      (8,9),(8,10),(10,11)],
     [[1,4,5,7],[2,3,5,8],[2,4,6,10],[0,7,9,10],[0,6,8,11],[1,3,9,11]]),
    ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(1,10),
      (2,8),(2,9),(2,11),(3,4),(3,6),(3,9),(3,11),(4,7),(4,8),
      (4,10),(5,6),(5,8),(5,10),(5,11),(6,7),(6,9),(7,8),(7,11),
      (8,9),(9,10),(10,11)],
     [[2,3,5,7,10],[1,4,5,9,11],[2,3,5,7,10,11],[0,6,8,10,11],
      [0,5,6,8,10,11],[1,4,5,9,10,11]])
]

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def analyze(edges,types,portals,obligations,verify=False):
    # For each type in portals the cops may use one representative.
    # No entrance-entrance adjacency is assumed. The robber can win by
    # exiting H on ANY type in obligations, even if its representative
    # was not made available to the cops. To cover all copies of T, we
    # credit only cops on g or in T, never a cop on one particular copy.
    h=12
    g=h
    n=h+1+len(portals)
    full=(1<<h)-1
    A=[1<<i for i in range(n)]
    def link(i,j):
        A[i]|=1<<j
        A[j]|=1<<i
    for i,j in edges:
        link(i,j)
    for i,k in enumerate(portals,h+1):
        link(g,i)
        for v in bits(types[k]):
            link(i,v)

    ns=[list(bits(a)) for a in A]
    a=np.array([full&~m for m in A],dtype=np.uint16)
    initial=a[:,None,None]&a[None,:,None]&a[None,None,:]
    exits=np.zeros_like(initial)
    for k in obligations:
        t=types[k]
        blind=np.array([not ((t|(1<<g))>>v&1) for v in range(n)],dtype=bool)
        exits |= (blind[:,None,None]&blind[None,:,None]&blind[None,None,:]).astype(np.uint16)*t
    tab=np.zeros(1<<h,dtype=np.uint16)
    for m in range(1,1<<h):
        b=m&-m
        tab[m]=int(tab[m^b])|(A[b.bit_length()-1]&full)

    def advance(s):
        d=tab[s]|exits
        for ax in range(3):
            p=np.moveaxis(d,ax,0)
            d=np.moveaxis(np.stack([np.bitwise_and.reduce(p[l],axis=0) for l in ns]),0,ax)
        return initial&d

    s=initial
    rounds=1
    while True:
        where=np.argwhere(s[g]==0)
        if len(where):
            u,v=map(int,where[0])
            return rounds,(g,u,v),None
        z=advance(s)
        if verify and rounds<=2:
            # Scalar check on independently chosen positions, including
            # stacked cops and positions without g.
            for X in [(0,0,0),(1,2,3),(g,0,7),(g,g,g),(n-1,n-1,4)]:
                mask=full&~(A[X[0]]|A[X[1]]|A[X[2]])
                for i in ns[X[0]]:
                    for j in ns[X[1]]:
                        for k in ns[X[2]]:
                            reply=0
                            for r in range(h):
                                escape=any((types[t]>>r&1) and g not in (i,j,k)
                                           and not (types[t]&((1<<i)|(1<<j)|(1<<k)))
                                           for t in obligations)
                                if escape or A[r]&int(s[i,j,k]):
                                    reply|=1<<r
                            mask&=reply
                assert mask==int(z[X])
        assert np.all((z&s)==z)
        if np.array_equal(s,z):
            return None,None,dict(sorted(Counter(int(s[g,u,v]).bit_count()
                              for u,v in CR(range(n),2)).items()))
        s=z
        rounds+=1

for ci,(edges,ls) in enumerate(cases,1):
    types=[sum(1<<v for v in l) for l in ls]
    fullsupport=(1<<len(types))-1
    out={}
    hist=Counter()
    for support in range(1,fullsupport+1):
        I=list(bits(support))
        rounds,X,counts=analyze(edges,types,I,I,verify=(support==1))
        out[support]=rounds
        hist[(len(I),rounds or 'unresolved')]+=1
        if support==fullsupport:
            print("residual",ci,"all six types: capture bound",rounds,"opening",X,
                  "otherwise safe-start counts with g occupied",counts,flush=True)
    failed={s for s,r in out.items() if r is None}
    minimal=[tuple(bits(s)) for s in sorted(failed)
             if not any(t!=s and t&s==t for t in failed)]
    print("residual",ci,"support results (size, bound in cop turns, number)",
          [(k,r,c) for (k,r),c in hist.items()],
          "total discharged",len(out)-len(failed),"/",len(out),
          "minimal unresolved supports",minimal,flush=True)
    # Stronger uniform strategy: all six exit obligations, but only
    # one confirmed entrance is ever used for cop movement.
    uniform=[]
    for i in range(len(types)):
        rounds,X,_=analyze(edges,types,[i],range(len(types)))
        uniform.append((i,rounds,X))
    print("residual",ci,"one usable entrance against all exit types",uniform,flush=True)
```
