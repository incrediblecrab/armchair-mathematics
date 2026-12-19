```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

def graph(n, edges):
    a = [0]*n
    for i,j in edges:
        a[i] |= 1<<j
        a[j] |= 1<<i
    return a

def enc(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(combinations(q,2)))

def bm(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

E=list(combinations(range(4),2))
O=[tuple(j for j in range(4) if j!=i) for i in range(4)]
cores={
 'P4':[(0,1),(1,2),(2,3)], 'claw':[(0,1),(0,2),(0,3)],
 'C4':[(0,1),(1,2),(2,3),(3,0)], 'paw':[(0,1),(1,2),(2,0),(0,3)],
 'diamond':E[:-1], 'K4':E}
F6=set()
F5=np.zeros((1024,32),bool)
F4=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=graph(6,zip(p,p[1:]))
    F6.add(enc(a,range(6)))
    F5[enc(a,range(5)),a[5]&31]=1
    F4[(a[4]>>5)&1,enc(a,range(4)),a[4]&15,a[5]&15]=1

ALL=np.arange(512)
tr=ALL&255
col=np.array([{1:0,2:1,4:2,8:3}.get(int(t&15),-1) for t in tr])
marked=(ALL>=256)
legal=(tr&15!=0)&(~marked|(col>=0))
proj={q:sum(((tr>>x)&1)<<i for i,x in enumerate(q))
      for k in (4,5) for q in combinations(range(8),k)}
swapH=np.zeros((64,512),int)
for h,t in product(range(64),range(512)):
    g=h
    if col[t]>=0:
        for i,(v,w) in enumerate(E):
            if col[t] in (v,w):
                g=(g&~(1<<i))|(((t>>(4+v+w-col[t]))&1)<<i)
    swapH[h,t]=g

def fixedgame(board,pin,allowed):
    b=len(pin)
    C=list(combinations_with_replacement(range(b),3))
    ix={c:i for i,c in enumerate(C)}
    step=[list(bits(pin[i]|1<<i)) for i in range(b)]
    moves=[sorted({ix[tuple(sorted(t))] for t in product(*(step[i] for i in c))})
           for c in C]
    closed=[m|1<<i for i,m in enumerate(board)]
    full=(1<<len(board))-1
    L=[full&~(closed[i]|closed[j]|closed[k]) for i,j,k in C]
    for i,o in enumerate(O): L[ix[o]] &= allowed[i]
    while True:
        pre={}
        for m in set(L):
            v=0
            for j in bits(m): v|=closed[j]
            pre[m]=v
        reach=[pre[m] for m in L]
        U=[]
        for i,js in enumerate(moves):
            w=L[i]
            for j in js:
                w &= reach[j]
                if not w: break
            U.append(w)
        if U==L: return [L[ix[o]] for o in O]
        L=U

def run(name,core):
    OK=np.zeros((64,512),bool)
    H=np.zeros(64,bool)
    base={}
    aut=[p for p in permutations(range(4))
         if enc(graph(4,core),p)==enc(graph(4,core),range(4))]
    maps=[]
    for p in aut:
        hh=np.array([enc(graph(4,[e for j,e in enumerate(E) if h>>j&1]),p)
                     for h in range(64)])
        tt=(ALL&256)|sum(((tr>>p[i])&1)<<i | ((tr>>(4+p[i]))&1)<<(4+i)
                          for i in range(4))
        maps.append((hh,tt))
    for h in range(64):
        if any(hh[h]<h for hh,_ in maps): continue
        a=graph(8,core+[(i,4+i) for i in range(4)]
                +[(4+x,4+y) for j,(x,y) in enumerate(E) if h>>j&1])
        if any(enc(a,q) in F6 for q in combinations(range(8),6)): continue
        assert sorted((a[4+i]>>4).bit_count() for i in range(4))!=[1]*4
        ok=legal.copy()
        for q in combinations(range(8),5): ok &= ~F5[enc(a,q),proj[q]]
        T=ALL[ok]
        pair=np.ones((2,len(T),len(T)),bool)
        for q in combinations(range(8),4):
            t=proj[q][T]
            pair &= ~F4[:,enc(a,q),t[:,None],t[None,:]]
        base[h]=(a,T,pair)
        for hh,tt in maps:
            H[hh[h]]=1
            OK[hh[h],tt[T]]=1
    print(name,'initial (transversals,one-extra marked/unmarked types):',
          int(H.sum()),int(OK[:,256:].sum()),int(OK[:,:256].sum()),flush=True)
    for it in range(32):
        NH=H.copy()
        NOK=OK.copy()
        for h,(a,T0,pair) in base.items():
            if not H[h]: continue
            ii=np.flatnonzero(OK[h,T0])
            T=T0[ii]
            P=pair[:,ii[:,None],ii[None,:]].copy()
            # When a marked extra replaces the pin of its color, every
            # second extra must still be an admissible one-extra extension.
            for c in range(4):
                jj=np.flatnonzero(marked[T]&(col[T]==c))
                hs=swapH[h,T[jj]]
                for e in range(2):
                    t2=(T & ~(1<<(4+c))) | (e<<(4+c))
                    yes=OK[hs[:,None],t2[None,:]]
                    P[e,jj,:] &= yes
                    P[e,:,jj] = P[e,:,jj] & yes
            n=len(T)
            board=a.copy()
            for v in range(8):
                board[v] |= bm((T>>v)&1)<<8
            board += [int(t&255)|(bm(row)<<8) for t,row in zip(T,P[1])]
            sets=[(1<<(4+i))|(bm(marked[T]&(col[T]==i))<<8) for i in range(4)]
            def prune(sets):
                while True:
                    z=[sum(1<<v for v in bits(m)
                           if all(i==j or board[v]&target for j,target in enumerate(sets)))
                       for i,m in enumerate(sets)]
                    if z==sets: return z
                    sets=z
            sets=prune(sets)
            L=fixedgame(board,a,sets)
            good=all(L[i] & (1<<(4+i)) for i in range(4))
            ok=np.zeros(512,bool)
            if good:
                # A vertex cannot exist unless compatible marked witnesses
                # survive for every pin even conditional on its presence.
                compat=P.any(axis=0)
                for j,t in enumerate(T):
                    if marked[t] and not (L[col[t]]>>(8+j)&1): continue
                    cm=255 | ((bm(compat[j])|(1<<j))<<8)
                    ss=prune([x&cm for x in L])
                    if not all(ss[i] & (1<<(4+i)) for i in range(4)): continue
                    if marked[t]:
                        c=col[t]
                        if not ss[c]>>(8+j)&1: continue
                        # In the swapped transversal the old pin is a marked
                        # extra of known type, including its edge to t.
                        back=256|a[4+c]|(((int(t)>>(4+c))&1)<<(4+c))
                        if not OK[swapH[h,t],back]: continue
                    ok[t]=1
            for hh,tt in maps:
                NH[hh[h]] &= good
                NOK[hh[h],tt] &= ok
        if np.array_equal(NH,H) and np.array_equal(NOK,OK): break
        H,OK=NH,NOK
        print(' round',it+1,':',int(H.sum()),int(OK[:,256:].sum()),
              int(OK[:,:256].sum()),flush=True)
    print(' surviving transversal orbit reps:',[h for h in base if H[h]],flush=True)

for name,core in cores.items():
    run(name,core)
```
