```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

def bm(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def graph(n,E):
    A=[0]*n
    for i,j in E:
        A[i]|=1<<j
        A[j]|=1<<i
    return tuple(A)

def enc(A,q):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(comb(q,2)))

F1=np.zeros((1024,32),bool)
F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=graph(6,zip(p,p[1:]))
    F1[enc(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,enc(a,range(4)),a[4]&15,a[5]&15]=1

@lru_cache(None)
def proj(n,q):
    T=np.arange(1<<n)
    return sum(((T>>i)&1)<<j for j,i in enumerate(q))

@lru_cache(None)
def moves(A):
    C=list(cwr(range(len(A)),3))
    ix={c:i for i,c in enumerate(C)}
    step=[list(bits(m|1<<j)) for j,m in enumerate(A)]
    M=[sorted({ix[tuple(sorted(t))] for t in product(*(step[i] for i in c))})
       for c in C]
    return C,ix,M

def extend(A,t):
    b=len(A)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(A))+(t,)

def envelope(A):
    b=len(A)
    T=np.arange(1<<b)
    ok=(T&15)!=0
    for q in comb(range(b),5):
        h=enc(A,q)
        if F1[h].any(): ok &= ~F1[h,proj(b,q)]
    T=T[ok]
    P=np.ones((2,len(T),len(T)),bool)
    for q in comb(range(b),4):
        h=enc(A,q)
        if F2[:,h].any():
            v=proj(b,q)[T]
            P &= ~F2[:,h,v[:,None],v[None,:]]
    return T,P

# In the P4 branch, turn 2 forced every transversal of the four actual
# winning vacancy sets to induce K4. Thus a possible winning vacancy-i
# position sees every pinned marked vertex of each of the other colors.
O=[tuple(j for j in range(4) if j!=i) for i in range(4)]
A=graph(8,[(0,1),(1,2),(2,3)]+[(i,i+4) for i in range(4)]+list(comb(range(4,8),2)))
C0,ix0,_=moves(A)
K=len(C0)
T0,P0=envelope(A)
I={int(t):j for j,t in enumerate(T0)}
n=len(T0)
print("P4 / clique transversal; base extra types",n,flush=True)

def game(A,T,P,cap,extra_mark=None):
    b=len(A)
    C,ix,M=moves(A)
    B=[m|1<<i|(bm((T>>i)&1)<<b) for i,m in enumerate(A)]
    B += [int(t)|1<<(b+j)|(bm(row)<<b) for j,(t,row) in enumerate(zip(T,P[1]))]
    full=(1<<len(B))-1
    L=[full&~(B[i]|B[j]|B[k]) for i,j,k in C]
    for i,o in enumerate(O):
        required=(15^(1<<i))<<4
        if extra_mark is not None and extra_mark!=i: required|=1<<8
        L[ix[o]] &= sum(1<<v for v in bits(L[ix[o]]) if B[v]&required==required)
    for i,c in enumerate(C0): L[ix[c]] &= cap[i]
    while True:
        pre={}
        for m in set(L):
            v=0
            for j in bits(m): v|=B[j]
            pre[m]=v
        reach=[pre[m] for m in L]
        U=[]
        for i,js in enumerate(M):
            w=L[i]
            for j in js:
                w &= reach[j]
                if not w: break
            U.append(w)
        if U==L: return [L[ix[c]] for c in C0]
        L=U

# Pin each possible extra vertex in turn; allow cops to use it. A winning
# robber state with all cops on the original pins must win in particular
# when its own location is that extra pin. Conversely, if pinning a type
# kills a required transversal state then no such vertex exists at all.
children=[]
for j,t in enumerate(T0):
    a=extend(A,int(t))
    T,P=envelope(a)
    old=np.array([I[int(x)&255] for x in T])
    children.append((a,T,P,old))
alive=np.ones(n,bool)
caps=np.ones((K,8+n),bool)
rounds=0
while True:
    rounds+=1
    js=np.flatnonzero(alive)
    ids=np.r_[np.arange(8),8+js]
    base=game(A,T0[js],P0[:,js[:,None],js[None,:]],
              [bm(row[ids]) for row in caps])
    nc=caps.copy()
    for i,m in enumerate(base):
        nc[i,ids] &= np.fromiter((bool(m>>k&1) for k in range(len(ids))),bool)
    if not all(nc[ix0[o],4+d] for d,o in enumerate(O)):
        print("EXCLUDED at base, round",rounds,flush=True)
        break
    na=alive.copy()
    for j in js:
        a,T,P,old=children[j]
        jj=np.flatnonzero(alive[old])
        ids=np.r_[np.arange(8),8+j,8+old[jj]]
        L=game(a,T[jj],P[:,jj[:,None],jj[None,:]],
               [bm(row[ids]) for row in nc])
        if not all(L[ix0[o]]>>(4+d)&1 for d,o in enumerate(O)):
            na[j]=False
            nc[:,8+j]=False
            continue
        nc[:,8+j] &= np.fromiter((bool(m>>8&1) for m in L),bool)
        # If the pin itself is in a winning vacancy set, clique constraints
        # also apply to neighbors of this pin in the other vacancy sets.
        color=int(T0[j])&15
        if color.bit_count()==1:
            d=color.bit_length()-1
            if nc[ix0[O[d]],8+j]:
                L=game(a,T[jj],P[:,jj[:,None],jj[None,:]],
                       [bm(row[ids]) for row in nc],d)
                if (not all(L[ix0[o]]>>(4+e)&1 for e,o in enumerate(O))
                    or not (L[ix0[O[d]]]>>8&1)):
                    nc[ix0[O[d]],8+j]=False
    print("round",rounds,"possible extras",int(na.sum()),"base-placement evasion types",
          int(nc.sum()),"extras at each vacancy",
          [int(nc[ix0[o],8:].sum()) for o in O],flush=True)
    if np.array_equal(nc,caps) and np.array_equal(na,alive):
        print("stable; vacancy extra traces (hex)",
              [[hex(int(T0[j])) for j in np.flatnonzero(nc[ix0[o],8:])] for o in O])
        break
    caps,alive=nc,na
```
