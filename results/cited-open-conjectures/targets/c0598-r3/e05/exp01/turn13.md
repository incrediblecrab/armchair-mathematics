```python
from itertools import combinations_with_replacement
from collections import Counter
import base64, hashlib, struct, zlib
import numpy as np

# Attach the maximum-degree vertex to every new order-15 kernel, and to
# every inverse fold of one that fits at order 16. Here q=0 is forced:
# q=1 would give its sole vertex no witness against the parked vertex.
blob = zlib.decompress(base64.b85decode(
    "c-nJgXjEp5Ily~B%t6{RK`KHk#K=cRd5zK*MW>h}$~6pg7@5tOqnL9V`5Oz9_>v0NBy0)TVc^3X!X3e0!_dOcT+t}qsK*%Im>Lz3rD2s&Bq8IvMkPe}30ED%Ts(T~7+QgPCrWarIm#|f^3u^t3X<Fuu*OM8?TTOsFGBWUkfN@Zj#rYA<fVW!U|ADn*+fM-EiJ8(O94TeXIy-gw}_Z<*D-Wz37Rs8wt6+HH%1nT<Zu}UuJH&`J)@)+5upauYr*W^=nizXZlhV1gN;FqMvjD$Taas#bC1OVMg~5Hf&!rxDiWTYIf7A&W?hLvfsYJ&fNp-mc8rmePq09#K!xuHqoSE&lw!`MgrLAlhG%$uxO><iFe>ml7&U}2WHJ}9`fzFqinTd<DP9uL;oQPf!DPd7fc+rnK_N%wMrSz(Jq0rXD-PxgmNJgq2{8#aJ}etpCMqs;a&z)hG?d_zP>GPRV6Hfze!yMDPr|f>rGveZyNILHurr7=*(@O}AkBcef~UlQ{{r6wUKJh<5l0~>E`~JbB%TxoJBGMDjF%ZZ6WbC$NEAo{0K)@`oB"))
assert hashlib.sha256(blob).hexdigest() == "fbf9b4bcc108454a4839f75bc90c4bb24bfe2f27d0aa52b195340760cf4a37f5"
seeds = sorted(struct.iter_unpack("<15H", blob))
assert len(seeds) == 16

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def subs(s):
    t = s
    while t:
        yield t
        t = (t-1) & s

def add(A,s):
    return tuple(a | (((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def deg(A):
    return max(map(int.bit_count,A))

def paths(A):
    def dfs(i,f,p):
        if len(p)==6:
            yield p
        else:
            for j in bits(A[i]&~f):
                yield from dfs(j,f|A[i]|1<<i,p+(j,))
    for i in range(len(A)):
        yield from dfs(i,1<<i,(i,))

def foldpairs(A):
    return [(i,j) for i,a in enumerate(A) for j,b in enumerate(A)
            if i!=j and not a&~(b|1<<j)]

def connected(A):
    s=1
    while True:
        t=s
        for i in bits(s): t |= A[i]
        if t==s: return t.bit_count()==len(A)
        s=t

def trap(A,m,k,full=False):
    n=len(A)
    F=(1<<m)-1
    N=[a|1<<i for i,a in enumerate(A)]
    nb=[list(bits(s)) for s in N]
    g=np.array(N,dtype=np.int32)&F
    T=np.full((n,)*k,F,dtype=np.int32)
    for i in range(k):
        shp=[1]*k
        shp[i]=n
        T &= ~g.reshape(shp)
    def table(js):
        t=[0]
        for j in js: t += [a|(N[j]&F) for a in t]
        return np.array(t,dtype=np.int32)
    cut=m//2
    lo,hi=table(range(cut)),table(range(cut,m))
    while True:
        if not full and not T.all(): return None
        U=lo[T&((1<<cut)-1)] | hi[T>>cut]
        for i in range(k):
            V=np.moveaxis(U,i,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[q],axis=0) for q in nb]),0,i)
        U &= T
        if np.array_equal(U,T):
            return T
        T=U

def audit(A,d):
    m=len(A)
    avail=sum(1<<i for i,a in enumerate(A) if a.bit_count()<d)
    weak=foldpairs(A)
    ct=Counter()
    S=[]
    for s in sorted(subs(avail)):
        if s.bit_count()>=d: continue
        H=add(add(A,s),1<<m)
        if next(paths(H),None) is not None: continue
        ct["P6-free single"]+=1
        if trap(H,m,2) is not None: S.append(s)
    rel={}
    for s,t in combinations_with_replacement(S,2):
        es=[]
        for e in (0,1):
            H=add(add(add(A,s),t|(e<<m)),3<<m)
            if deg(H)<=d and next(paths(H),None) is None and trap(H,m,2) is not None:
                es.append(e)
        rel[s,t]=rel[t,s]=es

    def complete(B,M,k):
        if k==d:
            if foldpairs(B): return
            assert connected(B) and deg(B)==d and next(paths(B),None) is None
            ct["completed witnessed"]+=1
            T=trap(B,len(B),3,True)
            if T.any():
                assert T.all()
                rows=[int(T[c]) for c in combinations_with_replacement(range(len(B)),3)]
                print("COUNTEREXAMPLE adjacency",[list(bits(a)) for a in B],
                      "closed trap for lex triples with repetition, uint32 LE zlib/base85",
                      base64.b85encode(zlib.compress(struct.pack(f"<{len(rows)}I",*rows),9)).decode(),
                      flush=True)
                raise SystemExit
            ct["empty full 3-trap"]+=1
            return
        req=M[k]|1<<m
        opt=0
        for j in range(k):
            es=rel[M[k],M[j]]
            if 0 not in es: req |= 1<<(m+1+j)
            elif 1 in es: opt |= 1<<(m+1+j)
        for t in (0,*subs(opt)):
            H=add(B,req|t)
            if deg(H)<=d and next(paths(H),None) is None:
                complete(H,M,k+1)

    for M in combinations_with_replacement(S,d):
        if any(a.bit_count()+sum(s>>i&1 for s in M)>d for i,a in enumerate(A)): continue
        if any(not rel[s,t] for i,s in enumerate(M) for t in M[i+1:]): continue
        if any(not any(j!=i and 0 in rel[s,t] for j,t in enumerate(M))
               for i,s in enumerate(M)): continue
        if any(not any((s>>i)&1 and not (s>>j)&1 for s in M) for i,j in weak): continue
        ct["multisets"]+=1
        complete(add(A,0),M,0)
    return S,ct

folds=set()
for A in seeds:
    assert connected(A) and not foldpairs(A) and next(paths(A),None) is None
    if deg(A)>5: continue
    avail=sum(1<<i for i,a in enumerate(A) if a.bit_count()<5)
    supports={s for i,a in enumerate(A) for s in subs(avail&(a|1<<i)) if s.bit_count()<=5}
    for s in supports:
        B=add(A,s)
        if next(paths(B),None) is None: folds.add(B)

for m,As in [(15,seeds),(16,sorted(folds))]:
    print("INVENTORY",m,len(As),flush=True)
    total=Counter()
    for rid,A in enumerate(As):
        for d in range(21-m,max(5,deg(A))-1,-1):
            S,ct=audit(A,d)
            total.update(ct)
            print("DONE m,id,d,q",m,rid,d,0,"access",S,"counts",dict(ct),flush=True)
    print("END",m,"totals",dict(total),flush=True)
print("END attachments of kernels from turn 12; internally irreducible m=16,D=5 remains separate.")
```
