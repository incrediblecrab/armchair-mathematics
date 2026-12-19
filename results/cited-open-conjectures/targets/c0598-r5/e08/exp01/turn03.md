```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def union(it): return reduce(or_, it, 0)
def extend(A,s): return tuple(a|((s>>i&1)<<len(A)) for i,a in enumerate(A))+(s,)
def seed(m,extra=()):
    A = ()
    for s in (0,1,2,5,15): A=extend(A,s)
    pairs=list(comb(range(4),2))
    for j in range(4):
        A=extend(A,1<<j|sum(((m>>pairs.index((i,j)))&1)<<(5+i) for i in range(j)))
    for s in extra: A=extend(A,s)
    return A

def path_tables():
    tables=[{},{}]
    for p in permutations(range(6)):
        E={tuple(sorted(ij)) for ij in zip(p,p[1:])}
        for k,tab in zip((5,4),tables):
            if k==4 and (4,5) not in E: continue
            g=sum((ij in E)<<j for j,ij in enumerate(comb(range(k),2)))
            t=tuple(sum(((i,v) in E)<<i for i in range(k)) for v in range(k,6))
            tab.setdefault(g,set()).add(t)
    return tables
one,two=path_tables()
def groups(A,k):
    for sub in comb(range(len(A)),k):
        g=sum(((A[u]>>v)&1)<<i for i,(u,v) in enumerate(comb(sub,2)))
        yield sub,g
@lru_cache(maxsize=16384)
def traces(n,sub):
    return sum(((np.arange(1<<n,dtype=np.int32)>>v)&1).astype(np.uint8)<<j
               for j,v in enumerate(sub))
def admiss(A):
    n=len(A); ok=np.ones(1<<n,dtype=bool)
    for sub,g in groups(A,5):
        if g in one:
            valid=np.ones(32,dtype=bool)
            for s, in one[g]: valid[s]=False
            ok &= valid[traces(n,sub)]
    return list(map(int,np.flatnonzero(ok)))

# role codes A,B = shores; H = component; X = all outside singletons.
# priv maps indices of named private H vertices to their unique neighbor in Q.
def abstract(A,R,priv):
    n=len(A); mask=list(A); role=list(R)
    named={r:sum(1<<i for i,v in enumerate(R) if v==r) for r in 'ABHX'}
    pbits=sum(1<<i for i in priv)
    for s in admiss(A):
        if not s&named['X']: mask.append(s);role.append('H')
        if not s&(named['X']|named['H']): mask.append(s);role.append('X')
        if not s&pbits:
            for r,op in [('A','B'),('B','A')]:
                if s&named[op]==named[op]: mask.append(s);role.append(r)
    size=len(mask); full=(1<<size)-1; unknown=full^((1<<n)-1)
    tags={r:sum(1<<i for i,v in enumerate(role) if v==r) for r in 'ABHX'}
    N=[sum(1<<j for j,s in enumerate(mask) if s>>i&1)|1<<i for i in range(n)]
    for i in range(n,size):
        r=role[i]; allow=unknown
        if r=='X': allow &= tags['A']|tags['B']
        if r=='H': allow &= ~tags['X']
        N.append(allow|mask[i]|1<<i)
    for sub,g in groups(A,4):
        if g not in two: continue
        tr=traces(n,sub); buckets=[0]*16
        seq=[int(tr[s]) for s in mask[n:]]
        for i,s in enumerate(seq,n): buckets[s]|=1<<i
        bad=[0]*16
        for s,t in two[g]: bad[s]|=buckets[t]
        for i,s in enumerate(seq,n): N[i]=(N[i]&~bad[s])|1<<i
    live=full
    # Every H vertex needs a support in the dominating biclique. Opposite
    # shores are complete; deleting impossible types need not preserve witnesses.
    while True:
        new=live
        qb=(tags['A']|tags['B'])&live
        for i in bits(live&tags['H']):
            if not N[i]&qb: new &= ~(1<<i)
        if new==live: break
        live=new
    return mask,role,N,live

def game(A,R,priv,opening=(0,1,2)):
    M,rs,N,L=abstract(A,R,priv)
    n=len(A); C=list(cwr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    moves=[sorted({idx[tuple(sorted(d))] for d in product(*(bits(A[v]|1<<v) for v in c))}) for c in C]
    both=[{'A','B'}<=set(R[v] for v in c) for c in C]
    out=sum(1<<i for i,r in enumerate(rs) if r=='X')
    T=[L&~(N[a]|N[b]|N[c]|(out if guard else 0)) for (a,b,c),guard in zip(C,both)]
    counts=[]
    while True:
        counts.append(sum(t.bit_count() for t in T))
        cl={t:union(N[i] for i in bits(t)) for t in set(T)}
        new=[]
        for t,ds in zip(T,moves):
            for d in ds:
                t &= cl[T[d]]
                if not t:break
            new.append(t)
        if new==T:break
        T=new
    oi=idx[opening]
    best=min(range(len(C)),key=lambda i:T[i].bit_count())
    rem=[(rs[i],M[i],i if i<n else -1) for i in bits(T[oi])]
    return counts,C[best],T[best].bit_count(),rem,(M,rs,N,L)

for m,extra in [(0,()),(2,()),(45,()),(47,()),(63,()),
                (0,(165,170)),(2,(165,170)),(47,(462,)),(63,(462,))]:
    A=seed(m,extra); R='ABABX'+'H'*(len(A)-5)
    priv={5+i:i for i in range(4)}
    counts,b,bn,rem,ab=game(A,R,priv)
    M,rs,N,L=ab
    print(m,extra,'T',counts,'best',b,bn,'opening 012',rem[:40],
          'total',len(rem),flush=True)
    for r,s,i in rem:
        if i!=-1 or r!='H' or s&15:continue
        h=next(j for j in range(len(A),len(M)) if M[j]==s and rs[j]=='H')
        guards=[(rs[j],M[j]) for j in bits(N[h]&L) if rs[j] in 'AB']
        print('support',s,guards[:40], 'total',len(guards))
```
