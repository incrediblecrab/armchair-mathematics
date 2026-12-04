```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def join(xs): return reduce(or_,xs,0)

def add(A,s):
    return tuple(a|((s>>i&1)<<len(A)) for i,a in enumerate(A))+(s,)

pairs=list(cb(range(4),2))
def seed(m):
    A=()
    for s in (0,1,2,5,15): A=add(A,s)
    for j in range(4):
        A=add(A,1<<j|sum((m>>pairs.index((i,j))&1)<<(5+i) for i in range(j)))
    return A

def path6(A):
    if sorted(x.bit_count() for x in A)!=[1,1,2,2,2,2]: return False
    r=1
    while True:
        t=r|join(A[i] for i in bits(r))
        if t==r: return t==63
        r=t

@lru_cache(None)
def proj(sub):
    return [sum((s>>j&1)<<i for i,j in enumerate(sub)) for s in range(2<<max(sub))]

def local(A,k):
    for sub in cb(range(len(A)),k):
        p=proj(sub); lo=len(p)-1
        yield tuple(p[A[v]&lo] for v in sub),p,lo

@lru_cache(None)
def bad1(B): return {s for s in range(32) if path6(add(B,s))}
@lru_cache(None)
def bad2(B):
    return [(s,t) for s,t in product(range(16),repeat=2) if path6(add(add(B,s),16|t))]
@lru_cache(maxsize=256)
def allowed(A):
    S=list(range(1<<len(A)))
    for B,p,lo in local(A,5):
        bad=bad1(B)
        if bad: S=[s for s in S if p[s&lo] not in bad]
    return S

# A robber reaching any unguarded vertex of Q wins the abstraction immediately.
# Thus no information at all about robber movement outside H U Q is needed.
def test(A,R,h=None):
    n=len(A)
    M=list(A); rs=list(R)
    rm={r:sum(1<<i for i,z in enumerate(R) if z==r) for r in 'ABHX'}
    for s in allowed(A):
        if not s&rm['X']: M.append(s); rs.append('H')
        if not s&480:
            for r,op in [('A','B'),('B','A')]:
                if s&rm[op]==rm[op]: M.append(s); rs.append(r)
    N=[sum(1<<j for j,s in enumerate(M) if s>>i&1)|1<<i for i in range(n)]
    unk=((1<<len(M))-1)^((1<<n)-1)
    N.extend(unk|s for s in M[n:])
    for B,p,lo in local(A,4):
        bad=bad2(B)
        if not bad: continue
        seq=[p[s&lo] for s in M[n:]]
        buckets=[0]*16
        for i,s in enumerate(seq,n): buckets[s]|=1<<i
        veto=[0]*16
        for s,t in bad: veto[s]|=buckets[t]
        for i,s in enumerate(seq,n): N[i]=(N[i]&~veto[s])|1<<i
    Q=sum(1<<i for i,r in enumerate(rs) if r in 'AB')
    # Only use biclique domination of H, not connectivity or the existence
    # of new private neighbors for any additional contacts.
    H=sum(1<<i for i,r in enumerate(rs) if r=='H' and N[i]&Q)
    C=list(cwr(range(n),3)); ix={c:i for i,c in enumerate(C)}
    moves=[sorted({ix[tuple(sorted(ds))] for ds in product(*(bits(A[i]|1<<i) for i in c))}) for c in C]
    @lru_cache(None)
    def close(t): return join(N[i] for i in bits(t))&H
    safe=[~(N[a]|N[b]|N[c]) for a,b,c in C]
    escape=[close(t&Q) for t in safe]
    T=[t&H for t in safe]
    oi=ix[0,1,2]; hist=[T[oi]]; first=None
    for k in range(1,20):
        replies=[e|close(t) for e,t in zip(escape,T)]
        new=[]
        for t,ds in zip(T,moves):
            for d in ds:
                t &= replies[d]
                if not t: break
            new.append(t)
        if h is not None and T[oi]>>h&1 and not new[oi]>>h&1:
            first=(k,next(C[d] for d in moves[oi] if not replies[d]>>h&1))
        if new==T: break
        T=new; hist.append(T[oi])
    else: raise RuntimeError('fixed point not reached')
    label=lambda j: ('v',j) if j<n else ('m',M[j])
    return [a.bit_count() for a in hist], [label(j) for j in bits(hist[-1])], first

for m in (0,2,45,47,63):
    A=seed(m); R='ABABXHHHH'
    counts,left,_=test(A,R)
    print('seed',m,'opening counts',counts,'surviving types',left,flush=True)
    stats=Counter()
    for lab,s in left:
        B,h,rr=(A,s,R) if lab=='v' else (add(A,s),len(A),R+'H')
        if B[h]&15:
            _,_,first=test(B,rr,h)
            stats[('named support',first)]+=1
            continue
        for y in allowed(B):
            if not y>>h&1 or y&480: continue
            for role,opp in [('A',10),('B',5)]:
                if y&opp!=opp: continue
                _,_,first=test(add(B,y),rr+role,h)
                stats[('new support',first)]+=1
                if first is None: print('unresolved',m,s,y,role,flush=True)
    print('  support branch outcomes',dict(stats),flush=True)
```
