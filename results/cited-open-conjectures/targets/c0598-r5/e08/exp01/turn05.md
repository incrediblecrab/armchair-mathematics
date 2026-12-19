```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def add(A,s):
    return tuple(a | ((s>>i&1)<<len(A)) for i,a in enumerate(A))+(s,)

def seed(m):
    A=()
    for s in (0,1,2,5,15):
        A=add(A,s)
    pairs=list(cb(range(4),2))
    for j in range(4):
        A=add(A,1<<j | sum((m>>pairs.index((i,j))&1)<<(5+i) for i in range(j)))
    return A

# Independent P6 criterion on a six-set: connected with the path degree sequence.
def ispath(A):
    if sorted(a.bit_count() for a in A)!=[1,1,2,2,2,2]:
        return False
    r=1
    while True:
        t=r|reduce(or_,(A[i] for i in bits(r)),0)
        if t==r:
            return r==63
        r=t

@lru_cache(None)
def project(sub):
    return tuple(sum((s>>j&1)<<i for i,j in enumerate(sub))
                 for s in range(1<<(max(sub)+1)))

def induced(A,sub):
    p=project(sub)
    return tuple(p[A[i]&(len(p)-1)] for i in sub)

@lru_cache(None)
def bad1(B):
    return {s for s in range(32) if ispath(add(B,s))}

@lru_cache(None)
def bad2(B):
    return [(s,t) for s,t in product(range(16),repeat=2)
            if ispath(add(add(B,s),16|t))]

@lru_cache(maxsize=256)
def allowed(A):
    S=list(range(1<<len(A)))
    for sub in cb(range(len(A)),5):
        bad=bad1(induced(A,sub))
        if bad:
            p=project(sub); mask=len(p)-1
            S=[s for s in S if p[s&mask] not in bad]
    return S

# Both shores remain occupied, but the contacts and the third cop can all
# change in response to the robber. Consequently no safe reply leaves H.
# Domain: every named H vertex and every individually possible new H type.
# There is NO pruning for connectivity, domination or other type supports.
def hunt(A,R,h=None):
    n=len(A)
    V=[i for i,r in enumerate(R) if r=='H']
    U=[s for s in allowed(A) if not s&16]
    M=[A[i] for i in V]+U
    nh=len(V); total=len(M); full=(1<<total)-1
    hidden=full^((1<<nh)-1)
    reach=[]
    for i in V:
        reach.append(sum(1<<j for j,s in enumerate(M) if s>>i&1) | 1<<V.index(i))
    for s in U:
        reach.append(hidden|sum(1<<j for j,i in enumerate(V) if s>>i&1))
    for sub in cb(range(n),4):
        bad=bad2(induced(A,sub))
        if not bad: continue
        p=project(sub); low=len(p)-1
        seq=[p[s&low] for s in U]
        buck=[0]*16
        for j,s in enumerate(seq,nh): buck[s]|=1<<j
        veto=[0]*16
        for s,t in bad: veto[s]|=buck[t]
        for j,s in enumerate(seq,nh): reach[j]=(reach[j]&~veto[s])|1<<j
    guard=[sum(1<<j for j,s in enumerate(M) if s>>i&1) |
           (1<<V.index(i) if i in V else 0) for i in range(n)]
    C=[c for c in cwr(range(n),3) if {'A','B'}<={R[i] for i in c}]
    ix={c:i for i,c in enumerate(C)}
    moves=[sorted({ix[d] for ds in product(*(bits(A[i]|1<<i) for i in c))
                   if (d:=tuple(sorted(ds))) in ix}) for c in C]
    oi=ix[0,1,2]
    T=[full&~(guard[a]|guard[b]|guard[c]) for a,b,c in C]
    history=[T]
    while True:
        cl={t:reduce(or_,(reach[i] for i in bits(t)),0) for t in set(T)}
        new=[]
        for t,ds in zip(T,moves):
            for d in ds:
                t &= cl[T[d]]
                if not t: break
            new.append(t)
        if new==T: break
        T=new; history.append(T)
    label=lambda j: ('v',V[j]) if j<nh else ('m',M[j])
    if h is None:
        return [[label(j) for j in bits(t[oi])] for t in history]
    j=V.index(h)
    for k,t in enumerate(history):
        if not(t[oi]>>j&1):
            if k==0: return (0,None)
            prev=history[k-1]
            return k,next(C[d] for d in moves[oi] if not reach[j]&prev[d])
    return None

for m in (0,2,45,47,63):
    A=seed(m); R='ABABXHHHH'
    hist=hunt(A,R)
    print('seed',m,'anchored 012 counts',[len(t) for t in hist],
          'fixed robber types',hist[-1],flush=True)
    stats=Counter(); unresolved=[]
    for lab,s in hist[-1]:
        if lab=='v':
            B=A; rr=R; h=s
        else:
            B=add(A,s); rr=R+'H'; h=len(A)
        # Domination is used only now, on the actual named robber h.
        # A supporting Q vertex can be a named rim contact or a new vertex.
        if B[h]&15:
            r=hunt(B,rr,h); stats[('named support',r)]+=1
            if r is None: unresolved.append((s,'named'))
        else:
            for y in allowed(B):
                if not(y>>h&1) or y&480: continue
                for role,opp in [('A',10),('B',5)]:
                    if y&opp!=opp: continue
                    r=hunt(add(B,y),rr+role,h)
                    stats[('new support',r)]+=1
                    if r is None: unresolved.append((s,y,role))
    print('  support branch counts by (round, first move):',dict(stats),
          'unresolved:',unresolved,flush=True)
```
