```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def add(A,s):
    return tuple(a | ((s>>i&1)<<len(A)) for i,a in enumerate(A))+(s,)

pairs=list(cb(range(4),2))
def seed(m):
    A=()
    for s in (0,1,2,5,15): A=add(A,s)
    for j in range(4):
        A=add(A,1<<j | sum((m>>pairs.index((i,j))&1)<<(5+i) for i in range(j)))
    return A

P6=set()
for v in permutations(range(6)):
    A=[0]*6
    for i,j in zip(v,v[1:]):
        A[i]|=1<<j; A[j]|=1<<i
    P6.add(tuple(A))
assert len(P6)==360

@lru_cache(None)
def project(sub):
    return [sum((s>>i&1)<<j for j,i in enumerate(sub)) for s in range(2<<max(sub))]

def local(A,k):
    for sub in cb(range(len(A)),k):
        p=project(sub); mask=len(p)-1
        yield tuple(p[A[i]&mask] for i in sub),p,mask

@lru_cache(None)
def ban1(B): return {s for s in range(32) if add(B,s) in P6}
@lru_cache(None)
def ban2(B):
    return [(s,t) for s,t in product(range(16),repeat=2) if add(add(B,s),16|t) in P6]

@lru_cache(maxsize=128)
def allowed(A):
    S=list(range(1<<len(A)))
    for B,p,mask in local(A,5):
        bad=ban1(B)
        if bad: S=[s for s in S if p[s&mask] not in bad]
    return S

# Extract and locally verify a strategy of depth at most two, not a fixed point.
# Reaching an unguarded Q counts as an immediate robber win.
def certificate(A,roles,target=None):
    n=len(A); M=list(A); R=list(roles)
    for s in allowed(A):
        if not s&16:
            M.append(s); R.append('H')
        if not s&480:
            for shore,opp in [('A','B'),('B','A')]:
                need=sum(1<<i for i,r in enumerate(roles) if r==opp)
                if s&need==need:
                    M.append(s); R.append(shore)
    full=(1<<len(M))-1; hidden=full^((1<<n)-1)
    Q=sum(1<<i for i,r in enumerate(R) if r in 'AB')
    N=[sum(1<<j for j,s in enumerate(M) if s>>i&1)|1<<i for i in range(n)]
    N += [hidden|s for s in M[n:]]
    for B,p,mask in local(A,4):
        bad=ban2(B)
        if not bad: continue
        seq=[p[s&mask] for s in M[n:]]
        buck=[0]*16
        for i,s in enumerate(seq,n): buck[s]|=1<<i
        forbidden=[0]*16
        for s,t in bad: forbidden[s]|=buck[t]
        for i,s in enumerate(seq,n): N[i]=N[i]&~forbidden[s]|1<<i
    H=sum(1<<i for i,r in enumerate(R) if r=='H' and N[i]&Q)
    C=list(cwr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    safe=[(H|Q)&~(N[a]|N[b]|N[c]) for a,b,c in C]
    @lru_cache(None)
    def moves(c):
        return sorted({idx[tuple(sorted(ds))] for ds in product(*(bits(A[i]|1<<i) for i in C[c]))})
    o=idx[0,1,2]
    def label(j): return 'v'+str(j) if j<n else str(M[j])
    def find(c,r,depth):
        best=None
        for d in moves(c):
            reply=safe[d]&N[r]
            if reply&Q: continue
            if reply and depth==1: continue
            follow=[]
            for j in bits(reply):
                e=next((e for e in moves(d) if not safe[e]&N[j]),None)
                if e is None: break
                follow.append((j,e))
            else:
                key=(len(follow),d,follow)
                if best is None or key<best: best=key
        if best is None: return None
        _,d,follow=best
        assert d in moves(c)
        assert sum(1<<j for j,e in follow)==safe[d]&N[r]
        for j,e in follow:
            assert e in moves(d) and not safe[e]&N[j]
        return C[d],[(label(j),C[e]) for j,e in follow]
    out={}
    for j in bits(safe[o]&H):
        if target is not None and j!=target: continue
        out[label(j)]=find(o,j,2)
    return out

nlabels=Counter()
for m in (0,2,45,47,63):
    A=seed(m); R='ABABXHHHH'
    cert=certificate(A,R)
    print('seed',m,'initial H label (v=named; decimal=mask): (move, reply->move)',cert,flush=True)
    for lab,res in cert.items():
        nlabels['root tested']+=1
        if res is not None:
            nlabels['root depth '+str(1+bool(res[1]))]+=1
            continue
        assert lab=='0'
        B=add(A,0); groups=defaultdict(list)
        for t in allowed(B):
            if not t&512 or t&480: continue
            for role,opp in [('A',10),('B',5)]:
                if t&opp!=opp: continue
                ans=certificate(add(B,t),R+'H'+role,9)['v9']
                assert ans is not None
                d,follow=ans
                nlabels['support depth '+str(1+bool(follow))]+=1
                groups[(d,tuple(follow))].append((role,t))
        for k,v in groups.items(): print('  supports',v,'strategy',k,flush=True)
print('totals',dict(nlabels))
```
