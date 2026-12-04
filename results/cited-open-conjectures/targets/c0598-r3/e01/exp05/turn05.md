```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb

D = 4
F = 31
E = tuple(combinations(range(4),2))
def ei(i,j): return E.index(tuple(sorted((i,j))))
perms = [tuple(ei(p[i],p[j]) for i,j in E) for p in permutations(range(4))]
def mat(m):
    return [[F if i==j else m[ei(i,j)] for j in range(4)] for i in range(4)]
def bits(v):
    while v:
        t = v&-v
        yield t.bit_length()-1
        v ^= t

@lru_cache(None)
def relation(n,a,b,r,c):
    # Bit (5u+v): some c-set X has |A & X|=u and |B & X|=v.
    ans=0
    for t in range(min(c,r)+1):
        for x in range(min(c-t,a-r)+1):
            for y in range(min(c-t-x,b-r)+1):
                if c-t-x-y <= n-a-b+r:
                    ans |= 1<<(5*(t+x)+t+y)
    return ans
bad = {(m,h):sum(1<<(5*u+v) for u in bits(m) for v in bits(F^h))
       for m,h in product(range(32),repeat=2)}
rev = {(m,h):sum(1<<(5*u+v) for u in bits(F^m) for v in bits(h))
       for m,h in product(range(32),repeat=2)}

@lru_cache(None)
def screened(n,S):
    feasible = [sum(1<<u for u in {u for b in S for u in
                  range(max(0,a+b-n),min(a,b)+1)}) for a in S]
    full=0
    for v in feasible: full |= v
    @lru_cache(None)
    def cover(a,m,h):
        for b in S:
            for r in range(max(0,a+b-n),min(a,b)+1):
                if not any(relation(n,a,b,r,c)&bad[m,h] for c in S):
                    return True
        return False
    stars=[]
    third=defaultdict(set)
    for s in combinations([m for m in range(1,32) if not m&~full],3):
        if any(not v & ~(s[0]|s[1]|s[2]) for v in feasible): continue
        if any(not x & ~(y|z) for x,y,z in permutations(s)): continue
        for k,m in enumerate(s):
            h,g=s[(k+1)%3],s[(k+2)%3]
            if all(cover(a,m,h|g) or cover(a,m&~h,g) or cover(a,m&~g,h) for a in S):
                break
        else:
            stars.append(s)
            for x,y,z in permutations(s): third[x,y].add(z)
    reps=set()
    for a,b,c in stars:
        for f in range(1,32):
            for g in third.get((a,f),()):
                for h in third.get((b,f),()) & third.get((c,g),set()) if (b,f) in third else ():
                    m=(a,b,c,f,g,h)
                    reps.add(min(tuple(m[e] for e in p) for p in perms))
    return tuple(stars),tuple(sorted(reps))

@lru_cache(None)
def folded(n,m):
    M=mat(m)
    layers=list(product(range(4),range(1,5)))
    active=(1<<16)-1
    entries=[]
    for p,(i,a) in enumerate(layers):
        for q,(j,b) in enumerate(layers):
            for r in range(max(0,a+b-n),min(a,b)+1):
                if i==j and a==b==r: continue
                left=right=0
                for s,(k,c) in enumerate(layers):
                    rel=relation(n,a,b,r,c)
                    if rel & bad[M[i][k],M[j][k]]: left |= 1<<s
                    if rel & rev[M[i][k],M[j][k]]: right |= 1<<s
                entries.append((p,q,r,left,right))
    log=[]
    while True:
        for p,q,r,left,right in entries:
            if active>>p&1 and active>>q&1 and not left&active and right&active:
                assert p!=q
                # No witness to strictness lies in the layer being deleted:
                # every vertex there belongs to the source's closed neighborhood.
                assert not right>>p&1
                active ^= 1<<p
                log.append((layers[p],layers[q],r))
                break
        else: break
    equal=any(active>>p&1 and active>>q&1 and not (left|right)&active
              for p,q,r,left,right in entries)
    core=tuple(tuple(a for p,(j,a) in enumerate(layers) if i==j and active>>p&1)
               for i in range(4))
    return core,tuple(log),equal

@lru_cache(None)
def universe(n):
    S=tuple(sum(1<<x for x in t) for a in range(1,5) for t in combinations(range(n),a))
    return S,{x:k for k,x in enumerate(S)},tuple(sum(1<<k for k,x in enumerate(S)
                 if x.bit_count()==a) for a in range(5))
@lru_cache(None)
def rows(n,m):
    S,_,_=universe(n)
    return tuple(sum(1<<k for k,x in enumerate(S) if m>>((x&y).bit_count())&1) for y in S)
@lru_cache(None)
def triangle(n,SI,SJ,SK,ab,ac,bc):
    S,idx,layers=universe(n)
    AB,AC,BC=(rows(n,m) for m in (ab,ac,bc))
    J=sum(layers[a] for a in SJ); K=sum(layers[a] for a in SK)
    for a,b in product(SI,repeat=2):
        p=idx[(1<<a)-1]
        for r in range(max(0,a+b-n),min(a,b)+1):
            q=idx[((1<<r)-1)|(((1<<(b-r))-1)<<a)]
            if p==q: continue
            W=K&~(AC[p]|AC[q])
            if W.bit_count()<2: continue
            B4=J&~(AB[p]|AB[q])
            for z in bits(J&AB[q]&~AB[p]):
                clean=W&~BC[z]
                if clean.bit_count()<2: continue
                for v in bits(B4):
                    T=clean&BC[v]; U=clean&~BC[v]
                    if T and U:
                        return tuple(S[x] for x in (p,q,z,v,next(bits(T)),next(bits(U))))
def path(n,core,m):
    M=mat(m)
    for i,j,k in permutations(range(4),3):
        if not (core[i] and core[j] and core[k]): continue
        P=triangle(n,core[i],core[j],core[k],M[i][j],M[i][k],M[j][k])
        if P:
            V=tuple(zip((i,i,j,j,k,k),P))
            assert len(set(V))==6 and all(x.bit_count() in core[h] for h,x in V)
            assert all((h==l or bool(M[h][l]>>((x&y).bit_count())&1))==(b==a+1)
                       for (a,(h,x)),(b,(l,y)) in combinations(enumerate(V),2))
            return V

def trap(n,core,m):
    M=mat(m)
    if any(not s for s in core): return 'three nonempty cliques'
    for i,j in E:
        if not any(M[i][j]>>r&1 for a in core[i] for b in core[j]
                   for r in range(max(0,a+b-n),min(a,b)+1)):
            return 'missing bridge'
    for i,j in permutations(range(4),2):
        k,l=(v for v in range(4) if v not in (i,j))
        for a in core[i]:
            def cover(m,h,S):
                return any(not any(relation(n,a,b,r,c)&bad[m,h] for c in core[j])
                           for b in S for r in range(max(0,a+b-n),min(a,b)+1))
            if cover(M[i][j],M[k][j]|M[l][j],set(core[k])&set(core[l])): continue
            if a in core[k] and cover(M[i][j]&~M[k][j],M[l][j],core[l]): continue
            if a in core[l] and cover(M[i][j]&~M[l][j],M[k][j],core[k]): continue
            break
        else: return 'three-cop exit trap'

def direct(n,core,m):
    M=mat(m); V=[(i,x) for i in range(4) for x in universe(n)[0] if x.bit_count() in core[i]]
    N=[sum(1<<q for q,(j,y) in enumerate(V) if M[i][j]>>((x&y).bit_count())&1)
       for i,x in V]
    U=(1<<len(V))-1
    def dfs(P,allow):
        if len(P)==6: return P
        z=P[-1]
        for v in bits(allow&N[z]&~(1<<z)):
            p=dfs(P+[v],allow&~N[z])
            if p: return p
    for z,(_,x) in enumerate(V):
        if x!=(1<<x.bit_count())-1: continue
        P=dfs([z],U)
        if P: return 'general P6',tuple(V[k] for k in P)
    if len(V)>63: return 'P6-free, game unresolved',len(V)
    # Exact three-cop attractor. W[a,b,c] is a bitset of winning robber
    # positions at the start of the cops' turn. Include all pass moves.
    import numpy as np
    H=np.array(N,dtype=np.uint64)
    W=H[:,None,None]|H[None,:,None]|H[None,None,:]
    nbr=[list(bits(v)) for v in N]
    for depth in range(1,len(V)**4+1):
        if np.any(W==U): return 'three-cop attractor',depth
        R=np.zeros_like(W)
        for r,h in enumerate(H):
            R |= (((~W&h)==0).astype(np.uint64)<<np.uint64(r))
        for axis in range(3):
            X=R.swapaxes(0,axis)
            R=np.stack([np.bitwise_or.reduce(X[ids],axis=0) for ids in nbr]).swapaxes(0,axis)
        nxt=W|R
        if np.array_equal(nxt,W): return 'COUNTEREXAMPLE',(n,m,core,len(V))
        W=nxt

S=(1,2,3,4)
uniform,_=screened(12,(4,))
print("uniform d4 stabilized admissible star catalog (mask integers):",uniform,flush=True)
group=defaultdict(list)
examples={}
by_mask=defaultdict(set)
for n in range(4,13):
    _,ms=screened(n,S)
    counts=Counter()
    for m in ms:
        core,log,equal=folded(n,m)
        P=path(min(n,8),core,m)
        verdict='triangle P6' if P else trap(n,core,m)
        detail=P
        if not verdict:
            # First try all clique words on the smaller ground set. A
            # positive witness embeds even when a negative answer would not.
            sub=min(n,8)
            M=mat(m)
            V=[(i,x) for i in range(4) for x in universe(sub)[0] if x.bit_count() in core[i]]
            if n==sub:
                verdict,detail=direct(n,core,m)
            else:
                verdict='unresolved'; detail=(n,len(V))
        counts[bool(log),equal,verdict]+=1
        by_mask[m].add((core,verdict))
        if log or verdict!='triangle P6':
            examples.setdefault((bool(log),equal,verdict),(n,m,core,log,detail))
        if verdict in ('COUNTEREXAMPLE','unresolved','P6-free, game unresolved'):
            print('attention',n,m,core,verdict,detail,flush=True)
    group[tuple(sorted(counts.items()))].append(n)
for counts,ns in group.items(): print("n",ns,"(folded, has true twins, certificate) -> orbits",counts)
for k,v in examples.items(): print("example",k,v)
print("mixed survivor mask -> (terminal size layers by clique, verdict)")
for m,x in sorted(by_mask.items()): print(m,sorted(x))
```
