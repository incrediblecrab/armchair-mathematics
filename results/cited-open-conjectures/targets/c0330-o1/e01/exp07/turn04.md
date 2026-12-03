```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from math import comb

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def parts(n,k):
    if n==0:
        yield ()
    for i in range(1,min(n,k)+1):
        for p in parts(n-i,i):
            yield (i,)+p

# Up to 7 occupied cells anywhere in 4x4, plus ALL supports in 3x3.
# Quotient supports by relabeling and transposition. Within each such
# support keep all labeled weight assignments, so counts refer to these.
P=list(permutations(range(4)))
maps=[tuple(4*r[i]+c[j] if not z else 4*c[j]+r[i]
            for i in range(4) for j in range(4))
      for r in P for c in P for z in range(2)]
seen=set()
supports=[]
for h in range(1,1<<16):
    if h in seen:
        continue
    ids=tuple(bits(h))
    if len(ids)>7 and not (len({x//4 for x in ids})<=3 and len({x%4 for x in ids})<=3):
        continue
    seen.update(sum(1<<p[x] for x in ids) for p in maps)
    supports.append(ids)

def check(groups,matchings,conf,s):
    A=[]; C=[]; cellm=[]
    for i,ls in enumerate(groups):
        block=[]
        for a in ls:
            off=len(A)
            g=((1<<a)-1)<<off
            block.append(g)
            A.extend(g^(1<<v) for v in range(off,off+a))
        u=sum(block); C.append(block)
        for j,g in enumerate(cellm):
            if not (conf[i]>>j)&1:
                for v in bits(u):
                    A[v]|=g
                for v in bits(g):
                    A[v]|=u
        cellm.append(u)
    n=len(A)
    @lru_cache(None)
    def L(U):
        w=[max((U&g).bit_count() for g in B) for B in C]
        return max(sum(w[i] for i in J) for J in matchings)
    def has(B,x=-1,y=-1):
        xy=(1<<x|1<<y) if x>=0 else 0
        tried=set()
        for b in range(n):
            for c in bits(B[b]&~((1<<(b+1))-1)):
                M=B[b]&B[c]
                if M.bit_count()<s: continue
                for a in bits(B[b]^(1<<c)):
                    T=M&B[a]
                    if T.bit_count()<s: continue
                    for d in bits(B[c]&~((1<<b)|(1<<a))):
                        U=T&B[d]
                        if U.bit_count()<s or U in tried: continue
                        tried.add(U)
                        if L(U)>=s or (xy and U&xy==xy and 2+L(U&A[x]&A[y])>=s):
                            return True
        return False
    if has(A): return "already_contains"
    for x,y in combinations(range(n),2):
        if (A[x]>>y)&1: continue
        B=A.copy(); B[x]|=1<<y; B[y]|=1<<x
        if not has(B,x,y): return "not_saturated"
    return "SATURATED"

NMAX=22
def search(ids,st):
    l=len(ids); full=(1<<l)-1
    cf=[sum(1<<j for j,y in enumerate(ids) if i!=j and
            (x//4==y//4 or x%4==y%4)) for i,x in enumerate(ids)]
    conflicts=[(i,j) for i in range(l) for j in bits(cf[i]) if j>i]
    mats=[M for M in range(1<<l) if all(not(cf[i]&M) for i in bits(M))]
    def maximal(U):
        return [M for M in mats if M&~U==0 and
                all(cf[i]&M for i in bits(U^M))]
    mats0=maximal(full)
    allJ=[tuple(bits(M)) for M in mats0]
    # Every same-row or same-column nonedge must have an s-clique in
    # its common neighborhood, which excludes both closed conflict sets.
    rem=sorted(set(full & ~(cf[i]|cf[j]|1<<i|1<<j) for i,j in conflicts),
               key=int.bit_count)
    bounds=[maximal(U) for U in rem]
    # No universal vertices: an isolated support cell must be split.
    isolated=[i for i in range(l) if cf[i]==0]
    for w in product((1,2,3), repeat=l):
        nw=sum(w)
        if nw+len(isolated)>NMAX: continue
        ww=[0]*(1<<l)
        for M in mats:
            if M:
                b=M&-M
                ww[M]=ww[M^b]+w[b.bit_length()-1]
        W=max(ww[M] for M in mats0)
        if W<5: continue
        cap=W-max(w)
        if cap<4: continue
        for B in bounds:
            cap=min(cap,max(ww[M] for M in B))
            if cap<max(4,W-3): break
        if cap<max(4,W-3): continue
        # The base has one maximum clique per cell and, in an isolated
        # cell, one additional singleton to eliminate universal vertices.
        b=list(w)
        for i in isolated: b[i]+=1
        n0=sum(b)
        qb=sum(b[i]*b[j] for i,j in conflicts)+sum(w[i] for i in isolated)
        deg=[b[i]+sum(b[j] for j in bits(cf[i])) for i in range(l)]
        partitions={}
        for s in range(max(4,W-3),cap+1):
            st["base_s"]+=1
            for v in range(NMAX-n0+1):
                m=n0+v-s
                if m<5 or m%2==0: continue
                threshold=(m+1)*(m-3)//2
                if qb+v*max(deg)+comb(v,2)<=threshold: continue
                # Distribute surplus vertices initially as singletons.
                def assign(i,left,q,delta,xs):
                    if i==l:
                        if left or q<=threshold: return
                        t=[b[j]+xs[j] for j in range(l)]
                        opts=[]
                        for j in range(l):
                            key=(t[j]-w[j],w[j])
                            if key not in partitions:
                                partitions[key]=list(parts(*key))
                            opts.append(partitions[key])
                        for tails in product(*opts):
                            loss=sum(comb(a,2) for tail in tails for a in tail)
                            if q-loss<=threshold: continue
                            sizes=[(wj,)+tail for wj,tail in zip(w,tails)]
                            st["below_and_clique"]+=1
                            # Exact minimum degree in this weighted array.
                            n=n0+v
                            if any(n-t[j]-sum(t[h] for h in bits(cf[j]))+min(sz)-1<=s
                                   for j,sz in enumerate(sizes)):
                                st["degree_at_most_s"]+=1
                                continue
                            res=check(sizes,allJ,cf,s)
                            st[res]+=1
                            if res=="SATURATED":
                                print("CANDIDATE",dict(ids=ids,cells=sizes,s=s,n=n,
                                      e=comb(n,2)-q+loss,bound=comb(n,2)-threshold),flush=True)
                        return
                    if q+left*max(delta[i:])+comb(left,2)<=threshold: return
                    for x in range(left+1) if i+1<l else [left]:
                        dd=delta.copy()
                        for j in bits(cf[i]): dd[j]+=x
                        assign(i+1,left-x,q+x*delta[i]+comb(x,2),dd,xs+(x,))
                assign(0,v,qb,deg,())
by=Counter()
for l in range(1,10):
    st=Counter()
    for ids in supports:
        if len(ids)==l:
            st["supports"]+=1
            search(ids,st)
    by.update(st)
    print("cells",l,dict(st),flush=True)
print("TOTAL",dict(by),flush=True)
```
