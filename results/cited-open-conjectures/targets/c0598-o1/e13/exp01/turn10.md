```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adj(H):
    A=list(H)
    for j,z in enumerate(H):
        for i in bits(z): A[i]|=1<<j
    return A

def path6(A):
    def go(v,m,d):
        return d==6 or any(go(w,m|A[v]|(1<<w),d+1) for w in bits(A[v]&~m))
    return any(go(i,1<<i,1) for i in range(len(A)))

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        s=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        if k==4: t+=(int(edge(4,5)),)
        F.setdefault(s,set()).add(t)
    return F
F5,F4=templates(5),templates(4)
OM=[tuple(j for j in range(4) if j!=i) for i in range(4)]
MULTI=[s for s in range(1,16) if s.bit_count()>1]
SINGLE=sum(1<<s for s in (1,2,4,8))
D4=[tuple((s+h*j)%4 for j in range(4)) for s in range(4) for h in (1,-1)]

def roots():
    seen=set()
    for d in range(4):
        sq=(0,1,2+(d&1),5+(d&2))
        for n in (8,9):
            for e in range(4 if n==8 else 64):
                H=sq+((1,18,20+((e&1)<<5),56+((e&2)<<5)) if n==8 else
                      (1,18,20+((e&1)<<5),24+((e&6)<<4),40+((e&8)<<1)+((e&48)<<2)))
                A=adj(H); pi=list(range(n))
                if n==8: pi[1],pi[3],pi[5],pi[7]=3,1,7,5
                else: pi[7],pi[8]=8,7
                alt=tuple(sum(1<<i for i in range(j) if A[pi[j]]>>pi[i]&1) for j in range(n))
                key=min(H,alt)
                if key not in seen:
                    seen.add(key)
                    if not path6(A): yield d,H

class Arena:
    def __init__(self,H):
        n=self.n=len(H); a=adj(H); raw=(1<<(1<<n))-1
        cols=[raw//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
        def pat(I,U,cols):
            q=[U]
            for i in I: q=[z&~cols[i] for z in q]+[z&cols[i] for z in q]
            return q
        def sig(I):
            return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if a[i]>>j&1)
        legal=cols[0]|cols[1]|cols[2]|cols[3]
        for I in combinations(range(n),5):
            f=F5.get(sig(I))
            if f:
                q=pat(I,legal,cols)
                for x, in f: legal&=~q[x]
        T=self.T=list(bits(legal)); E=(1<<len(T))-1
        cols=[sum(1<<j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
        bans={}
        for I in combinations(range(n),4):
            f=F4.get(sig(I))
            if f:
                q=pat(I,E,cols)
                for x,y,b in f:
                    if b and q[x] and q[y]: bans[q[x]]=bans.get(q[x],0)|q[y]
        bad=[0]*len(T)
        for u,v in bans.items():
            for j in bits(u): bad[j]|=v
        h=[v|(1<<i) for i,v in enumerate(a)]
        N=self.N=[v|(z<<n) for v,z in zip(h,cols)]+[v|((E^z)<<n) for v,z in zip(T,bad)]
        C=self.C=list(combinations_with_replacement(range(n),3)); ix=self.ix={c:j for j,c in enumerate(C)}
        step=[list(bits(z)) for z in h]
        self.M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])}) for i,j,k in C]
        U=(1<<len(N))-1
        self.safe=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
        self.colors=[sum(1<<(n+j) for j,t in enumerate(T) if t&15==s) for s in range(16)]
        self.low=(1<<n)-1

    def solve(self,P,req,history=False):
        U=self.low
        for s in bits(P): U|=self.colors[s]
        W=[z&U for z in self.safe]
        hist=[W] if history else None
        while True:
            if any(not W[c]>>v&1 for c,v in req): return None
            dom={}
            for z in set(W):
                u=0
                for r in bits(z): u|=self.N[r]
                dom[z]=u
            D=[dom[z] for z in W]; new=[]
            for z,m in zip(W,self.M):
                for d in m:
                    z &= D[d]
                    if not z: break
                new.append(z)
            if new==W: return hist if history else W
            W=new
            if history: hist.append(W)

L=list(roots()); assert len(L)==154
rootA={H:Arena(H) for _,H in L}
reqs={H:tuple((OM[min(j,3)],4+j) for j in range(len(H)-4)) for _,H in L}
byd=[[H for dd,H in L if dd==d] for d in range(4)]

# A normalization is allowed to pick ANY cyclic order of an actual K4.
# For the diamond, rotating the square also exchanges diagonal codes 1 and 2.
@lru_cache(None)
def orientations(d,P):
    A=adj((0,1,2+(d&1),5+(d&2)))
    ans=set()
    for pi in (permutations(range(4)) if d==3 else D4):
        dd=(A[pi[0]]>>pi[2]&1)+2*(A[pi[1]]>>pi[3]&1)
        Q=sum(1<<sum(1<<j for j in range(4) if s>>pi[j]&1) for s in bits(P))
        ans.add((dd,Q))
    return tuple(sorted(ans))

@lru_cache(None)
def survivors(d,P):
    out=[]
    for H in byd[d]:
        B=rootA[H]
        if B.solve(P,[(B.ix[c],r) for c,r in reqs[H]]) is not None: out.append(H)
    return tuple(out)

start=monotonic()
# Find the minimum additional square-neighborhood alphabet passing the
# marked-root game in EVERY rooting, not just for a conveniently chosen start.
for d in (0,1,3):
    passed=[]; hit=False; checked=Counter()
    for k in range(5):
        cases={min(orientations(d,SINGLE|sum(1<<s for s in q))) for q in combinations(MULTI,k)}
        for dd,P in sorted(cases):
            ok=all(survivors(a,b) for a,b in orientations(dd,P))
            checked[k,ok]+=1
            if ok: passed.append((tuple(s for s in bits(P) if s.bit_count()>1),
                                  min(len(survivors(a,b)) for a,b in orientations(dd,P))))
        if passed: hit=True; break
        if monotonic()-start>115: break
    print("square diagonal",d,"exact alphabet-orbit counts (number extra,pass)",dict(checked),
          "minimal passing orbits (extra masks, fewest surviving roots in a rooting)",passed,flush=True)

# Branch on general cop moves, not just moves among the four omissions.
# An old reply and a fresh vertex of the same projected type remain separate
# branches. P restricts exterior square masks, NOT the number of vertices.
more=lru_cache(60)(Arena)
counts=Counter()

def search(H,req,P,deadline,remaining,room):
    if monotonic()>deadline or room[0]<=0: return "budget"
    room[0]-=1
    B=rootA[H] if H in rootA else more(H)
    reqi=[(B.ix[c],v) for c,v in req]
    W=B.solve(P,reqi)
    if W is None:
        counts["abstract closure"]+=1
        return "closed"
    if remaining==0: return "depth"
    hist=B.solve(0,[],True)
    if any(hist[-1]):
        assert all(hist[-1])
        print("ACTUAL COUNTEREXAMPLE masks",H,"P6",path6(adj(H)),
              "three-cop fixed-point totals",[sum(map(int.bit_count,w)) for w in hist],
              "minimum final fiber",min(z.bit_count() for z in hist[-1]),flush=True)
        return "candidate"
    known=set(reqi); best=None
    for c,r in reqi:
        rank=next(j for j,w in enumerate(hist) if not w[c]>>r&1)
        assert rank
        for d in B.M[c]:
            if B.N[r]&hist[rank-1][d]: continue
            z=B.N[r]&W[d]
            assert z
            if any((d,v) in known for v in bits(z&B.low)): continue
            key=(z.bit_count(),(z>>B.n).bit_count(),rank,c,r,d)
            if best is None or key<best[0]: best=key,d,z
    assert best is not None
    _,d,z=best
    counts["expanded obligations"]+=1
    for v in bits(z):
        old=v<B.n
        K=H if old else H+(B.T[v-B.n],)
        result=search(K,req+((B.C[d],v if old else B.n),),P,deadline,remaining-1,room)
        if result!="closed": return result
    return "closed"

# Start from only singleton attachments; then allow one additional square
# type at a time. Any successful exclusion applies to unbounded completions
# with the specified alphabet. Count time/depth stops instead of treating
# them as impossible.
end=start+245
for k in (0,1,2):
    cases=sorted({min(orientations(d,SINGLE|sum(1<<s for s in q)))
                  for d in (0,1,3) for q in combinations(MULTI,k)})
    summary=Counter(); unresolved=[]
    for d,P in cases:
        if monotonic()>end: summary["not tested"]+=1; continue
        ori=orientations(d,P)
        a,b=min(ori,key=lambda x:len(survivors(*x)))
        alive=survivors(a,b)
        if not alive: summary["root-excluded"]+=1; continue
        local_end=min(end,monotonic()+max(2,22//(k+1)))
        reason="closed"; tested=0
        for H in alive:
            tested+=1
            reason=search(H,reqs[H],b,local_end,5,[160])
            if reason!="closed": break
        summary[reason]+=1
        if reason!="closed":
            unresolved.append((d,tuple(s for s in bits(P) if s.bit_count()>1),len(alive),tested,reason))
    print("general branching, extra square types",k,"orbit totals",dict(summary),
          "unresolved (diagonal,extra masks,root survivors,attempted,reason)",unresolved,flush=True)
    if monotonic()>end: break
print("general branch work",dict(counts))
```
