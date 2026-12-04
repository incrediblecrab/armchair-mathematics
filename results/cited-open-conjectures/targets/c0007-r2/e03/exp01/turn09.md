```python
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
kernels=[0x55295ebb415c780,0x55295ebbc11c780,0x55295ebbc15c780,
         0x5aa8aaafc156780,0x115295ebba15c680]
E12=list(C(range(12),2))
def bits(S):
    while S:
        b=S&-S
        yield b.bit_length()-1
        S-=b

# No restriction on the degree or position of the vertex left over from
# two disjoint 12-cores. The two sides need not be consecutive.
profiles=set()
for m in kernels:
    adj=[0]*12
    for z,(i,j) in enumerate(E12):
        if m>>z&1:
            adj[i]|=1<<j
            adj[j]|=1<<i
    ind=[0]*4096
    for S in range(1,4096):
        i=next(bits(S))
        T=S^(1<<i)
        ind[S]=max(ind[T],1+ind[T&~adj[i]])
    for S in range(4096):
        a=S.bit_count()
        if a+m.bit_count()<36 or a>11: continue
        match=[-1]*12
        def aug(i,seen):
            for j in bits(adj[i]&S):
                if seen[j]: continue
                seen[j]=1
                if match[j]<0 or aug(match[j],seen):
                    match[j]=i
                    return True
            return False
        twice=sum(aug(i,[0]*12) for i in bits(S))
        profiles.add((a,m.bit_count(),a-ind[S],twice))
worst={}
for a,ea,ta,fa in profiles:
    for b,eb,tb,fb in profiles:
        if a+b>18: continue
        lb=max((fa*tb+1)//2,(fb*ta+1)//2)
        upper=ea+eb+a+b+144-lb
        worst[a+b]=max(worst.get(a+b,0),upper)
print("two disjoint 12-cores: red-edge upper bounds by leftover vertex degree",
      sorted(worst.items()),flush=True)
nosplit=max(worst.values())<210
print("unconditional disjoint-core exclusion",nosplit,flush=True)

# Exact fixed-weight tests. U is any triangle-free 12-set, not necessarily
# the common neighbourhood of an edge. H is the other 13 vertices.
# In particular, if the disjoint-core exclusion succeeded, every H-i
# contains a triangle. No restriction is put on the order of H or U.
V=tuple(range(13))
E=list(C(V,2))
edge={e:i+1 for i,e in enumerate(E)}
tri=list(C(V,3))
quad=list(C(V,4))
tm={q:sum(1<<i for i in q) for q in tri}
def make(d,a,w):
    nv=len(E)
    F=[]
    def new():
        nonlocal nv
        nv+=1
        return nv
    def bound(xs,b,lower=False,guard=()):
        nonlocal nv
        if lower: xs,b=[-x for x in xs],len(xs)-b
        if b<0: F.append(list(guard))
        elif b==0: F.extend(list(guard)+[-x] for x in xs)
        elif b<len(xs):
            cc=CardEnc.atmost(lits=xs,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            F.extend(list(guard)+c for c in cc.clauses)
    def re(i,j): return edge[min(i,j),max(i,j)]
    D=sum(w)
    # e(H)>=54-a+D; single-vertex degree caps also imply lower bounds
    # because the total deficit in H is at most 25*d-420-(D-base).
    base=12*(13-d)+2*a
    spare=25*d-420-D+base
    assert spare>=0
    inc=[[re(i,j) for j in V if j!=i] for i in V]
    for i in V:
        cap=d-12+w[i]
        bound(inc[i],cap)
        bound(inc[i],cap-spare,True)
    bound(list(edge.values()),max(36,54-a+D),True)
    for q in C(V,5): F.append([-edge[e] for e in C(q,2)])
    for q in C(V,6): F.append([edge[e] for e in C(q,2)])
    ts={}
    for q in tri:
        Q=[edge[e] for e in C(q,2)]
        if sum(w[i] for i in q)<7:
            F.append([-x for x in Q])
        else:
            t=new(); ts[q]=t
            F.extend([[-t,x] for x in Q])
            F.append([t]+[-x for x in Q])
            # A common red outsider of this triangle consumes one of
            # its five common-neighbour slots.
            for j in V:
                if j not in q and sum(w[i] for i in q)==7:
                    F.append([-t]+[-re(i,j) for i in q])
    for q in quad:
        if sum(w[i] for i in q)<12:
            F.append([-edge[e] for e in C(q,2)])
    F.append(list(ts.values()))
    if nosplit:
        for i in V:
            F.append([t for q,t in ts.items() if i not in q])
    for i,j in E:
        b=w[i]+w[j]
        if b>=11: continue
        # The number of H triangles on ij is at most w_i+w_j.
        bound([t for q,t in ts.items() if i in q and j in q],b)
    # For every S subset of H, density on U union S forces
    # blue_edges(S) + sum_{i in S} w_i <= 4|S|+a-28.
    # Only encode nontrivial relatively small cuts; omitted cuts relax.
    for r in range(2,8):
        for S in C(V,r):
            b=4*r+a-28-sum(w[i] for i in S)
            if b<r*(r-1)//2 and b<=5:
                bound([-edge[e] for e in C(S,2)],b)
    # Break permutations of equal weights by sorting H degrees descending.
    # Compare outside the pair (their shared edge cancels).
    for i in range(12):
        if w[i]!=w[i+1]: continue
        rest=[j for j in V if j not in (i,i+1)]
        bound([re(i+1,j) for j in rest]+[-re(i,j) for j in rest],len(rest))
    return F,nv

def checked(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for row in proof:
            line=row.split()
            if not line or line[0]=='d': continue
            assert line[-1]=='0'
            q=list(map(int,line[:-1]))
            assert not s.propagate(assumptions=[-x for x in q])[0],(ct,q)
            s.add_clause(q)
            ct+=1
        assert not s.propagate()[0]
    return ct

for d,a in ((17,28),(17,29),(18,28),(18,29)):
    M=a-24
    base=12*(13-d)+2*a
    candidates=[]
    hist=Counter()
    for w in CR(range(M+1),13):
        D=sum(w)
        if not max(0,base)<=D<=base+25*d-420: continue
        hist['budget']+=1
        if 2*max(36,54-a+D)>13*(d-12)+D: continue
        if nosplit and sum(w[-4:-1])<7: continue
        if (not nosplit) and sum(w[-3:])<7: continue
        # Density on the vertices of each weight suffix, allowing all
        # their mutual edges to be red.
        if any(sum(w[-r:])>4*r+a-28 for r in range(1,14)):continue
        candidates.append(w)
    hist['remain']=len(candidates)
    print("branch d,a",d,a,"weight prefilter",dict(hist),flush=True)
    stats=Counter(); adds=0; witness=None
    for w in candidates:
        if monotonic()-start>235: break
        F,nv=make(d,a,w)
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            s.conf_budget(8000)
            ans=s.solve_limited()
            if ans is True:
                pos=set(s.get_model())
                er={e for e,x in edge.items() if x in pos}
                tt=[q for q in tri if all(e in er for e in C(q,2))]
                assert tt and (not nosplit or not set.intersection(*map(set,tt)))
                assert a+156-sum(w)+len(er)>=210
                if witness is None:
                    witness=(w,hex(sum(1<<i for i,e in enumerate(E) if e in er)),
                             len(er),tt)
            elif ans is False:
                proof=s.get_proof()
        if ans is False: adds+=checked(F,proof)
        stats[str(ans)]+=1
        if d==18 and witness is not None: break
    print("  projection status",dict(stats),"RUP additions",adds,
          "first relaxed witness",witness,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235: break
```
