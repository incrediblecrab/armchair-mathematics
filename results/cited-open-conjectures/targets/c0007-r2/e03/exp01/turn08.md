```python
from itertools import combinations as C, product
from collections import Counter
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Branch within the degree-17/18 search on a red edge with 12 common
# red neighbours U. The two endpoints have no common neighbour outside U.
# Keep the entire outside graph H (13 vertices), but relax the 12-by-13
# cross matrix to its 13 column sums w_i = number of blue edges into U.
# Sorting columns by w is legitimate here: no order restriction is imposed.
start=monotonic()
V=range(13)
edges=list(C(V,2))
idx={e:i+1 for i,e in enumerate(edges)}
T=10**8
def instance(d,a,edge_root):
    nv=len(edges)
    F=[]
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if T not in xs:
            F.append([x for x in xs if x!=-T])
    def atmost(xs,b,guards=()):
        nonlocal nv
        if -T in guards: return
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        pre=[-x for x in guards if x!=T]
        if b<0: F.append(pre)
        elif b==0: F.extend(pre+[-x] for x in ys)
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            F.extend(pre+cl for cl in cc.clauses)
    def atleast(xs,b,guards=()):
        atmost([-x for x in xs],len(xs)-b,guards)
    def red(i,j): return idx[tuple(sorted((i,j)))]
    # On U+i the density cut requires a+12-w_i >= 36.
    M=a-24
    W=[[T]+[fresh() for j in range(M)]+[-T] for i in V]
    for i in V:
        for j in range(1,M): add(-W[i][j+1],W[i][j])
        if i:
            for j in range(1,M+1): add(-W[i-1][j],W[i][j])
    if edge_root:
        add(red(0,1)); add(-W[1][1])
        for i in range(2,13): add(-red(0,i),-red(1,i))
    # For each core vertex u let delta_u=d-deg_red(u).
    # D=sum w_i = 12*(24-d)-2*(66-a) + sum_U delta_u.
    # Among H vertices delta_i=d-12+w_i-deg_H(i).
    # Hence sum_U delta_u + sum_H delta_i = 25*d-2*e <= 25*d-420.
    # Unary slots for delta_i need only upper-bound the actual deficits.
    base=12*(24-d)-132+2*a
    total=25*d-420
    allw=[x for row in W for x in row[1:-1]]
    atleast(allw,max(0,base))
    defslots=[]
    for i in V:
        inc=[red(i,j) for j in V if i!=j]
        for j in range(M+1):
            atmost(inc,d-12+j,[-W[i][j+1]])
        # deg_H(i) - w_i + delta_i >= d-12
        z=[fresh() for j in range(min(total,d-12+M))]
        for x,y in zip(z,z[1:]): add(-y,x)
        atleast(inc+[-x for x in W[i][1:-1]]+z,d-12+M)
        defslots.extend(z)
    atmost(allw+defslots,base+total)
    # e_H = e25-a-156+D >= 54-a+D.
    atleast(list(idx.values())+[-x for x in allw],54-a+len(allw))
    def smallsum(S,k):
        # If all weights are <= the indicated bounds and their sum < k,
        # the conjunction of these literal guards implies the sum violation.
        # Only coordinatewise-maximal violating tuples are necessary.
        if k<=0: return
        if k>len(S)*M:
            yield []
            return
        def rec(left,n):
            if n==1:
                if 0<=left<=M: yield (left,)
            else:
                for j in range(max(0,left-(n-1)*M),min(left,M)+1):
                    for q in rec(left-j,n-1): yield (j,)+q
        for b in rec(k-1,len(S)):
            if any(b[i]>b[i+1] for i in range(len(b)-1)):
                # Under sorted weights, replace by suffix minima; do not
                # skip the tuple, since the sum of those minima can decrease.
                b=tuple(min(b[i:]) for i in range(len(b)))
            yield [-W[i][j+1] for i,j in zip(S,b)]
    for q in C(V,5): add(*[-idx[e] for e in C(q,2)])
    for q in C(V,6): add(*[idx[e] for e in C(q,2)])
    # Every red triangle in H must blue-cover a vertex cover of U:
    # common red U vertices form an independent set, of size <=5.
    # Every red K4 in H must blue-cover all 12 vertices of U.
    for r,k in ((3,7),(4,12)):
        for S in C(V,r):
            neg=[-idx[e] for e in C(S,2)]
            seen=set()
            for gs in smallsum(S,k):
                tail=tuple(-g for g in gs if g!=T)
                if tail not in seen:
                    add(*neg,*tail)
                    seen.add(tail)
    # h_i common external neighbours of a red pair ij must satisfy
    # h_ij <= w_i+w_j by the 12-common-neighbour cap.
    for i,j in edges:
        co=[]
        for k in V:
            if k in (i,j): continue
            z=fresh()
            add(-red(i,k),-red(j,k),z)
            co.append(z)
        atmost(co+[-x for x in W[i][1:-1]+W[j][1:-1]],2*M,[red(i,j)])
    # 13-vertex H must contain a red triangle. If deletion of i leaves
    # a triangle-free 12-set, the certified catalogue bounds its edges by 29.
    tr={}
    for q in C(V,3):
        z=fresh(); tr[q]=z
        for e in C(q,2): add(-z,idx[e])
        add(*[-idx[e] for e in C(q,2)],z)
    add(*tr.values())
    for i in V:
        has=fresh()
        add(-has,*(x for q,x in tr.items() if i not in q))
        atmost([x for e,x in idx.items() if i not in e],29,[-has])
    return F,W,nv

def rup(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d': continue
            assert w[-1]=='0'
            cl=list(map(int,w[:-1]))
            assert not s.propagate(assumptions=[-x for x in cl])[0],(ct,cl)
            s.add_clause(cl)
            ct+=1
        assert not s.propagate()[0]
    return ct

for d,a,root in ((17,28,True),(17,29,True),(17,28,False),(17,29,False),
                 (18,28,True),(18,29,True)):
    if monotonic()-start>200: break
    F,W,nv=instance(d,a,root)
    tag=(d,a,'common edge' if root else 'arbitrary 12-core')
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        s.conf_budget(180000)
        ans=s.solve_limited()
        print(tag,"vars",nv,"clauses",len(F),"solver",ans,
              "conflicts",s.accum_stats()['conflicts'],"elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos=set(s.get_model())
            weights=[sum(x in pos for x in row[1:-1]) for row in W]
            er={e for e,x in idx.items() if x in pos}
            deg=[sum(i in e for e in er) for i in V]
            tris=[q for q in C(V,3) if all(e in er for e in C(q,2))]
            k4=[q for q in C(V,4) if all(e in er for e in C(q,2))]
            assert tris and all(sum(weights[i] for i in q)>=7 for q in tris)
            assert all(sum(weights[i] for i in q)>=12 for q in k4)
            assert all(v<=d-12+w for v,w in zip(deg,weights))
            assert a+156-sum(weights)+len(er)>=210
            print("  relaxed projection only: outside mask",
                  hex(sum(1<<i for i,e in enumerate(edges) if e in er)),
                  "w",weights,"degrees",deg,"triangles",len(tris),"K4",len(k4),
                  "common-to-every-triangle vertices",sorted(set.intersection(*map(set,tris))),
                  flush=True)
        elif ans is False:
            proof=s.get_proof()
    if ans is False:
        print("  independently checked RUP additions",rup(F,proof),flush=True)
```
