```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
n=25
V=tuple(range(n))
E=list(C(V,2))
seed=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
red={e for z,e in enumerate(E) if seed>>z&1}
def edge(i,j):
    return min(i,j),max(i,j)
def original(i,j):
    return edge(i,j) in red
def ap(q):
    a,b,c,d,e,f=q
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def cert(mask):
    r={e for z,e in enumerate(E) if mask>>z&1}
    K=sum(all(e in r for e in C(q,2)) for q in C(V,5))
    P=sum(not any(e in r for e in ap(q)) for q in C(V,6))
    print("25 CERT",hex(mask),"red edges",len(r),"K5",K,"AP6",P,flush=True)
    assert K==P==0

deg=[sum(original(i,j) for j in V if i!=j) for i in V]
def common(q):
    return sum(all(i!=j and original(i,j) for i in q) for j in V)
print("seed blue cliques 5,6",*[sum(not any(e in red for e in C(q,2)) for q in C(V,s)) for s in (5,6)],
      "max common red for red 2-,3-cliques",*[max(common(q) for q in C(V,s) if all(e in red for e in C(q,2))) for s in (2,3)],flush=True)
cores=[]
for p in V:
    if deg[p] not in (17,18):
        continue
    A=tuple(i for i in V if i!=p and original(p,i))
    if any(not any(e in red for e in ap(q)) for q in C(A,6)):
        continue
    B=tuple(i for i in V if i!=p and i not in A)
    cores.append((p,A,B))
print("ordered avoiding pivot cores (pivot,order,red edges)",
      [(p,len(A),sum(e in red for e in C(A,2))) for p,A,B in cores],flush=True)

# The pivot is a singleton third chain, not placed at a fixed rank.
# The other vertices are two internally ordered chains A and B. All
# interleavings of all three chains are included, with no contiguity rules.
def instance(p,A,B):
    T=1000000000
    F=[]
    nv=0
    phases=[]
    def fresh(prefer=None):
        nonlocal nv
        nv+=1
        if prefer is not None:
            phases.append(nv if prefer else -nv)
        return nv
    def add(*xs):
        if T not in xs:
            F.append([x for x in xs if x!=-T])
    d=len(A)
    tags={x:0 if x in A else 1 if x in B else 2 for x in V}
    reds={}
    less={}
    for i,j in E:
        if p in (i,j) or tags[i]==tags[j]==0:
            reds[i,j]=T if original(i,j) else -T
        else:
            reds[i,j]=fresh(original(i,j))
        less[i,j]=T if tags[i]==tags[j] else fresh(True)
    def R(i,j):
        return reds[edge(i,j)]
    def lt(i,j):
        return less[i,j] if i<j else -less[j,i]
    for i,j,k in C(V,3):
        add(-lt(i,j),-lt(j,k),lt(i,k))
        add(lt(i,j),lt(j,k),-lt(i,k))
    for q in C(V,5):
        add(*[-R(i,j) for i,j in C(q,2)])
    def cap(xs,b,guards=()):
        nonlocal nv
        if -T in guards:
            return
        gs=[-g for g in guards if g!=T]
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        if b<0:
            F.append(gs)
        elif b==0:
            F.extend([gs+[-x] for x in ys])
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            F.extend(gs+c for c in cc.clauses)
    for i in V:
        cap([R(i,j) for j in V if j!=i],d)
    # Share ANDs of incident edges between the common-neighbour cuts.
    ands={}
    def conj(xs):
        if -T in xs:
            return -T
        ys=tuple(sorted(x for x in xs if x!=T))
        if not ys:
            return T
        if len(ys)==1:
            return ys[0]
        if ys not in ands:
            w=fresh()
            ands[ys]=w
            add(*[-x for x in ys],w)
        return ands[ys]
    for k,bound in ((2,12),(3,5)):
        for q in C(V,k):
            guards=[R(i,j) for i,j in C(q,2)]
            if -T in guards:
                continue
            nbr=[[R(i,j) for i in q] for j in V if j not in q]
            if sum(-T not in row for row in nbr)>bound:
                cap([conj(row) for row in nbr],bound,guards)

    # Reachability of inward-turning blue walks. At odd length i<j,
    # at even length j<i; the next endpoint h must be strictly between.
    prev=None
    for length in (1,2,3,4):
        nxt={}
        for i in V:
            for j in V:
                if i==j or R(i,j)==T:
                    continue
                orient=lt(i,j) if length%2 else lt(j,i)
                if orient==-T:
                    continue
                if length>1 and (i,j) not in prev:
                    continue
                antecedent=[-R(i,j)] if length==1 else [prev[i,j]]
                for h in V:
                    if h==i or h==j or R(j,h)==T:
                        continue
                    u,v=(lt(i,h),lt(h,j)) if length%2 else (lt(j,h),lt(h,i))
                    if -T in (u,v):
                        continue
                    if (j,h) not in nxt:
                        nxt[j,h]=fresh() if length<4 else -T
                    add(*[-x for x in antecedent],-u,-v,R(j,h),nxt[j,h])
        prev=nxt
    fixedH=[R(i,j) if original(i,j) else -R(i,j) for i,j in C(B,2)]
    def decode(model):
        pos=set(x for x in model if x>0)|{T}
        order=sorted(V,key=lambda i:sum(lt(j,i) in pos for j in V if j!=i))
        assert all(lt(order[a],order[b]) in pos for a,b in E)
        mask=sum(1<<z for z,(i,j) in enumerate(E) if R(order[i],order[j]) in pos)
        return mask
    return F,phases,fixedH,decode,nv

seen=set()
found=False
for p,A,B in sorted(cores,key=lambda z:(-len(z[1]),z[0])):
    cm=tuple(original(i,j) for i,j in C(A,2))
    if cm in seen:
        continue
    seen.add(cm)
    F,phases,H,decode,nv=instance(p,A,B)
    print("pivot",p,"d",len(A),"vars",nv,"clauses",len(F),flush=True)
    with Solver(name='m22',bootstrap_with=F) as s:
        for fix,budget in ((H,10000),([],65000)):
            s.set_phases(phases)
            s.conf_budget(budget)
            ans=s.solve_limited(assumptions=fix)
            print("  outsider edges", "fixed" if fix else "free","result",ans,
                  "conflicts",s.accum_stats()['conflicts'],"elapsed",round(monotonic()-start,1),flush=True)
            if ans is True:
                cert(decode(s.get_model()))
                found=True
                break
    if found or monotonic()-start>235:
        break
print("distinct ordered cores attempted",len(seen),"witness",found,flush=True)
```
