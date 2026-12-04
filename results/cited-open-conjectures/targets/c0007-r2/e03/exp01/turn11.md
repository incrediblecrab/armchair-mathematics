```python
from itertools import combinations as C
from collections import Counter
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
rng=Random(42211)
V=range(25)
E=list(C(V,2))
I={e:i+1 for i,e in enumerate(E)}
seed=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
def edge(i,j): return I[min(i,j),max(i,j)]
seedred={i+1 for i in range(300) if seed>>i&1}
deg=[sum(edge(i,j) in seedred for j in V if i!=j) for i in V]
K5=[tuple(I[e] for e in C(q,2)) for q in C(V,5)]
AP=[(I[a,f],I[b,f],I[b,e],I[c,e],I[c,d]) for a,b,c,d,e,f in C(V,6)]
assert sum(all(x in seedred for x in q) for q in K5)==0
badpath=[q for q in AP if not any(x in seedred for x in q)]
assert len(badpath)==1
badverts={i for x in badpath[0] for i in E[x-1]}
K4=[q for q in C(V,4) if all(I[e] in seedred for e in C(q,2))]
tri=[q for q in C(V,3) if all(I[e] in seedred for e in C(q,2))]
print("seed red K4s",len(K4),"all degree 17",sum(all(deg[i]==17 for i in q) for q in K4),
      "degree-18-containing",sum(any(deg[i]==18 for i in q) for q in K4),flush=True)

# Branch on the actual position and incident-edge word of a maximum-degree
# pivot. Only the pivot row is permanently fixed. Other red-clique rows are
# successively unfixed in the SAME incremental solver; their UNSAT does not
# imply UNSAT for the pivot alone. No neighbourhood contiguity restriction.
T=10**8
def instance(p,neighbors):
    d=len(neighbors)
    nv=300
    F=[]
    sign={edge(p,j):(T if j in neighbors else -T) for j in V if j!=p}
    R={x:sign.get(x,x) for x in range(1,301)}
    def add(*xs):
        if T not in xs:
            F.append([x for x in xs if x!=-T])
    def cap(xs,b,guards=()):
        nonlocal nv
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        pre=[-x for x in guards if x!=T]
        if -T in guards: return
        if b<0: F.append(pre)
        elif b==0: F.extend(pre+[-x] for x in ys)
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            F.extend(pre+c for c in cc.clauses)
    for q in K5: add(*[-R[x] for x in q])
    # Exact AP clauses factored by their middle oriented edge b--e.
    # A left arm a<f,b<f with a<b<e<f is present iff there is such an f
    # with blue bf and some blue af for a<b. A right arm needs b<c<h<e
    # with blue ce,ch. They use disjoint vertices and concatenate.
    cache={}
    def AND(x,y):
        nonlocal nv
        if -T in (x,y) or x==-y:return -T
        if x==T or x==y:return y
        if y==T:return x
        k=tuple(sorted((x,y)))
        if k not in cache:
            nv+=1;cache[k]=nv
            add(-x,-y,nv);add(x,-nv);add(y,-nv)
        return cache[k]
    def OR(x,y):return -AND(-x,-y)
    for b in range(1,21):
        for e in range(b+3,24):
            left=right=-T
            for f in range(e+1,25):
                af=-T
                for a in range(b):af=OR(af,-R[edge(a,f)])
                left=OR(left,AND(af,-R[edge(b,f)]))
            for c in range(b+1,e-1):
                ch=-T
                for h in range(c+1,e):ch=OR(ch,-R[edge(c,h)])
                right=OR(right,AND(ch,-R[edge(c,e)]))
            add(-left,R[edge(b,e)],-right)
    # Cap degrees, and the common neighbourhoods of all red edges and
    # triangles involving the pivot. These latter cuts live entirely in
    # its ordered neighbourhood; the rest are enforced lazily below.
    for i in V:
        if i!=p: cap([R[edge(i,j)] for j in V if j!=i],d)
    A=tuple(sorted(neighbors))
    for i in A:cap([R[edge(i,j)] for j in A if i!=j],12)
    for i,j in C(A,2):
        cap([AND(R[edge(i,h)],R[edge(j,h)]) for h in A if h not in (i,j)],
            5,[R[edge(i,j)]])
    # The 17-degree branch has at most five total degree deficits.
    # Unary counters for blue degrees above seven avoid a large global
    # 300-literal cardinality constraint.
    if d==17:
        from pysat.card import ITotalizer
        excess=[]
        for i in V:
            if i==p: continue
            xs=[-R[edge(i,j)] for j in V if i!=j]
            b=7-xs.count(T)
            ys=[x for x in xs if abs(x)!=T]
            with ITotalizer(lits=ys,ubound=b+5,top_id=nv) as tot:
                F.extend(tot.cnf.clauses); nv=tot.top_id
                excess+=tot.rhs[b:b+5]
                add(-tot.rhs[b+5])
        cap(excess,5)
    return F,R

def certify(model,R,d,p):
    pos=set(model)|{T}
    m=sum(1<<i for i in range(300) if R[i+1] in pos)
    red={e for i,e in enumerate(E) if m>>i&1}
    K=sum(all(e in red for e in C(q,2)) for q in C(V,5))
    P=sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,h)))
          for a,b,c,h,e,f in C(V,6))
    degrees=[sum(i in e for e in red) for i in V]
    assert K==P==0 and degrees[p]==max(degrees)==d
    assert max(sum(all(edge(u,h) in {I[e] for e in red} for u in q)
                       for h in V if h not in q)
               for q in C(V,2) if all(e in red for e in C(q,2)))<=12
    for q in C(V,3):
        if all(e in red for e in C(q,2)):
            assert sum(all((min(u,h),max(u,h)) in red for u in q)
                       for h in V if h not in q)<=5
    print("25 CERT",hex(m),"red edges",m.bit_count(),"red K5",K,
          "blue AP6",P,"red degrees",degrees,flush=True)

def checked(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            assert w[-1]=='0'
            q=list(map(int,w[:-1]))
            assert not s.propagate(assumptions=[-x for x in q])[0],(ct,q)
            s.add_clause(q); ct+=1
        assert not s.propagate()[0]
    return ct

pivots=[]
for p in V:
    if deg[p] not in (17,18):continue
    A=frozenset(i for i in V if i!=p and edge(i,p) in seedred)
    pivots.append((p,A))
rng.shuffle(pivots)
variants=[]
for p,A in pivots:
    if len(A)==18:
        drop=sorted(A,key=lambda i:(i not in badverts,rng.random()))
        for i in drop[:3]: variants.append((p,A-{i}))
    else:
        addable=sorted(set(V)-A-{p},key=lambda i:(i not in badverts,rng.random()))
        for i in addable[:2]:variants.append((p,A|{i}))
rng.shuffle(variants)
work=pivots+variants
stats=Counter();checked_words=[];found=False;tested=0
for p,A in work:
    if monotonic()-start>232:break
    tested+=1
    d=len(A);F,R=instance(p,A)
    phases=[i if i in seedred else -i for i in range(1,301)]
    with Solver(name='g4',bootstrap_with=F) as s:
        # Keep a red Q containing p. Most relevant are Q whose fixed rows
        # do not freeze the original offending blue clique intact.
        choices=[q for q in tri if set(q)<=A]
        rng.shuffle(choices)
        choices.sort(key=lambda q:(len(set(q)&badverts),-sum(deg[i]==d for i in q)))
        for k,iters,budget in ((3,10,250),(2,8,650),(1,4,1500),(0,1,14500)):
            for q in choices[:iters] if k else [()]:
                anchors=set(q[:k])
                units=[phases[z] for z,e in enumerate(E)
                       if anchors.intersection(e) and abs(R[z+1])!=T]
                s.set_phases(phases)
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=units)
                stats[d,k,str(ans)]+=1
                if ans is True:
                    certify(s.get_model(),R,d,p);found=True;break
                if not k and ans is False:
                    # Fresh no-assumption proof for the complete pivot word.
                    with Solver(name='g4',bootstrap_with=F,with_proof=True) as ss:
                        ss.conf_budget(180000)
                        if ss.solve_limited() is False:
                            ct=checked(F,ss.get_proof())
                            word=sum(1<<i for i in A)
                            checked_words.append((d,p,hex(word),ct))
                            print("checked impossible entire pivot word",checked_words[-1],flush=True)
            if found:break
    if found:break
print("pivot words tried",tested,"status by (degree, extra rows fixed, answer)",
      sorted(stats.items()),"RUP-certified whole words",checked_words,
      "elapsed",round(monotonic()-start,1),flush=True)
```
