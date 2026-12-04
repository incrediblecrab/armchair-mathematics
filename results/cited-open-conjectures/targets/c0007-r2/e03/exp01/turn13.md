```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start=monotonic()
rng=Random(42213)
V=range(25)
E=list(C(V,2))
T=10**8

# In the entire degree-17 branch, at most five vertices have degree <17:
# their total deficit is <=25*17-2*210=5. The other >=20 vertices contain
# a red K4 by the checked N19 result. Root at such a K4; every root is a
# possible maximum-degree pivot. No order has yet been imposed anywhere.
# Outside vertices carry a nonempty 4-bit BLUE signature against the root.
# Each root has exactly 7 blue neighbours; the signature excess is 28-21=7.
multi=[m for m in range(1,16) if m.bit_count()>1]
perms=list(permutations(range(4)))
maps=[tuple(sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)) for p in perms]
patterns=set()
raw=Counter()
def signatures(extra,lo,ms):
    if extra:
        for i in range(lo,len(multi)):
            m=multi[i]; c=m.bit_count()-1
            if c<=extra: signatures(extra-c,i,ms+(m,))
        return
    single=tuple(7-sum(m>>i&1 for m in ms) for i in range(4))
    if min(single)<0 or max(single)>4:return
    tags=tuple(sorted(ms+sum(((1<<i,)*s for i,s in enumerate(single)),())))
    assert len(tags)==21 and sum(m.bit_count() for m in tags)==28
    raw["root-labelled"]+=1
    patterns.add(min(tuple(sorted(g[m] for m in tags)) for g in maps))
signatures(7,0,())
print("all-maximum K4 signatures: labelled",raw["root-labelled"],
      "up to root permutations",len(patterns),flush=True)

def classify(tags):
    sides=[]
    for i,j in C(range(4),2):
        m=(1<<i)|(1<<j)
        # Exact common red neighbourhood of the complementary root pair.
        sides.append(tuple([i,j]+[v for v,z in enumerate(tags,4) if z&m==z]))
    return sides
valid=[q for q in patterns if max(map(len,classify(q)))<=12]
print("after common red edge cap",len(valid),"by sorted six common-core sizes",
      sorted(Counter(tuple(sorted(map(len,classify(q)))) for q in valid).items()),flush=True)
rng.shuffle(valid)
valid.sort(key=lambda q:-sum(len(s)==12 for s in classify(q)))

def instance(tags):
    sig=(1,2,4,8)+tags
    nv=0; F=[]; B={}
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(*xs):
        if T not in xs:F.append([x for x in xs if x!=-T])
    for i,j in E:
        if i<4 and j<4: x=-T
        elif i<4:x=T if tags[j-4]>>i&1 else -T
        elif sig[i]==sig[j] and sig[i].bit_count()==1:x=T
        else:x=new()
        B[i,j]=x
    def blue(i,j):return B[min(i,j),max(i,j)]
    def bound(xs,b,lower=False):
        nonlocal nv
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        if lower:ys,b=[-x for x in ys],len(ys)-b
        if b<0:F.append([])
        elif b==0:F.extend([[-x] for x in ys])
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv;F.extend(cc.clauses)
    excess=[]
    for i in range(4,25):
        xs=[blue(i,j) for j in V if i!=j]
        bound(xs,7,True)
        lo=7-xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        assert lo>=0
        with ITotalizer(lits=ys,ubound=min(lo+5,len(ys)-1),top_id=nv) as tot:
            F.extend(tot.cnf.clauses); nv=tot.top_id
            excess.extend(tot.rhs[lo:lo+5])
            if len(tot.rhs)>lo+5:add(-tot.rhs[lo+5])
    bound(excess,5)
    # Symmetry of identical signature rows. A lex-min unordered graph
    # satisfies each lex comparison with its adjacent-row transposition.
    for i in range(4,24):
        j=i+1
        if sig[i]!=sig[j]:continue
        eq=T
        for h in V:
            if h in (i,j):continue
            x,y=blue(i,h),blue(j,h)
            if x==y:continue
            add(-eq,-x,y)
            z=new()
            add(-eq,x,y,z);add(-eq,-x,-y,z)
            eq=z
    sides=classify(tags)
    for S in sides:
        for i in S:
            xs=[blue(i,j) for j in S if i!=j]
            bound(xs,len(S)-1-5,True)
        xs=[blue(i,j) for i,j in C(S,2)]
        if len(S)==12:
            bound(xs,66-29,True);bound(xs,66-28)
        if len(S)>=6:bound(xs,4*len(S)-10)
    # Compact clique encoding. Every forbidden clique must contain two
    # outsiders. Encode the rooted red-clique constraints explicitly;
    # unrooted K5 and blue K6 can be separated on actual models.
    for r in (1,2,3):
        for Q in C(range(4),r):
            mask=sum(1<<i for i in Q)
            outside=[i for i in range(4,25) if not sig[i]&mask]
            for S in C(outside,5-r):add(*(blue(i,j) for i,j in C(S,2)))
    return F,B

def elems(S):
    while S:
        b=S&-S;S-=b;yield b.bit_length()-1
def cliques(adj,r,S):
    if r==0:
        yield ();return
    while S.bit_count()>=r:
        z=S&-S;S-=z;i=z.bit_length()-1
        for q in cliques(adj,r-1,S&adj[i]):yield (i,)+q

def rup(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in proof:
            a=line.split()
            if not a or a[0]=='d':continue
            assert a[-1]=='0'
            q=list(map(int,a[:-1]))
            assert not s.propagate(assumptions=[-x for x in q])[0],(ct,q)
            s.add_clause(q);ct+=1
        assert not s.propagate()[0]
    return ct

def order_test(rb,bb):
    O={e:i+1 for i,e in enumerate(E)}
    def lt(i,j):return O[i,j] if i<j else -O[j,i]
    G=[]
    for i,j,k in C(V,3):
        G.append([-lt(i,j),-lt(j,k),lt(i,k)])
        G.append([lt(i,j),lt(j,k),-lt(i,k)])
    with Solver(name='m22',bootstrap_with=G) as s:
        for t in range(95):
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is not True:return str(ans),None
            pos=set(s.get_model())
            order=sorted(V,key=lambda i:sum(lt(h,i) in pos for h in V if h!=i))
            assert all(lt(order[i],order[j]) in pos for i,j in E)
            ba=[sum(1<<j for j in V if bb[u]>>order[j]&1) for u in order]
            cnt=0
            for a in V:
                for f in elems(ba[a]&~((1<<(a+1))-1)):
                    for b in elems(ba[f]&((1<<f)-(1<<(a+1)))):
                        for e in elems(ba[b]&((1<<f)-(1<<(b+1)))):
                            for c in elems(ba[e]&((1<<e)-(1<<(b+1)))):
                                for d in elems(ba[c]&((1<<e)-(1<<(c+1)))):
                                    w=[order[i] for i in (a,b,c,d,e,f)]
                                    s.add_clause([-lt(u,v) for u,v in zip(w,w[1:])])
                                    cnt+=1
            if cnt==0:
                red={e for e in E if rb[order[e[0]]]>>order[e[1]]&1}
                K=sum(all(e in red for e in C(q,2)) for q in C(V,5))
                P=sum(not any(x in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                      for a,b,c,d,e,f in C(V,6))
                assert K==P==0
                mask=sum(1<<i for i,e in enumerate(E) if e in red)
                print("25 CERT",hex(mask),"all 53130 K5 and 177100 AP6 counts",K,P,
                      "red edges",len(red),"max degree",max(x.bit_count() for x in rb),flush=True)
                return 'SAT',mask
    return 'limit',None

stats=Counter();orders=Counter();proofs=[];witness=None;tested=0
for tags in valid:
    if monotonic()-start>225 or witness is not None:break
    tested+=1
    F,B=instance(tags)
    more=[]
    result='separation-limit'
    with Solver(name='g4',bootstrap_with=F) as s:
        for it in range(130):
            if monotonic()-start>228:break
            s.conf_budget(9000 if it else 25000)
            ans=s.solve_limited()
            if ans is not True:
                result=str(ans);break
            pos=set(s.get_model())|{T}
            bb=[0]*25
            for (i,j),x in B.items():
                if x in pos:bb[i]|=1<<j;bb[j]|=1<<i
            full=(1<<25)-1
            rb=[full^(1<<i)^b for i,b in enumerate(bb)]
            cuts=set()
            def cut(xs):
                assert T not in xs
                cuts.add(tuple(sorted(set(x for x in xs if x!=-T))))
            for q in cliques(rb,5,full):cut([B[e] for e in C(q,2)])
            for q in cliques(bb,6,full):cut([-B[e] for e in C(q,2)])
            for i,j in E:
                if rb[i]>>j&1 and (rb[i]&rb[j]).bit_count()>12:
                    q=list(elems(rb[i]&rb[j]))[:13]
                    cut([B[i,j]]+[B[min(v,h),max(v,h)] for h in q for v in (i,j)])
            if not cuts:
                stat,witness=order_test(rb,bb)
                orders[stat]+=1
                result='unordered survivor'
                if sum(orders.values())<=3:
                    print("unordered survivor",tags,hex(sum(1<<z for z,(i,j) in enumerate(E)
                                                          if rb[i]>>j&1)),
                          "red edges",sum(x.bit_count() for x in rb)//2,
                          "ordering search",stat,flush=True)
                break
            for c in cuts:s.add_clause(c)
            more.extend(cuts)
    stats[result]+=1
    if result=='False' and monotonic()-start<225:
        with Solver(name='g4',bootstrap_with=F+more,with_proof=True) as ss:
            ss.conf_budget(35000)
            if ss.solve_limited() is False:
                proofs.append((tags,rup(F+more,ss.get_proof())))
    if tested%25==0:print("progress",tested,dict(stats),"proofs",len(proofs),flush=True)
print("tested",tested,"of",len(valid),"unordered outcomes",dict(stats),
      "order outcomes",dict(orders),"signature proofs",len(proofs),
      "checked RUP additions",sum(x for q,x in proofs),
      "first certified signature",proofs[:1],"elapsed",round(monotonic()-start,1),flush=True)
```
