```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import random
import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

I = bytes(range(16))
edges = list(combinations(I, 2))
def perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]): p[i]=j
    return bytes(p)
def inv(q): return bytes(q.index(i) for i in I)
def tr(q): return q+bytes(range(16,256))
def ball(p):
    z=bytearray(p)
    for i,j in edges:
        z[i],z[j]=z[j],z[i]
        yield bytes(z)
        z[i],z[j]=z[j],z[i]
def cycles(p):
    seen=0; out=[]
    for i in I:
        if seen>>i&1: continue
        a=[]
        while not seen>>i&1:
            seen|=1<<i
            a.append(i); i=p[i]
        if len(a)>1: out.append(tuple(a))
    return tuple(sorted(out,key=lambda a:(-len(a),a)))
def typ(p): return tuple(map(len,cycles(p)))
def patch(B,pi,bits):
    def facts(D):
        a,b,c,d=D
        return [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))],[(a,c,b,d),(a,b,c,d),(a,b,d,c)]
    ma,oa=facts((0,1,2,3)); mb,ob=facts(B); S=set()
    for j,i in enumerate(pi):
        for k in (0,1):
            S.add(perm(oa[i][::(-1 if ((bits>>j&1)^k) else 1)],mb[j][k]))
            S.add(perm(ma[i][k],ob[j][::(-1 if ((bits>>(3+i)&1)^k) else 1)]))
    return S
def amo(s,p,v):
    if len(v)>1: s.append_formula(CardEnc.atmost(v,1,vpool=p,encoding=EncType.seqcounter).clauses)
shell={(5,),(4,2),(3,3),(3,2,2),(2,2,2,2)}
def allocation(a,rng):
    # Partition all 78 outside edges into five 12-edge sets and one
    # 18-edge set. Each uses <=8 labels so there is room for twin tetrads.
    V=sorted(set(I)-set(a)); E=list(combinations(V,2))
    blocks=[]
    for _ in range(6):
        uncovered=set(E)-set().union(*(set(combinations(D,2)) for D in blocks))
        Ds=[tuple(sorted(rng.sample(V,8))) for _ in range(40)]
        blocks.append(max(Ds,key=lambda D:len(uncovered.intersection(combinations(D,2)))))
    slots=[i for i,n in enumerate([18,12,12,12,12,12]) for _ in range(n)]
    allow=np.array([[set(e)<=set(blocks[k]) for k in range(6)] for e in E])
    if not allow.any(axis=1).all(): return None
    cost=np.random.default_rng(rng.getrandbits(63)).integers(0,100,(78,78))+10000*(~allow[:,slots])
    ii,jj=linear_sum_assignment(cost)
    if max(cost[ii,jj])>=10000: return None
    ans=[[] for _ in blocks]
    for i,j in zip(ii,jj): ans[slots[j]].append(E[i])
    return ans
def gadget(a,E,root,other,H,rng):
    D=set().union(*map(set,E))
    avail=sorted(set(I)-set(a)-D)
    if len(avail)<5: return
    z=rng.sample(avail,5)
    A=tuple(a)+(z[0],); B=tuple(z[1:])
    ta=[A[:k]+A[k+1:] for k in range(4)]
    tb=[B[:k]+B[k+1:] for k in range(4)]
    for k in range(3):
        if rng.randrange(2): ta[k]=ta[k][::-1]
    for k in range(4):
        if rng.randrange(2): tb[k]=tb[k][::-1]
    pairs=[(e,f) for e,f in combinations(E,2) if set(e).isdisjoint(f)]
    pool=IDPool(); cand={}; rows=defaultdict(list); bypair=defaultdict(list)
    bysupport=defaultdict(list); occurrences=defaultdict(list)
    for k in range(4):
        for e,f in pairs:
            xs=tuple(perm(t[k],e,f).translate(root) for t in (ta,tb))
            if any(typ(x.translate(other)) in shell or not H.isdisjoint(ball(x)) for x in xs): continue
            v=pool.id(); cand[v]=xs
            rows[k,e].append(v); rows[k,f].append(v)
            bypair[e,f].append(v); bysupport[k,tuple(sorted(e+f))].append(v)
            for x in xs: occurrences[x].append(v)
    if len(rows)!=4*len(E): return
    with Solver(name='g4') as s:
        for v in rows.values(): s.add_clause(v); amo(s,pool,v)
        for v in list(bypair.values())+list(bysupport.values()): amo(s,pool,v)
        for _ in range(12):
            if not s.solve(): return
            model=[v for v in s.get_model() if v in cand]
            owners={}
            for v in model:
                for x in cand[v]:
                    for h in ball(x):
                        if h in owners:
                            s.add_clause([-owners[h],-v])
                            break
                        owners[h]=v
                    else: continue
                    break
                else: continue
                break
            else:
                X={x for v in model for x in cand[v]}
                assert len(X)==4*len(E) and len(owners)==120*len(X)
                return X,set(owners)
def certify(C,H,q,layers):
    assert H=={h for x in C for h in ball(x)} and len(H)==120*len(C)
    for r,rt in enumerate((I,q)):
        ri=tr(inv(rt)); Z=[x.translate(ri) for x in C]
        faces=[cycles(h) for z in Z if typ(z) in {(4,2),(3,2,2)}
               for h in ball(z) if typ(h)==(2,2,2)]
        assert len(faces)==len(set(faces))
        hist=[]
        for j,base in enumerate((120120,3003,66)):
            h=Counter(m for f in faces for m in combinations(f,j))
            assert all((base-x)%(4-j)==0 for x in h.values()) and base%(4-j)==0
            hist.append(sorted(Counter(h.values()).items()))
        a=layers[r]; root=tr(rt); cnt=Counter()
        for e in edges:
            if set(e).isdisjoint(a):
                s=perm(a,e).translate(root)
                for x in ball(s):
                    if x in C: cnt[typ(x.translate(ri))]+=1
        print("root",r,"target",a,"row owners by type",sorted(cnt.items()),
              "pre-faces",len(faces),"j=0,1,2 nonzero hit histograms",hist,flush=True)
def run(b,q):
    rng=random.Random(17100+b)
    roots=(tr(I),tr(q)); other=(tr(inv(q)),tr(I))
    C={I,q}
    if b:
        C|=patch((4,5,6,7),(1,0,2),46)|{x.translate(tr(q)) for x in patch((4,5,8,9),(1,2,0),55)}
    H={h for x in C for h in ball(x)}
    layers=[(10,11,12),(11,13,14)]
    for r,a in enumerate(layers):
        start=monotonic(); best=0; keep=None
        for rep in range(4000):
            if monotonic()-start>57 or best==78: break
            groups=allocation(a,rng)
            if groups is None: continue
            rng.shuffle(groups)
            V=set(); HH=H.copy(); covered=0
            for E in groups:
                got=None
                for attempt in range(22):
                    got=gadget(a,E,roots[r],other[r],HH,rng)
                    if got: break
                if got:
                    X,F=got
                    V.update(X); HH.update(F); covered+=len(E)
            if covered>best:
                best=covered; keep=V,HH
                print("branch",b,"root",r,"allocation",rep,"paired rows",covered,flush=True)
        if keep:
            V,H=keep; C.update(V)
    print("branch",b,"joint centers",len(C),"distinct products",len(H),flush=True)
    certify(C,H,q,layers)
for b,q in enumerate((perm((0,1,2,3,4)),perm((0,1,2,3),(4,5)))):
    run(b,q)
```
