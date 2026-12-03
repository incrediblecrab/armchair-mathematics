```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from hashlib import sha256
from time import monotonic
import random

I = bytes(range(16))
edges = list(combinations(I,2))
def perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]): p[i]=j
    return bytes(p)
def mul(p,q): return bytes(q[i] for i in p)
def inv(p): return bytes(p.index(i) for i in I)
def ball(p):
    u=bytearray(p)
    for i,j in edges:
        u[i],u[j]=u[j],u[i]
        yield bytes(u)
        u[i],u[j]=u[j],u[i]
def cycles(p):
    mask=0
    out=[]
    for i in I:
        if mask>>i&1: continue
        c=[]
        while not mask>>i&1:
            mask |= 1<<i
            c.append(i)
            i=p[i]
        if len(c)>1: out.append(tuple(c))
    return tuple(sorted(out,key=lambda a:(-len(a),a)))
def typ(p): return tuple(map(len,cycles(p)))
def unique(C):
    H={s for x in C for s in ball(x)}
    assert len(H)==120*len(C)
    return H
def facts(D):
    a,b,c,d=D
    return [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))],[(a,c,b,d),(a,b,c,d),(a,b,d,c)]
def patch(B,pi,bits):
    ma,oa=facts((0,1,2,3))
    mb,ob=facts(B)
    S=set()
    for j,i in enumerate(pi):
        for k in (0,1):
            S.add(perm(oa[i][::-1] if ((bits>>j&1)^k) else oa[i],mb[j][k]))
            S.add(perm(ma[i][k],ob[j][::-1] if ((bits>>(3+i)&1)^k) else ob[j]))
    return S
pre={(4,2),(3,2,2)}
cheap={(5,),(3,3)}
def amo(so,pool,v):
    if len(v)>1: so.append_formula(CardEnc.atmost(v,1,vpool=pool,encoding=EncType.seqcounter).clauses)
def check(C,q):
    H=unique(C)
    result=[]
    for r in (I,inv(q)):
        faces=[cycles(s) for x in C if typ(z:=mul(x,r)) in pre
               for s in ball(z) if typ(s)==(2,2,2)]
        assert len(faces)==len(set(faces))
        hist=[]
        for j,base in enumerate((120120,3003,66)):
            h=Counter(m for f in faces for m in combinations(f,j))
            assert base%(4-j)==0 and all((base-n)%(4-j)==0 for n in h.values())
            hist.append(sorted(Counter(h.values()).items()))
        result.append((len(faces),hist))
    return H,result

def add_gadget(C,q,r,rng):
    # In each tetrad use its four triangles. Each edge lies in two.
    # Twin triangles in the two tetrads use the same pairs of outside edges.
    H=unique(C)
    root=(I,q)[r]
    otherinv=(inv(q),I)[r]
    for trial in range(120):
        L=list(I)
        rng.shuffle(L)
        A,B,D=L[:4],L[4:8],L[8:]
        miss={tuple(sorted(D[k:k+2])) for k in range(0,8,2)}
        E=[e for e in edges if set(e)<=set(D) and e not in miss]
        assert len(E)==24
        tri=[[tuple(W[:i]+W[i+1:]) for i in range(4)] for W in (A,B)]
        for t in tri:
            for i in range(4):
                if rng.randrange(2): t[i]=t[i][::-1]
        pool=IDPool()
        so=Solver(name='g4')
        z={}
        rows=defaultdict(list)
        pairs=defaultdict(list)
        supp=defaultdict(list)
        for i in range(4):
            for e,f in combinations(E,2):
                if not set(e).isdisjoint(f): continue
                X=tuple(mul(perm(t[i],e,f),root) for t in tri)
                # Additional hits from the other root would change its cuts.
                if any(typ(mul(x,otherinv)) in pre for x in X): continue
                if any(not H.isdisjoint(ball(x)) for x in X): continue
                v=pool.id()
                z[v]=(i,e,f,X)
                rows[i,e].append(v)
                rows[i,f].append(v)
                pairs[e,f].append(v)
                supp[i,tuple(sorted(e+f))].append(v)
        if len(rows)<96:
            so.delete()
            continue
        for v in rows.values(): so.add_clause(v); amo(so,pool,v)
        for v in list(pairs.values())+list(supp.values()): amo(so,pool,v)
        ans=so.solve()
        if not ans:
            so.delete()
            continue
        model=[z[v] for v in so.get_model() if v in z]
        so.delete()
        assert len(model)==48
        S={x for i,e,f,X in model for x in X}
        assert len(S)==96
        H,hist=check(C|S,q)
        L=[a for t in tri for a in t]
        print("gadget root",r,"trial",trial,"tetrads",A,B,"outside",D,
              "pre-faces both roots",[h[0] for h in hist],flush=True)
        return C|S,L
    return None

def complete(C,q,layers,limit):
    H=unique(C)
    target=set()
    for r,root in enumerate((I,q)):
        for a in layers[r]:
            for e in edges:
                if set(a).isdisjoint(e): target.add(mul(perm(a,e),root))
        # Try all six four-cycles on each designated tetrad. Their owners
        # are not prescribed; allow (4,2) additions only via cut-neutral
        # choices below if already in C, and all compatible five-cycles.
        for a in (layers[r][0],layers[r][4]):
            pass
        for offset in (0,4):
            W=sorted(set().union(*(set(a) for a in layers[r][offset:offset+4])))
            for t in permutations(W[1:]): target.add(mul(perm((W[0],)+t),root))
    qi=inv(q)
    missing=sorted(target-H)
    X=set()
    for s in missing:
        for x in ball(s):
            ts=(typ(x),typ(mul(x,qi)))
            if any(k in cheap for k in ts) and all(k not in pre for k in ts):
                X.add(x)
    X=sorted(x for x in X if H.isdisjoint(ball(x)))
    vid={x:i+1 for i,x in enumerate(X)}
    pool=IDPool(start_from=len(X)+1)
    so=Solver(name='g4')
    for s in missing:
        v=[vid[x] for x in ball(s) if x in vid]
        so.add_clause(v)
        amo(so,pool,v)
    print("completion target",len(target),"already hit",len(target)-len(missing),"new columns",len(X),flush=True)
    for rnd in range(250):
        if monotonic()>limit: break
        so.conf_budget(20000)
        ans=so.solve_limited()
        if ans is not True:
            print("restricted completion",ans,"round",rnd,flush=True)
            break
        V={X[v-1] for v in so.get_model() if 1<=v<=len(X)}
        seen=set(H); dup=set()
        for x in V:
            for s in ball(x):
                if s in seen: dup.add(s)
                seen.add(s)
        if rnd in (0,1,5,15,50) or not dup: print("separation",rnd,len(V),len(dup),flush=True)
        if not dup:
            assert target<=seen
            C=C|V
            break
        for s in sorted(dup): amo(so,pool,[vid[x] for x in ball(s) if x in vid])
    so.delete()
    H,hist=check(C,q)
    print("verified",len(C),"centers",len(H),"distinct products;",len(target&H),"/",len(target),
          "required rows; SHA256",sha256(b''.join(sorted(C))).hexdigest(),flush=True)
    for r,root in enumerate((I,q)):
        dist=[]
        for a in layers[r]:
            owners=Counter()
            for e in edges:
                if not set(a).isdisjoint(e): continue
                s=mul(perm(a,e),root)
                for x in ball(s):
                    if x in C: owners[typ(mul(x,inv(root)))]+=1
            dist.append((sum(owners.values()),owners[(3,2,2)]))
        print("root",r,"(covered, paired) by layer",dist,"cut histograms",hist[r][1],flush=True)

for b,q in enumerate((perm((0,1,2,3,4)),perm((0,1,2,3),(4,5)))):
    limit=monotonic()+125
    C={I,q}
    if b:
        C|=patch((4,5,6,7),(1,0,2),46)|{mul(y,q) for y in patch((4,5,8,9),(1,2,0),55)}
    rng=random.Random(1650+b)
    print("branch",b,"initial",len(C),flush=True)
    layers=[]
    for r in range(2):
        ans=add_gadget(C,q,r,rng)
        if ans is None:
            print("gadget search incomplete",r,flush=True)
            break
        C,L=ans
        layers.append(L)
    if len(layers)==2: complete(C,q,layers,limit)
```
