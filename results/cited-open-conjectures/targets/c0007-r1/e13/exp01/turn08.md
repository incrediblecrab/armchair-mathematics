```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Finish the disjoint-12-block branches with s=27 or 28 by enforcing
# ONE order on all 25 vertices. Do not prescribe which vertices are anchors.
start = monotonic()
T = tuple(range(12))
V = tuple(range(25))
ALL = 4095
E = list(combinations(T, 2))
reps = (0x116b42fa659d2680, 0x55295ebb415c780, 0x55295ebbc11c780,
        0x55295ebbc15c780, 0x214d296d7a16a740)
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
def mask(xs):
    return sum(1 << x for x in xs)
def transport(o):
    l = [mask(o[i] for i in bits(m)) for m in range(64)]
    r = [mask(o[i+6] for i in bits(m)) for m in range(64)]
    return [l[m&63] | r[m>>6] for m in range(4096)]

sup = {m: sum(1 << x for x in range(4096) if x&m == m)
       for m in range(1,4096) if m.bit_count() <= 2}
class Type:
    def __init__(self, k, g):
        self.k = k
        G = nx.Graph()
        G.add_nodes_from(T)
        G.add_edges_from(e for h,e in enumerate(E) if g>>h&1)
        self.e = 66-G.number_of_edges()
        self.R = R = [mask(G[v]) for v in T]
        self.aut = aut = [tuple(p[i] for i in T) for p in
                          nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        self.orb = orb = list(map(min,zip(*(transport(o) for o in aut))))
        self.orders = []
        def rec(o, rem, stab, right, four):
            if not rem:
                self.orders.append(o)
                return
            todo = rem
            while todo:
                u = todo&-todo
                v = u.bit_length()-1
                todo &= ~mask({p[v] for p in stab})
                b = mask(i for i,t in enumerate(o) if not R[v]>>t&1)
                if four & (b ^ (b&-b)): continue
                h = b&right
                rec(o+(v,),rem^u,[p for p in stab if p[v]==v],right|b,
                    four | (b & ((1<<max(0,h.bit_length()-1))-1)))
        rec((),ALL,aut,0,0)
        good = set()
        for o in self.orders:
            bad = [0]*13
            for pos in combinations(T,5):
                Q = tuple(o[j] for j in pos)
                for role in range(6):
                    a,b,c,d,e,f = Q[:role]+(-1,)+Q[role:]
                    x = 0
                    for u,v in ((a,f),(b,f),(b,e),(c,e),(c,d)):
                        if min(u,v)<0: x |= 1<<max(u,v)
                        elif R[u]>>v&1: break
                    else:
                        for gap in range(pos[role-1]+1 if role else 0,
                                         pos[role]+1 if role<5 else 13):
                            bad[gap] |= sup[x]
            reject = bad[0]
            for z in bad[1:]: reject &= z
            good.update(orb[m] for m in bits(((1<<4096)-1)^reject))
        self.good = [orb[x] in good for x in range(4096)]
        self.alpha = [0]*4096
        for m in range(1,4096):
            b = m&-m
            self.alpha[m] = max(self.alpha[m^b],1+self.alpha[(m^b)&~R[b.bit_length()-1]])
        self.label_orders = [tuple(p[v] for v in o) for o in self.orders for p in aut]

class Side:
    def __init__(self,t,X):
        self.t,self.X,self.Z = t,X,ALL^X
        self.code = (t.k,X)
        self.base = [11-r.bit_count()+(X>>i&1) for i,r in enumerate(t.R)]
        self.edges = [(a,b) for a,b in E if t.R[a]>>b&1 and not X&(1<<a|1<<b)]
        self.tau = self.Z.bit_count()-t.alpha[self.Z]
        self.stab = [o for o in t.aut if mask(o[i] for i in bits(X))==X]
        self.bad = [tuple(bits(m)) for m in range(1,4096) if not X&m and not t.good[m]
                    and all(t.good[m^(1<<i)] for i in bits(m))]
    @lru_cache(None)
    def lb(self,tau):
        d = [max(0,6-q) for q in self.base]
        @lru_cache(None)
        def f(m):
            if not m: return 0
            b=m&-m; i=b.bit_length()-1; q=m^b
            return max([f(q)]+[f(q^(1<<j))+max(0,tau-d[i]-d[j]) for j in bits(q&self.t.R[i])])
        return sum(d)+f(self.Z)

types = [Type(i,g) for i,g in enumerate(reps)]
assert sum(len(t.orders) for t in types)==301
sides = [Side(t,X) for t in types for X in sorted(set(t.orb)) if t.good[X]
         and all(12-t.R[i].bit_count()>=6 and t.R[i]&~X for i in bits(X))]

def cuts(A,B,h):
    ids = {(u,v):n+1 for n,(u,v) in enumerate((u,v) for u in bits(A.Z) for v in bits(B.Z))}
    n = len(ids); cs = []
    def card(l,k,ge):
        nonlocal n
        if ge and k<=0 or not ge and k>=len(l): return
        if ge and k>len(l) or not ge and k<0:
            cs.append([]); return
        cn = (CardEnc.atleast if ge else CardEnc.atmost)(lits=l,bound=k,top_id=n,encoding=EncType.seqcounter)
        cs.extend(cn.clauses); n=max(n,cn.nv)
    card(list(ids.values()),h,False)
    for u in bits(A.Z):
        card([ids[u,v] for v in bits(B.Z)],6-A.base[u],True)
        cs.extend([[-ids[u,v] for v in q] for q in B.bad])
    for v in bits(B.Z):
        card([ids[u,v] for u in bits(A.Z)],6-B.base[v],True)
        cs.extend([[-ids[u,v] for u in q] for q in A.bad])
    W = [[] for _ in range(len(ids)+1)]
    for a,c in A.edges:
        for b,d in B.edges:
            rect=[ids[a,b],ids[a,d],ids[c,b],ids[c,d]]
            cs.append(rect)
            for x in rect:
                n+=1; W[x].append(n)
                cs.extend([[-n,-y] for y in rect if y!=x])
    for x in ids.values(): cs.append([-x]+W[x])
    with Solver(name='g4',bootstrap_with=cs) as S:
        while S.solve():
            m=set(S.get_model())
            cut=tuple(k for k,v in ids.items() if v in m)
            yield cut
            l={tuple(o[i] for i,j in cut) for o in A.stab}
            r={tuple(o[j] for i,j in cut) for o in B.stab}
            for c in {tuple(sorted(ids[x] for x in zip(u,v))) for u in l for v in r}:
                S.add_clause([-x for x in c])

def target(A,B,cut):
    R=[A.t.R[i]|(ALL<<12)|((1<<24) if A.Z>>i&1 else 0) for i in T]
    R += [(B.t.R[i]<<12)|ALL|((1<<24) if B.Z>>i&1 else 0) for i in T]
    R += [A.Z|(B.Z<<12)]
    for i,j in cut:
        R[i]^=1<<(j+12); R[j+12]^=1<<i
    def triangle(m):
        while m:
            x=m&-m; m^=x
            t=R[x.bit_length()-1]&m
            if any(R[v]&t for v in bits(t)): return True
        return False
    if not all(triangle(R[i]&R[j]) for i,j in combinations(V,2) if not R[i]>>j&1):
        return None
    d=[24-r.bit_count() for r in R]
    s=100
    for a,b in combinations(V,2):
        if not R[a]>>b&1: continue
        m=R[a]&R[b]&~((1<<(b+1))-1)
        while m:
            x=m&-m; m^=x; c=x.bit_length()-1
            q=m&R[c]
            if q: s=min(s,d[a]+d[b]+d[c]+min(d[v] for v in bits(q)))
    return (s,R)

pool=[]
st=Counter()
for i,A in enumerate(sides):
    for B in sides[i:]:
        pd=A.X.bit_count()+B.X.bit_count()
        h=90-A.t.e-B.t.e-pd
        if pd<6 or max(A.lb(B.tau),B.lb(A.tau))>h: continue
        st['shapes']+=1
        for cut in cuts(A,B,h):
            e=90-h+len(cut)
            st[e,'cut']+=1
            if e not in (89,90): continue
            res=target(A,B,cut)
            if res is None: continue
            s,R=res
            st[e,s]+=1
            if s in (27,28): pool.append((e,s,A,B,cut,R))
print("root-free reconstruction",dict(st),"joint-order cases",len(pool),
      "time",round(monotonic()-start,1),flush=True)
assert st['shapes']==694 and Counter(e for e,*_ in pool)=={89:4,90:23}

def order_cnf(R,A,B):
    # Forbid directed five-cell staircases, not induced paths. All
    # pair tests here refer to the SAME comparison variables.
    ids={p:i+1 for i,p in enumerate(combinations(V,2))}
    def lt(i,j): return ids[min(i,j),max(i,j)]*(1 if i<j else -1)
    n=len(ids); cs=[]
    for a,b,c in combinations(V,3):
        cs.extend(([-lt(a,b),-lt(b,c),lt(a,c)],[lt(a,b),lt(b,c),-lt(a,c)]))
    for off,S in ((0,A),(12,B)):
        twins=[(i,j) for i,j in E if not (R[off+i]^R[off+j]) & ~(1<<(off+i)|1<<(off+j))]
        for i,j in twins: cs.append([lt(off+i,off+j)])
        O=S.t.label_orders
        keep=[]
        for o in O:
            if all(o.index(i)<o.index(j) for i,j in twins): keep.append(o)
        assert keep
        selectors=[]
        for o in keep:
            n+=1; selectors.append(n)
            cs.extend([[-n,lt(off+i,off+j)] for i,j in zip(o,o[1:])])
        cs.append(selectors)
    cell={(i,j):lt(i,j) for i in V for j in V if i!=j and not R[i]>>j&1}
    prev=cell
    for stage in range(2,6):
        nxt={}
        for (u,v),z in cell.items():
            if stage<5:
                n+=1; nxt[u,v]=n
            for h in V:
                if h==u or h==v: continue
                key=(h,v) if not stage%2 else (u,h)
                if key not in prev: continue
                cond=lt(h,u) if not stage%2 else lt(v,h)
                cs.append([-z,-prev[key],-cond]+([nxt[u,v]] if stage<5 else []))
        prev=nxt
    return cs,lt

def check(cs,proof,end):
    with Solver(name='m22',bootstrap_with=cs) as S:
        ct=0
        for line in (proof or [])+['0']:
            if line.startswith('d'): continue
            if monotonic()>end: return 'replay-timeout',ct
            q=list(map(int,line.split()))
            assert q.pop()==0
            if S.propagate(assumptions=[-v for v in q])[0]:
                return 'non-RUP',ct
            ct+=1
            if not q: return 'checked',ct
            S.add_clause(q)

pool.sort(key=lambda t:(t[0],t[2].code,t[3].code,t[4]))
status=Counter(); lines=0; proofs=[]
for k,(e,s,A,B,cut,R) in enumerate(pool):
    rem=start+280-monotonic()
    if rem<2: break
    cs,lt=order_cnf(R,A,B)
    with Solver(name='g4',bootstrap_with=cs,with_proof=True) as S:
        timer=Timer(max(.2,min(18,rem/(len(pool)-k)-.3)),S.interrupt)
        timer.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join()
        key=(e,A.code,B.code,cut)
        if ans is False:
            pr=S.get_proof()
            outcome,n=check(cs,pr,min(start+285,monotonic()+4))
            proofs.append((key,outcome,n))
            lines+=n
        elif ans is None:
            outcome='UNKNOWN'; n=0
        else:
            model=set(S.get_model())
            o=sorted(V,key=lambda i:sum(lt(j,i) in model for j in V if j!=i))
            nr=sum(all(R[u]>>v&1 for u,v in combinations(Q,2)) for Q in combinations(o,5))
            na=sum(not(any(R[u]>>v&1 for u,v in ((a,f),(b,f),(b,y),(c,y),(c,d))))
                   for a,b,c,d,y,f in combinations(o,6))
            m=mask(i for i,(u,v) in enumerate(combinations(o,2)) if R[u]>>v&1)
            assert nr==na==0 and 300-m.bit_count()==e
            print("CERTIFIED 25-vertex red lex mask",hex(m),e,nr,na,flush=True)
            outcome='SAT'; n=0
        status[e,outcome]+=1
        print(k+1,e,A.code,B.code,outcome,n,flush=True)
        if ans: break
print("joint-order totals",dict(status),"unrun",len(pool)-sum(status.values()),
      "RUP additions",lines,"record digest",sha256(repr(proofs).encode()).hexdigest(),
      "seconds",round(monotonic()-start,1))
```
