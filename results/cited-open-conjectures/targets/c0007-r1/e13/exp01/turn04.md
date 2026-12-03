```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Exhaust the s=26, (59,59) branch, or record UNKNOWN for unfinished cases.
# T=0..11; C0=12..16; C2=17..21; p=D02=22; w=D03=23; z=D12=24.
# e(U)=29 and there are no leftover edges: 59+59-37+29-20=90.
# If p is red to a,b vertices in C0,C2 then a,b>=1 and e(U)>=
# 20+10-a-b+ab=29+(a-1)(b-1). Thus min(a,b)=1 and the only
# blue C0-C2 edges are the red-to-p rectangle.
#
# If w is red to r members of C0 and has y blue neighbours in T,
# each such member needs >=7-y blue neighbours in T (blue clique cap 5).
# The exact T-to-(C0+w) contact count is 7+r. With y<=5 this gives
# r<=2, and leaves <=1 T contact in total for members blue to w.
# But each x in C0 red to p needs >=7-|N_B(z) intersect T|>=2
# contacts: p,z,x are a red triangle. Hence the p-red set is contained
# in the w-red set; analogously on the other side. These nested sets
# can be initial segments of the four satellites without loss.
start = monotonic()
V = tuple(range(25))
T = tuple(range(12))
C0 = tuple(range(12,17))
C2 = tuple(range(17,22))
p,w,z = 22,23,24
pairs = list(combinations(V,2))
idx = {e:i for i,e in enumerate(pairs)}
def eid(a,b):
    return idx[(a,b) if a<b else (b,a)]
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
five = [sum(1<<eid(a,b) for a,b in combinations(t,2)) for t in combinations(V,5)]
g = 0x55295ebbc15c780
TB = [0]*12
for k,(a,b) in enumerate(combinations(T,2)):
    if not (g>>k)&1:
        TB[a] |= 1<<b
        TB[b] |= 1<<a
roots = [(1,5),(1,9),(8,5)]
case_shapes = [(a,b,r,s) for a,b in product((1,2), repeat=2) if min(a,b)==1
               for r in range(a,3) for s in range(b,3)]
assert len(case_shapes)==8

@lru_cache(None)
def t_orders(i,j):
    # Sort interchangeable unmarked T twins in the unknown vertex order.
    pred = [0]*12
    for v in T:
        for u in range(v):
            if (u not in (i,j) and v not in (i,j) and
                not ((TB[u]^TB[v]) & ~(1<<u | 1<<v))):
                pred[v] |= 1<<u
    out=[]
    def visit(seq,rem,right,four):
        if not rem:
            out.append(seq)
            return
        for v in bits(rem):
            if pred[v]&rem: continue
            blue = sum(1<<h for h,u in enumerate(seq) if TB[v]>>u&1)
            if four & (blue^(blue&-blue)): continue
            common = right&blue
            visit(seq+(v,),rem^(1<<v),right|blue,
                  four | (blue & ((1<<max(0,common.bit_length()-1))-1)))
    visit((),4095,0,0)
    return out

TRUE=301
FALSE=-TRUE
class Formula:
    def __init__(self):
        self.n=301
        self.cs=[[TRUE]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*lits):
        if TRUE not in lits:
            self.cs.append([v for v in lits if v!=FALSE])
    def card(self,lits,bound,kind):
        bound -= lits.count(TRUE)
        vs=[v for v in lits if abs(v)!=TRUE]
        if (kind in ('eq','le') and bound<0) or (kind in ('eq','ge') and bound>len(vs)):
            self.cs.append([])
            return
        if not vs or (kind=='le' and bound>=len(vs)) or (kind=='ge' and bound<=0):
            return
        fn={'le':CardEnc.atmost,'ge':CardEnc.atleast,'eq':CardEnc.equals}[kind]
        cn=fn(lits=vs,bound=bound,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,cn.nv)
        self.cs.extend(cn.clauses)

def base(i,j,a,b,r,s):
    F=Formula()
    E=[k+1 for k in range(300)]
    def fix(u,v,on): E[eid(u,v)]=TRUE if on else FALSE
    def edge(u,v): return E[eid(u,v)]
    for u,v in combinations(T,2): fix(u,v,TB[u]>>v&1)
    for C,n,h,x,other in [(C0,a,r,w,z),(C2,b,s,z,w)]:
        for u,v in combinations(C,2): fix(u,v,1)
        for k,v in enumerate(C):
            fix(p,v,not (1<=k<=n))
            fix(x,v,not (1<=k<=h))
            fix(other,v,0)
            for t in T:
                if k==0 or t in (i,j): fix(t,v,0)
    for k,u in enumerate(C0):
        for l,v in enumerate(C2): fix(u,v,1<=k<=a and 1<=l<=b)
    for t in T: fix(p,t,0)
    for u,v in combinations((p,w,z),2): fix(u,v,0)
    fix(w,i,0); fix(w,j,1); fix(z,i,1); fix(z,j,0)
    for C,x,h in [(C0,w,r),(C2,z,s)]:
        F.card([edge(t,v) for t in T for v in C+(x,)],7+h,'eq')
    for v in V[12:]:
        F.card([edge(t,v) for t in T],5,'le')
    for v in V:
        # Replacing a T-anchor by a singleton in its own class keeps a red K4.
        singleton = v in T and v not in (i,j) and bool((TB[i]^TB[j])>>v&1)
        F.card([edge(u,v) for u in V if u!=v],7 if singleton else 6,'ge')
    B=sum(1<<k for k,v in enumerate(E) if v==TRUE)
    U=sum(1<<k for k,v in enumerate(E) if abs(v)!=TRUE)
    witnesses=[set() for _ in E]
    hit=set()
    for K in five:
        blue=K&B
        if blue & (blue-1): continue
        free=K&U
        if blue:
            witnesses[blue.bit_length()-1].add(free)
        else:
            hit.add(free)
            for k in bits(free): witnesses[k].add(free^(1<<k))
    for m in hit: F.add(*(k+1 for k in bits(m)))
    # Exact edge-minimality: a witness five-set has all other edges red.
    aux={}
    for k,L in enumerate(witnesses):
        if E[k]==FALSE or 0 in L: continue
        terms=[]
        accepted=set()
        for m in sorted(L,key=int.bit_count):
            q=(m-1)&m
            while q and q not in accepted:
                q=(q-1)&m
            if q: continue
            accepted.add(m)
            if m not in aux:
                vs=[-(t+1) for t in bits(m)]
                if len(vs)==1:
                    aux[m]=vs[0]
                else:
                    aux[m]=F.var()
                    for v in vs: F.add(-aux[m],v)
            terms.append(aux[m])
        F.add(-E[k],*terms)
    return F,E

def add_order(F,E,i,j,a,b,r,s):
    ov=[F.var() for _ in pairs]
    def order(u,v): return ov[eid(u,v)]*(1 if u<v else -1)
    for u,v,h in combinations(V,3):
        F.add(-order(u,v),-order(v,h),order(u,h))
        F.add(order(u,v),order(v,h),-order(u,h))
    for C,n,h in [(C0,a,r),(C2,b,s)]:
        for group in (C[1:n+1],C[n+1:h+1],C[h+1:]):
            for x,y in zip(group,group[1:]): F.add(order(x,y))
    sels=[]
    for o in t_orders(i,j):
        q=F.var(); sels.append(q)
        for u,v in zip(o,o[1:]): F.add(-q,order(u,v))
    F.add(*sels)
    # D1[u,v]: directed blue cell u<v. Extend along a column toward
    # a larger row, then along a row toward a smaller column, twice.
    # A fifth cell is exactly af,bf,be,ce,cd on six increasing vertices.
    D={}
    for u in V:
        for v in V:
            if u==v: continue
            e=E[eid(u,v)]
            if e==FALSE: continue
            if e==TRUE:
                D[u,v]=order(u,v)
            else:
                q=F.var(); D[u,v]=q
                F.add(-e,-order(u,v),q)
                F.add(-q,e); F.add(-q,order(u,v))
    prev=D
    for level in range(2,6):
        nxt={uv:(FALSE if level==5 else F.var()) for uv in D}
        for (u,v),d in D.items():
            for h in V:
                if h==u or h==v: continue
                other=(h,v) if level%2==0 else (u,h)
                if other in prev:
                    cond=order(h,u) if level%2==0 else order(v,h)
                    F.add(-prev[other],-cond,-d,nxt[u,v])
        prev=nxt
    return ov

def run(F,seconds):
    with Solver(name='g4', bootstrap_with=F.cs) as sol:
        timer=Timer(seconds,sol.interrupt)
        timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
            return ans, set(sol.get_model() or []) if ans else None
        finally:
            timer.cancel()
            timer.join()

counts=Counter()
pending=[]
for i,j in roots:
    print("root",i,j,"symmetry-reduced T orders:",len(t_orders(i,j)),flush=True)
    for shape in case_shapes:
        F,E=base(i,j,*shape)
        ans,model=run(F,1.8)
        counts['unordered',str(ans)]+=1
        if ans is not False:
            pending.append((i,j,shape))
        print("unordered minimal", (i,j),shape,ans,flush=True)
print("unordered totals",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)

for k,(i,j,shape) in enumerate(pending):
    remaining=280-(monotonic()-start)
    if remaining<3:
        counts['ordered','not run']+=len(pending)-k
        break
    F,E=base(i,j,*shape)
    ov=add_order(F,E,i,j,*shape)
    ans,model=run(F,max(0.2,min(22,(remaining-2)/(len(pending)-k)-0.25)))
    counts['ordered',str(ans)]+=1
    print("shared order", (i,j),shape,ans,flush=True)
    if ans:
        seq=sorted(V,key=lambda v:sum((ov[eid(v,u)] if u<v else -ov[eid(v,u)]) in model
                                       for u in V if u!=v))
        def blue(u,v): return E[eid(u,v)] in model
        assert sum(blue(u,v) for u,v in pairs)==90
        nr=sum(all(not blue(u,v) for u,v in combinations(q,2)) for q in combinations(seq,5))
        na=sum(blue(a,f) and blue(b,f) and blue(b,e) and blue(c,e) and blue(c,d)
               for a,b,c,d,e,f in combinations(seq,6))
        assert nr==na==0
        mask=sum(1<<t for t,(u,v) in enumerate(combinations(seq,2)) if not blue(u,v))
        print("CERTIFIED 25-vertex red lex mask",hex(mask),"red K5",nr,"blue AP6",na,flush=True)
        break
print("final totals",dict(counts),"seconds",round(monotonic()-start,1),flush=True)
```
