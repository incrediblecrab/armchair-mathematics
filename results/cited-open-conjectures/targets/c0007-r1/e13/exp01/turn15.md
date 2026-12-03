```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# H58 extension at both budgets. Do not import any transcribed contact
# masks. Instead enforce the complete language of orders of H itself,
# together with one shared order for all six attachment rows.
start = monotonic()
H = tuple(range(18))
P = tuple(range(18,24))
V = tuple(range(25))
pairs = list(combinations(V,2))
idx = {e:i+1 for i,e in enumerate(pairs)}
def id2(a,b): return idx[min(a,b),max(a,b)]
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def mask(it): return sum(1<<j for j in it)
R=[0]*18
def red(a,b):
    R[a]|=1<<b
    R[b]|=1<<a
for k,(u,v) in enumerate(combinations(range(12),2)):
    if 0x55295ebbc15c780>>k&1: red(u,v)
for v in range(12):
    red(v,12)
    for j,y in enumerate((1792,2074,0,0,0)):
        if not (y>>v&1): red(v,13+j)
red(13,14)
ALL=(1<<18)-1
B=[ALL^r^(1<<i) for i,r in enumerate(R)]
dH=[m.bit_count() for m in B]
assert sum(dH)==116
tw=[mask(j for j in H if not (R[i]^R[j])&~(1<<i|1<<j)) for i in H]
tri=[mask(q) for q in combinations(H,3) if all(R[i]>>j&1 for i,j in combinations(q,2))]
assert all((m & ((1<<12)-1) in (0,m)) for m in tw)

def valid_prefix(seq):
    right=four=0
    for i,v in enumerate(seq):
        b=mask(j for j in range(i) if B[v]>>seq[j]&1)
        if four&(b&(b-1)): return False
        h=right&b
        if h: four |= b&((1<<(h.bit_length()-1))-1)
        right |= b
    return True

# Insert in an order unrelated to the sought linear order. Only actual
# H twins are identified. The adjacency bitmasks of prefixes are reused
# across all insertion positions to make enumeration inexpensive.
orders=[()]
ins=[]
for group in (range(12),range(12,18)):
    rem=set(group)
    while rem:
        v=max(rem,key=lambda i:((B[i]&mask(ins)).bit_count(),dH[i],-i))
        rem.remove(v); ins.append(v)
        ext=[]
        for seq in orders:
            n=len(seq)
            old=[]; contact=0; lo=0; hi=n
            right=[0]; four=[0]
            for i,a in enumerate(seq):
                b=mask(j for j in range(i) if B[a]>>seq[j]&1)
                old.append(b)
                h=b&right[-1]
                four.append(four[-1] | (b&((1<<max(0,h.bit_length()-1))-1)))
                right.append(right[-1]|b)
                if B[v]>>a&1:contact |= 1<<i
                if tw[v]>>a&1:
                    if a<v:lo=i+1
                    else:hi=min(hi,i)
            for gap in range(lo,hi+1):
                q=1<<gap; l=q-1; b=contact&l
                f=four[gap]; r=right[gap]
                if f&(b&(b-1)):continue
                h=r&b; f|=b&((1<<max(0,h.bit_length()-1))-1); r|=b
                for j in range(gap,n):
                    c=old[j]
                    b=(c&l)|((c&~l)<<1)|(q if contact>>j&1 else 0)
                    if f&(b&(b-1)):break
                    h=r&b; f|=b&((1<<max(0,h.bit_length()-1))-1); r|=b
                else:ext.append(seq[:gap]+(v,)+seq[gap:])
        orders=ext
assert len(orders)==29200 and all(valid_prefix(o) for o in orders[::173])

# Minimize a trie of adjacent-comparison words. A root-to-leaf word
# forces the whole H order by transitivity, so arbitrary cut rows cannot
# silently choose different H orders. Signed comparison IDs are 1..300.
def sign(a,b):return id2(a,b)*(1 if a<b else -1)
trie={}
for o in orders:
    node=trie
    for a,b in zip(o,o[1:]):node=node.setdefault(sign(a,b),{})
intern={():0}
nodes=[()]
def freeze(d):
    t=tuple((a,freeze(q)) for a,q in sorted(d.items()))
    if t not in intern:
        intern[t]=len(nodes);nodes.append(t)
    return intern[t]
root=freeze(trie)
del trie,intern,orders
print("H orders",29200,"comparison DAG states/arcs",len(nodes),sum(map(len,nodes)),
      "seconds",round(monotonic()-start,1),flush=True)

pp=list(combinations(range(6),2))
P6=list(permutations(range(6)))
pm=[[pp.index(tuple(sorted((p[i],p[j])))) for i,j in pp] for p in P6]
# For a row Y of a degree-six P vertex i we must have
# loss_H(Y) <= e_blue(J-neighbours of i) + sum_{j red to i} t_j.
# A red pair with total contacts <=8 has neither endpoint of size
# <=1 by the exact projection in turn 12. Do not require that result:
# retain even those small pairs here.
@lru_cache(None)
def loss(y):
    inside=sum((B[i]&y).bit_count() for i in bits(y))//2
    return sum(dH[i] for i in bits(y))-inside
by_size=[tuple(mask(q) for q in combinations(H,t)) for t in range(6)]
minloss=[min(map(loss,z)) for z in by_size]
seen=set(); shapes=[]
for J in range(1,1<<15):
    if J in seen:continue
    ep=tuple(bits(J)); es={pp[j] for j in ep}
    aut=[]
    for p,r in zip(P6,pm):
        m=mask(r[h] for h in ep); seen.add(m)
        if m==J:aut.append(p)
    if any(all(z in es for z in combinations(q,2)) for q in combinations(range(6),5)):continue
    N=[tuple(j for j in range(6) if tuple(sorted((i,j))) in es) for i in range(6)]
    d=tuple(map(len,N))
    total=11+len(es)
    if sum(d)>total:continue
    intr=[sum(tuple(sorted(z)) not in es for z in combinations(q,2)) for q in N]
    limits=[(q,k) for s,k in ((2,6),(3,13),(4,18))
            for q in combinations(range(6),s) if all(z in es for z in combinations(q,2))]
    vec=[]
    def extend(t,left):
        i=len(t)
        if i==6:
            if left not in (0,1) or not any(a==b for a,b in zip(t,d)):return
            if any(tuple(t[i] for i in p)<t for p in aut):return
            if any(t[i]==d[i] and minloss[t[i]]>intr[i]+sum(t[j] for j in N[i]) for i in range(6)):return
            vec.append(t);return
        # The 19-vertex edge cap alone gives t_i<=66-58=8.
        # Isolated vertices of J have no private witness for a blue H contact.
        for z in range(d[i],min(8 if d[i] else 0,left-sum(d[i+1:]))+1):
            tt=t+(z,)
            if all(q[-1]>i or sum(tt[a] for a in q)>=k for q,k in limits):
                extend(tt,left-z)
    extend((),total)
    if vec:shapes.append((J,N,d,intr,vec))
shapes.sort(key=lambda q:(len(q[-1]),q[0]))
print("candidate P shapes/vectors",len(shapes),sum(len(q[-1]) for q in shapes),
      "at 89/90",dict(Counter(79+sum(t)-q[0].bit_count() for q in shapes for t in q[-1])),
      "seconds",round(monotonic()-start,1),flush=True)

five=[mask(id2(a,b)-1 for a,b in combinations(q,2)) for q in combinations(V,5)]
four=list(combinations(V,4))
excess=sorted(set(permutations((2,0,0,0)))|set(permutations((1,1,0,0))))
ONE=301
class CN:
    def __init__(self):
        self.n=ONE;self.cs=[[ONE]];self.mem={}
    def new(self):
        self.n+=1;return self.n
    def add(self,*l):
        if ONE not in l:self.cs.append([x for x in l if x!=-ONE])
    def AND(self,l):
        l=set(l)
        if -ONE in l or any(-x in l for x in l):return -ONE
        l.discard(ONE)
        if not l:return ONE
        if len(l)==1:return next(iter(l))
        t=tuple(sorted(l))
        if t not in self.mem:
            z=self.new();self.mem[t]=z
            for x in t:self.add(-z,x)
            self.add(z,*[-x for x in t])
        return self.mem[t]
    def OR(self,l):return -self.AND([-x for x in l])
    def thresholds(self,L):
        a=[ONE,-ONE]
        for x in L:
            a=[ONE]+[self.OR([a[k],self.AND([a[k-1],x])]) for k in range(1,len(a))]+[-ONE]
        return a
    def ge_if(self,sel,L,k):
        k-=L.count(ONE); vs=[v for v in L if abs(v)!=ONE]
        if k<=0:return
        if k>len(vs):self.add(-sel);return
        if k==len(vs):
            for v in vs:self.add(-sel,v)
            return
        c=CardEnc.atleast(lits=vs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,c.nv)
        self.cs.extend([[-sel]+cl for cl in c.clauses])

def build(sh):
    J,N,d,intr,vec=sh;F=CN()
    E=[0]+list(range(1,301))
    def e(i,j):return E[id2(i,j)]
    def fix(i,j,b):E[id2(i,j)]=ONE if b else -ONE
    for i,j in combinations(H,2):fix(i,j,B[i]>>j&1)
    for i in H:fix(24,i,0)
    for i in P:fix(24,i,1)
    for h,(i,j) in enumerate(pp):fix(P[i],P[j],not J>>h&1)
    for i,v in enumerate(P):
        if all(t[i]==0 for t in vec):
            for h in H:fix(h,v,0)
    rows=[F.thresholds([e(v,h) for h in H]) for v in P]
    cols=[F.thresholds([e(v,h) for v in P]) for h in H]
    sels=[]
    for t in vec:
        z=F.new();sels.append(z)
        for i,k in enumerate(t):
            F.add(-z,rows[i][k]);F.add(-z,-rows[i][k+1])
    F.add(*sels)
    def ge(v,n):
        if v==24:return ONE if n<=6 else -ONE
        ds,b=(cols[v],dH[v]) if v<18 else (rows[v-18],6-d[v-18])
        k=n-b
        return ONE if k<=0 else ds[k] if k<len(ds) else -ONE
    for v in V:F.add(ge(v,6))
    for v in V:F.add(ge(v,7),*(F.AND([e(u,v),-ge(u,7)]) for u in V if u!=v))
    for Q in four:
        es=[e(u,v) for u,v in combinations(Q,2)]
        if ONE not in es:
            for t in excess:F.add(*es,*(ge(v,7+k) for v,k in zip(Q,t)))

    # When an H vertex has degree six, its 18 red neighbours must
    # contain >=58 blue edges. Use the actual induced H and P counts.
    for h in H:
        k=6-dH[h]
        if k<0 or k>6:continue
        A=tuple(bits(R[h]))
        inner=sum(bool(B[a]>>b&1) for a,b in combinations(A,2))
        for C in combinations(range(6),k):
            D=[i for i in range(6) if i not in C]
            pred=F.AND([e(h,P[i]) if i in C else -e(h,P[i]) for i in range(6)])
            if pred==-ONE:continue
            base=inner+len(D)+sum(e(P[i],P[j])==ONE for i,j in combinations(D,2))
            need=58-base
            if need<=0:continue
            # Cheap degree upper bounds first. Encode the full inequality
            # only once per column pattern, not once per selector.
            feasible=False
            for sel,t in zip(sels,vec):
                if sum(t[i] for i in D)<need:F.add(-sel,-pred)
                else:feasible=True
            if feasible:F.ge_if(pred,[e(a,P[i]) for a in A for i in D],need)

    # In a degree-six P row, rule out possible complete contact masks
    # with too high an H deletion loss for that degree vector.
    for i in range(6):
        by={}
        for sel,t in zip(sels,vec):
            if t[i]==d[i]:
                cap=intr[i]+sum(t[j] for j in N[i])
                by.setdefault(cap,[]).append(sel)
        for cap,lst in by.items():
            pred=F.OR(lst)
            for m in by_size[d[i]]:
                if loss(m)>cap:F.add(-pred,*[-e(P[i],h) for h in bits(m)])

    blue=mask(k-1 for k,y in enumerate(E) if y==ONE)
    free=mask(k-1 for k,y in enumerate(E) if k and abs(y)!=ONE)
    W=[set() for _ in E];hits=set()
    for q in five:
        b=q&blue
        if b&(b-1):continue
        u=q&free
        if b:W[b.bit_length()].add(u)
        else:
            hits.add(u)
            for j in bits(u):W[j+1].add(u^(1<<j))
    for m in hits:F.add(*(j+1 for j in bits(m)))
    for k in range(1,301):
        if E[k]==-ONE or 0 in W[k]:continue
        kept=set();w=[]
        for m in sorted(W[k],key=lambda m:(m.bit_count(),m)):
            y=(m-1)&m
            while y and y not in kept:y=(y-1)&m
            if y:continue
            kept.add(m);w.append(F.AND([-j-1 for j in bits(m)]))
        F.add(-E[k],*w)
    rem=tuple(range(12,25))
    for v in rem:
        F.add(*(F.AND([-e(i,j),-e(i,k),-e(j,k)])
                for i,j,k in combinations((u for u in rem if u!=v),3)))
    return F,E

def order(F,E):
    O={}
    for i,j in pairs:
        o=F.new();O[i,j]=o;O[j,i]=-o
    for a,b,c in combinations(V,3):
        F.add(-O[a,b],-O[b,c],O[a,c]);F.add(O[a,b],O[b,c],-O[a,c])
    st=[ONE]
    for node in nodes[1:]:
        st.append(F.OR([F.AND([O[pairs[abs(a)-1]]*(1 if a>0 else -1),st[j]]) for a,j in node]))
    F.add(st[root])
    D={(a,b):F.AND([E[id2(a,b)],O[a,b]]) for a in V for b in V if a!=b and E[id2(a,b)]!=-ONE}
    prev=D
    for level in range(2,6):
        nxt={}
        for (u,v),cell in D.items():
            dest=F.new() if level<5 else -ONE
            nxt[u,v]=dest
            for h in V:
                if h==u or h==v:continue
                key=(h,v) if not level%2 else (u,h)
                if key in prev:F.add(-prev[key],-cell,-(O[h,u] if not level%2 else O[v,h]),dest)
        prev=nxt
    return O
def solve(F,seconds):
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
        alarm=Timer(seconds,S.interrupt);alarm.start()
        try:
            a=S.solve_limited(expect_interrupt=True)
            return a,(S.get_model() if a else S.get_proof() if a is False else None)
        finally:
            alarm.cancel();alarm.join()
def replay(F,pr,seconds):
    end=monotonic()+seconds
    with Solver(name='m22',bootstrap_with=F.cs) as S:
        ct=0
        for line in (pr or [])+['0']:
            if line.startswith('d'):continue
            if monotonic()>end:return 'replay-timeout',ct
            q=list(map(int,line.split()));assert q.pop()==0
            if S.propagate(assumptions=[-x for x in q])[0]:return 'non-RUP',ct
            ct+=1
            if not q:return 'checked',ct
            S.add_clause(q)

counts=Counter();pending=[];steps=0
for h,sh in enumerate(shapes):
    rem=start+277-monotonic()
    if rem<3:break
    j=hex(sh[0]);F,E=build(sh)
    a,res=solve(F,max(.2,min(1.7,rem/(len(shapes)-h)/3)))
    phase='unordered'
    if a is not False:
        O=order(F,E);phase='shared'
        sec=max(.2,min(17,(start+277-monotonic())/(len(shapes)-h)-.7))
        a,res=solve(F,sec)
    if a is False:
        status,n=replay(F,res,2);steps+=n
    elif a is None:
        status='UNKNOWN';n=0
    else:
        model=set(res)
        seq=sorted(V,key=lambda v:sum(O[u,v] in model for u in V if u!=v))
        def blue(u,v):return E[id2(u,v)] in model
        nr=sum(all(not blue(i,j) for i,j in combinations(Q,2)) for Q in combinations(seq,5))
        na=sum(all(blue(u,v) for u,v in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(seq,6))
        m=mask(k for k,(u,v) in enumerate(combinations(seq,2)) if not blue(u,v))
        assert nr==na==0 and 300-m.bit_count() in (89,90)
        print("CERTIFIED 25-vertex red lex mask",hex(m),"blue edges",300-m.bit_count(),
              "red K5",nr,"blue AP6",na,flush=True)
        status='SAT';n=0
    counts[phase,status]+=1
    if status not in ('checked','SAT'):pending.append(j)
    print(j,len(sh[-1]),phase,status,n,flush=True)
    if a:break
print("H58 s>=27 joint budgets:",dict(counts),"unresolved",pending,
      "unrun",[hex(q[0]) for q in shapes[sum(counts.values()):]],
      "RUP additions",steps,"seconds",round(monotonic()-start,1))
```
