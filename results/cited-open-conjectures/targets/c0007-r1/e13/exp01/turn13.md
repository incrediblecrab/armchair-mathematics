```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

# Extend the unique H58 from turn 11, without requiring the degree-six
# vertex x to belong to a minimum K4. Pin only H=N_R(x). Search both
# budgets together. A 6-vertex graph J describes the red graph on N_B(x).
start = monotonic()
T = tuple(range(12))
H = tuple(range(18))
P = tuple(range(18,24))
x = 24
V = tuple(range(25))
pairs = list(combinations(V,2))
idx = {q:i for i,q in enumerate(pairs)}
def eid(i,j): return idx[min(i,j),max(i,j)]
def mask(xs): return sum(1<<j for j in xs)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

g=0x55295ebbc15c780
X=(1792,2074,0,0,0)
R=[0]*18
def red(i,j): R[i]|=1<<j; R[j]|=1<<i
for h,(i,j) in enumerate(combinations(T,2)):
    if g>>h&1: red(i,j)
for i in T:
    red(i,12)
    for j,m in enumerate(X):
        if not m>>i&1: red(i,13+j)
red(13,14)
dH=[17-r.bit_count() for r in R]
assert sum(dH)==116
twins=sorted({mask(j for j in H if not (R[i]^R[j])&~(1<<i|1<<j)) for i in H})
maxima=[int(t,16) for t in """
701 702 720 1303 1305 130a 1360 1503 1505 150a 1560 1b01 1b02 1b20
3007 300b 301a 3023 3025 302a 3103 3105 310a 3120
""".split()]
# Use the complete list; the shorter illustrative prefix above is not a filter.
maxima=[int(t,16) for t in """
701 702 720 1303 1305 130a 1360 1503 1505 150a 1560 1b01 1b02 1b20
3007 300b 301a 3023 3025 302a 3103 3105 310a 3203 3205 320a 3221 3222 3260
3301 3302 3320 3501 3502 3520 3700 3803 3805 380a 3901 3902 3920 3a01 3a02
3a20 3b00 3d00 401b 4107 410b 4700 501a 5321 5322 5521 5522 5b00
7003 7005 700a 7061 7062 7121 7122 7201 7202 7220 7300 7500 7821 7822
7900 7a00 9065 9107 910b 911a 9123 9125 912a 9207 920b 9223 9225
9301 9302 9320 9501 9502 9520 980f 981b 9827 982b 983a 9863 986a 9903
9905 990a 9a03 9a05 9a0a 9b00 9d00 b003 b005 b00a b060 b101 b102 b120
b201 b202 b220 b300 b500 b801 b802 b820 b900 ba00 d00f d025 d103 d105 d10a
d161 d162 d203 d261 d262 d300 d500 d807 d80b d823 d82a d921 d922 da21 da22
f021 f022 f100 f200 f800 1900f 1901b 19027 1902b 1903a 19063 1906a 19101
19102 19120 19201 19202 19220 19300 19500 19803 19805 1980a 19900 19a00
1b020 1b100 1b200 1b800 1d007 1d00b 1d023 1d02a 1d061 1d062 1d100 1d200
1d821 1d822
""".split()]
# Insert an entry separately to keep the transcription readily checkable.
maxima.append(0x922a)
assert len(set(maxima))==183
import numpy as np
ar=np.arange(1<<18,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(1<<18)),dtype=np.int16)
can=np.zeros(len(ar),dtype=np.int32)
for group in twins:
    pre=np.array([mask(tuple(bits(group))[:i]) for i in range(group.bit_count()+1)])
    can |= pre[pc[ar&group]].astype(np.int32)
tab=np.isin(can,maxima)
for j in H:
    z=tab.reshape(-1,2,1<<j)
    z[:,0,:] |= z[:,1,:]
assert sha256(tab.astype('uint8').tobytes()).hexdigest().startswith('b6332ddc6169f8c72dc4')
minimal=~tab
for j in H:
    z=minimal.reshape(-1,2,1<<j)
    z[:,1,:] &= tab.reshape(-1,2,1<<j)[:,0,:]
bad=[tuple(bits(int(m))) for m in ar[minimal]]
print("H58 single-row table verified; minimal forbidden masks:",len(bad),flush=True)

pp=list(combinations(range(6),2))
P6=list(permutations(range(6)))
q5=[mask(eid(a,b) for a,b in combinations(t,2)) for t in combinations(V,5)]
q4=list(combinations(V,4))
shapes=[]
seen=set()
for J in range(1<<15):
    if J in seen: continue
    es=[uv for h,uv in enumerate(pp) if J>>h&1]
    aut=[]
    for p in P6:
        m=mask(pp.index(tuple(sorted((p[i],p[j])))) for i,j in es)
        seen.add(m)
        if m==J: aut.append(p)
    if not es or any(all(e in es for e in combinations(q,2)) for q in combinations(range(6),5)): continue
    deg=[sum(i in e for e in es) for i in range(6)]
    total=11+len(es)  # 90-6-58-(15-|J|)
    if sum(deg)>total: continue
    limits=[(q,k) for n,k in ((2,6),(3,13),(4,18)) for q in combinations(range(6),n)
            if all(e in es for e in combinations(q,2))]
    vec=[]
    def visit(t,left):
        i=len(t)
        if i==6:
            if left not in (0,1) or not any(a==b for a,b in zip(t,deg)): return
            if any(tuple(t[i] for i in p)<t for p in aut): return
            vec.append(t)
            return
        for z in range(deg[i],min(7,left-sum(deg[i+1:]))+1):
            tt=t+(z,)
            if all(q[-1]>i or sum(tt[a] for a in q)>=lim for q,lim in limits):
                visit(tt,left-z)
    visit((),total)
    if vec: shapes.append((J,deg,vec))
shapes.sort(key=lambda q:(len(q[2]),q[0]))
print("P shapes and canonical contact-degree vectors:",len(shapes),sum(len(v) for _,_,v in shapes),
      Counter(len(v) for _,_,v in shapes),flush=True)

ONE=301
class CN:
    def __init__(self):
        self.n=ONE; self.cs=[[ONE]]; self.terms={}
    def new(self):
        self.n+=1; return self.n
    def add(self,*l):
        if ONE not in l:
            self.cs.append([v for v in l if v!=-ONE])
    def conj(self,L):
        if -ONE in L: return -ONE
        l=tuple(sorted(set(y for y in L if y!=ONE)))
        if not l:return ONE
        if len(l)==1:return l[0]
        if l not in self.terms:
            d=self.new()
            for v in l:self.add(-d,v)
            self.add(d,*[-v for v in l])
            self.terms[l]=d
        return self.terms[l]
    def thresholds(self,L):
        # Bidirectional unary sum, including the 0 and overflow sentinels.
        old=[ONE,-ONE]
        for x in L:
            row=[ONE]
            for j in range(1,len(old)):
                row.append(-self.conj([-old[j],-self.conj([old[j-1],x])]))
            old=row+[-ONE]
        return old
def base(J,deg,vec):
    F=CN(); E=[k+1 for k in range(300)]
    def fix(a,b,v): E[eid(a,b)]=ONE if v else -ONE
    def e(a,b): return E[eid(a,b)]
    for i,j in combinations(H,2): fix(i,j,not R[i]>>j&1)
    for i in H: fix(x,i,0)
    for v in P: fix(x,v,1)
    for k,(i,j) in enumerate(pp): fix(P[i],P[j],not J>>k&1)
    def row(v):return [e(v,h) for h in H]
    rows=[F.thresholds(row(v)) for v in P]
    cols=[F.thresholds([e(v,h) for v in P]) for h in H]
    for v in P:
        for q in bad:F.add(*[-e(v,i) for i in q])
    sels=[]
    for t in vec:
        q=F.new(); sels.append(q)
        for i,k in enumerate(t):
            F.add(-q,rows[i][k]); F.add(-q,-rows[i][k+1])
    F.add(*sels)
    def ge(v,n):
        if v==x:return ONE if n<=6 else -ONE
        base,ds=(dH[v],cols[v]) if v<18 else (6-deg[v-18],rows[v-18])
        k=n-base
        return ONE if k<=0 else ds[k] if k<len(ds) else -ONE
    for v in V:F.add(ge(v,6))
    for v in V:
        F.add(ge(v,7),*(F.conj([e(u,v),-ge(u,7)]) for u in V if u!=v and e(u,v)!=-ONE))
    # Global minimum red K4 anchor sum >=27 (s=27,28 branches).
    # At minimum degree 6 the maximal violating excess patterns are
    # (2,0,0,0) and (1,1,0,0).
    ds=set(permutations((2,0,0,0)))|set(permutations((1,1,0,0)))
    for Q in q4:
        l=[e(i,j) for i,j in combinations(Q,2)]
        if ONE not in l:
            for t in ds:F.add(*l,*(ge(v,7+n) for v,n in zip(Q,t)))
    B=mask(k for k,y in enumerate(E) if y==ONE)
    U=mask(k for k,y in enumerate(E) if abs(y)!=ONE)
    W=[set() for _ in E]; hits=set()
    for Q in q5:
        b=Q&B
        if b&(b-1): continue
        u=Q&U
        if b:W[b.bit_length()-1].add(u)
        else:
            hits.add(u)
            for k in bits(u):W[k].add(u^(1<<k))
    for u in sorted(hits):F.add(*(k+1 for k in bits(u)))
    for k,L in enumerate(W):
        if E[k]==-ONE or 0 in L:continue
        used=set(); sel=[]
        for m in sorted(L,key=lambda m:(m.bit_count(),m)):
            y=(m-1)&m
            while y and y not in used:y=(y-1)&m
            if y:continue
            used.add(m)
            sel.append(F.conj([-j-1 for j in bits(m)]))
        F.add(-E[k],*sel)
    # No disjoint T in a minimal candidate with s>=27, by turn 8.
    rem=tuple(range(12,25))
    for v in rem:
        F.add(*(F.conj([-e(a,b),-e(a,c),-e(b,c)])
                for a,b,c in combinations((u for u in rem if u!=v),3)))
    return F,E

def ordering(F,E):
    O={}
    for i,j in pairs:
        q=F.new(); O[i,j]=q; O[j,i]=-q
    for i,j,k in combinations(V,3):
        F.add(-O[i,j],-O[j,k],O[i,k]);F.add(O[i,j],O[j,k],-O[i,k])
    for gr in twins:
        seq=list(bits(gr))
        for a,b in zip(seq,seq[1:]): F.add(O[a,b])
    D={}
    for k,(i,j) in enumerate(pairs):
        if E[k]==-ONE:continue
        for a,b in ((i,j),(j,i)):D[a,b]=F.conj([E[k],O[a,b]])
    prev=D
    for level in range(2,6):
        nxt={}
        for (u,v),cell in D.items():
            dest=F.new() if level<5 else -ONE
            nxt[u,v]=dest
            for h in V:
                if h==u or h==v:continue
                q=(h,v) if not level%2 else (u,h)
                if q in prev:F.add(-cell,-prev[q],-(O[h,u] if not level%2 else O[v,h]),dest)
        prev=nxt
    return O
def solve(F,sec):
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
        alarm=Timer(sec,S.interrupt); alarm.start()
        try:
            a=S.solve_limited(expect_interrupt=True)
            return a,(S.get_model() if a else S.get_proof() if a is False else None)
        finally:
            alarm.cancel();alarm.join()
def replay(F,pr,sec):
    stop=monotonic()+sec
    with Solver(name='m22',bootstrap_with=F.cs) as S:
        n=0
        for line in (pr or [])+['0']:
            if line.startswith('d'):continue
            if monotonic()>stop:return 'proof-timeout',n
            c=list(map(int,line.split()));assert c.pop()==0
            if S.propagate(assumptions=[-a for a in c])[0]:return 'non-RUP',n
            n+=1
            if not c:return 'checked',n
            S.add_clause(c)

results=Counter(); unresolved=[]; steps=0
for k,(J,deg,vec) in enumerate(shapes):
    rem=start+277-monotonic()
    if rem<2:break
    F,E=base(J,deg,vec)
    phase='unordered'
    a,data=solve(F,max(.2,min(1.6,rem/(len(shapes)-k)/3)))
    first=str(a)
    if a is not False:
        phase='shared order'
        O=ordering(F,E)
        rem=start+277-monotonic()
        a,data=solve(F,max(.2,min(16,rem/(len(shapes)-k)-.6)))
    if a is False:
        status,n=replay(F,data,1.8);steps+=n
    elif a is None:
        status='UNKNOWN';n=0
    else:
        model=set(data)
        seq=sorted(V,key=lambda v:sum(O[u,v] in model for u in V if u!=v))
        def blue(u,v):return E[eid(u,v)] in model
        nr=sum(all(not blue(i,j) for i,j in combinations(Q,2)) for Q in combinations(seq,5))
        na=sum(all(blue(u,v) for u,v in ((a,f),(c,f),(c,e),(d,e),(d,y)))
               for a,c,d,y,e,f in combinations(seq,6))
        m=mask(k for k,(u,v) in enumerate(combinations(seq,2)) if not blue(u,v))
        assert nr==na==0 and 300-m.bit_count() in (89,90)
        print("CERTIFIED 25-vertex red lex mask",hex(m),"blue edges",300-m.bit_count(),
              "red K5",nr,"blue AP6",na,flush=True)
        status='SAT';n=0
    results[phase,status]+=1
    if status not in ('checked','SAT'):unresolved.append(hex(J))
    print("P",hex(J),"vectors",len(vec),"unordered",first,phase,status,n,flush=True)
    if a:break
print("H58 totals for s>=27",dict(results),"unresolved",unresolved,
      "unrun",[hex(j) for j,d,v in shapes[sum(results.values()):]],
      "RUP additions",steps,"seconds",round(monotonic()-start,1))
```
