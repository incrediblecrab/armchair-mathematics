```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Joint 89/90 extension of H58. Correct the previous transcription:
# 0x922a was NOT one of the 183 maximal masks. Verify the entire table.
start = monotonic()
H = tuple(range(18))
P = tuple(range(18,24))
x = 24
V = tuple(range(25))
pairs = list(combinations(V,2))
idx = {e:i for i,e in enumerate(pairs)}
def eid(a,b): return idx[min(a,b),max(a,b)]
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
for h,(a,b) in enumerate(combinations(range(12),2)):
    if 0x55295ebbc15c780>>h&1: red(a,b)
for a in range(12):
    red(a,12)
    for j,m in enumerate((1792,2074,0,0,0)):
        if not m>>a&1: red(a,13+j)
red(13,14)
dH=[17-r.bit_count() for r in R]
twins=sorted({mask(j for j in H if not (R[i]^R[j])&~(1<<i|1<<j)) for i in H})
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
ar=np.arange(1<<18,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(1<<18)),dtype=np.int16)
can=np.zeros(len(ar),dtype=np.int32)
for group in twins:
    gr=tuple(bits(group))
    pre=np.array([mask(gr[:i]) for i in range(len(gr)+1)],dtype=np.int32)
    can |= pre[pc[ar&group]]
tab=np.isin(can,maxima)
for j in H:
    z=tab.reshape(-1,2,1<<j)
    z[:,0,:] |= z[:,1,:]
digest=sha256(tab.astype('uint8').tobytes()).hexdigest()
print("H58 table:",len(maxima),"maxima; digest",digest,flush=True)
assert digest.startswith('b6332ddc6169f8c72dc4')
minimal=~tab
for j in H:
    minimal.reshape(-1,2,1<<j)[:,1,:] &= tab.reshape(-1,2,1<<j)[:,0,:]
bad=[tuple(bits(int(m))) for m in ar[minimal]]
tri=[mask(q) for q in combinations(H,3) if all(R[i]>>j&1 for i,j in combinations(q,2))]
he=[(i,j) for i,j in combinations(H,2) if R[i]>>j&1]
cover=np.ones(len(ar),dtype=bool)
for q in tri: cover &= (ar&q)!=0
smallcover=cover.copy()
for j in H:
    smallcover.reshape(-1,2,1<<j)[:,1,:] &= ~cover.reshape(-1,2,1<<j)[:,0,:]
smallcover=[tuple(bits(int(m))) for m in ar[smallcover&(pc<=8)]]
# Loss of blue H edges on deleting Y. If p has blue degree 6,
# its eighteen red neighbours must still carry at least 58 blue edges.
loss=np.zeros(len(ar),dtype=np.int16)
for i in H:
    hi=((1<<18)-1)^((1<<(i+1))-1)
    loss+=((ar>>i)&1)*(dH[i]-pc[ar & hi & ~R[i]])
mindel=[int(loss[tab&(pc==t)].min()) for t in range(8)]
print("minimal forbidden row masks",len(bad),"small triangle transversals",
      dict(Counter(map(len,smallcover))),"minimum deletion losses",mindel,flush=True)

pp=list(combinations(range(6),2))
P6=list(permutations(range(6)))
pm=[[pp.index(tuple(sorted((p[i],p[j])))) for i,j in pp] for p in P6]
q5=[mask(eid(a,b) for a,b in combinations(t,2)) for t in combinations(V,5)]
q4=list(combinations(V,4))
shapes=[]
seen=set()
nvecbefore=0
for J in range(1,1<<15):
    if J in seen: continue
    epos=tuple(bits(J)); es={pp[j] for j in epos}
    aut=[]
    for p,r in zip(P6,pm):
        m=mask(r[h] for h in epos)
        seen.add(m)
        if m==J: aut.append(p)
    if any(all(e in es for e in combinations(q,2)) for q in combinations(range(6),5)): continue
    ngh=[tuple(j for j in range(6) if tuple(sorted((i,j))) in es) for i in range(6)]
    deg=list(map(len,ngh))
    total=11+len(es)
    if sum(deg)>total: continue
    intr=[sum(tuple(sorted(z)) not in es for z in combinations(N,2)) for N in ngh]
    lim=[(q,k) for n,k in ((2,6),(3,13),(4,18)) for q in combinations(range(6),n)
         if all(e in es for e in combinations(q,2))]
    vec=[]
    def visit(t,left):
        global nvecbefore
        i=len(t)
        if i==6:
            if left not in (0,1) or all(z>d for z,d in zip(t,deg)): return
            if any(tuple(t[i] for i in p)<t for p in aut): return
            nvecbefore+=1
            if any(t[i] and not deg[i] for i in range(6)): return
            if any(t[i]==deg[i] and mindel[t[i]]>intr[i]+sum(t[j] for j in ngh[i])
                   for i in range(6)): return
            # Every red pair needs both endpoints to have at least two
            # contacts at total <=8 (turn 12; also verify directly below).
            for i,j in es:
                if min(t[i],t[j])<=1:
                    if not any(len(C)<=t[i]+t[j] and
                               any(tab[mask(D)] and tab[mask(h for h in C if h not in D)]
                                   for z in range(max(0,len(C)-max(t[i],t[j])),min(t[i],t[j])+1)
                                   for D in combinations(C,z)) for C in smallcover):
                        return
            vec.append(t)
            return
        for z in range(deg[i],min(7,left-sum(deg[i+1:]))+1):
            tt=t+(z,)
            if all(q[-1]>i or sum(tt[a] for a in q)>=bound for q,bound in lim):
                visit(tt,left-z)
    visit((),total)
    if vec: shapes.append((J,deg,ngh,intr,vec))
shapes.sort(key=lambda q:(len(q[-1]),q[0]))
print("P shapes",len(shapes),"canonical degree vectors before / after new tests",
      nvecbefore,sum(len(v) for *_,v in shapes),"time",round(monotonic()-start,1),flush=True)

ONE=301
class CN:
    def __init__(self):
        self.n=ONE; self.cs=[[ONE]]; self.terms={}
    def new(self):
        self.n+=1; return self.n
    def add(self,*l):
        if ONE not in l:self.cs.append([v for v in l if v!=-ONE])
    def conj(self,L):
        if -ONE in L: return -ONE
        l=tuple(sorted(set(y for y in L if y!=ONE)))
        if not l:return ONE
        if len(l)==1:return l[0]
        if l not in self.terms:
            d=self.new()
            for v in l:self.add(-d,v)
            self.add(d,*[-v for v in l]); self.terms[l]=d
        return self.terms[l]
    def disj(self,L): return -self.conj([-v for v in L])
    def thresholds(self,L):
        old=[ONE,-ONE]
        for x in L:
            old=[ONE]+[self.disj([old[j],self.conj([old[j-1],x])]) for j in range(1,len(old))]+[-ONE]
        return old
def base(sh):
    J,deg,ngh,intr,vec=sh
    F=CN(); E=[k+1 for k in range(300)]
    def fix(a,b,v): E[eid(a,b)]=ONE if v else -ONE
    def e(a,b): return E[eid(a,b)]
    for i,j in combinations(H,2): fix(i,j,not R[i]>>j&1)
    for i in H: fix(x,i,0)
    for v in P: fix(x,v,1)
    for h,(i,j) in enumerate(pp): fix(P[i],P[j],not J>>h&1)
    for i,v in enumerate(P):
        if all(t[i]==0 for t in vec):
            for h in H: fix(v,h,0)
    rows=[F.thresholds([e(v,h) for h in H]) for v in P]
    cols=[F.thresholds([e(v,h) for v in P]) for h in H]
    for v in P:
        if e(v,0)!=-ONE:
            for q in bad:F.add(*[-e(v,i) for i in q])
    sels=[]
    for t in vec:
        q=F.new(); sels.append(q)
        for i,k in enumerate(t):
            F.add(-q,rows[i][k]); F.add(-q,-rows[i][k+1])
    F.add(*sels)
    for h in bits(J):
        i,j=pp[h]
        union=[F.disj([e(P[i],v),e(P[j],v)]) for v in H]
        for b in sorted({t[i]+t[j] for t in vec if t[i]+t[j]<=8}):
            covers=[F.conj([union[v] for v in c]) for c in smallcover if len(c)<=b]
            hit=F.disj(covers)
            for sel,t in zip(sels,vec):
                if t[i]+t[j]==b:F.add(-sel,hit)
    def ge(v,n):
        if v==x:return ONE if n<=6 else -ONE
        base,ds=(dH[v],cols[v]) if v<18 else (6-deg[v-18],rows[v-18])
        k=n-base
        return ONE if k<=0 else ds[k] if k<len(ds) else -ONE
    for v in V:F.add(ge(v,6))
    for v in V:
        F.add(ge(v,7),*(F.conj([e(u,v),-ge(u,7)]) for u in V if u!=v and e(u,v)!=-ONE))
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
        used=set(); ss=[]
        for m in sorted(L,key=lambda m:(m.bit_count(),m)):
            y=(m-1)&m
            while y and y not in used:y=(y-1)&m
            if y:continue
            used.add(m); ss.append(F.conj([-j-1 for j in bits(m)]))
        F.add(-E[k],*ss)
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
        if E[k]!=-ONE:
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
for k,sh in enumerate(shapes):
    J,deg,ngh,intr,vec=sh
    rem=start+278-monotonic()
    if rem<2:break
    F,E=base(sh)
    phase='unordered'
    a,data=solve(F,max(.2,min(1.6,rem/(len(shapes)-k)/3)))
    first=str(a)
    if a is not False:
        phase='shared order'; O=ordering(F,E)
        rem=start+278-monotonic()
        a,data=solve(F,max(.15,min(20,rem/(len(shapes)-k)-.9)))
    if a is False:
        status,n=replay(F,data,2.2);steps+=n
    elif a is None:
        status='UNKNOWN';n=0
    else:
        model=set(data)
        seq=sorted(V,key=lambda v:sum(O[u,v] in model for u in V if u!=v))
        def blue(u,v):return E[eid(u,v)] in model
        nr=sum(all(not blue(i,j) for i,j in combinations(Q,2)) for Q in combinations(seq,5))
        na=sum(all(blue(u,v) for u,v in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(seq,6))
        m=mask(k for k,(u,v) in enumerate(combinations(seq,2)) if not blue(u,v))
        assert nr==na==0 and 300-m.bit_count() in (89,90)
        print("CERTIFIED 25-vertex red lex mask",hex(m),"blue edges",300-m.bit_count(),
              "red K5",nr,"blue AP6",na,flush=True)
        status='SAT';n=0
    results[phase,status]+=1
    if status not in ('checked','SAT'):unresolved.append(hex(J))
    print("P",hex(J),"vectors",len(vec),"unordered",first,phase,status,n,flush=True)
    if a:break
print("H58 both budgets, s>=27:",dict(results),"unresolved",unresolved,
      "unrun",[hex(q[0]) for q in shapes[sum(results.values()):]],
      "RUP additions",steps,"seconds",round(monotonic()-start,1))
```
