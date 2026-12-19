```python
import itertools as it
import time
from collections import Counter
from math import comb

from pysat.solvers import Minicard

# Classify the dense end of the marked-edge branch. Write d(v)=13-deg(v).
# A marked edge uv supplies three C5s sharing only u,v: choose an
# independent triple in T, then match it into A and into B separately.
# Hall holds because a deficiency would give a red clique of order 14.
# Hence the minimum deficit sum k on a C5 is at most floor((416-2e)/3).
# For e>=201 this is <=4. Choose a minimizing C5, labelled cyclically.
# A vertex with two neighbors on it has the same anchor neighbors as
# exactly one class i. Its deficit is >=d(i), by replacing i on the C5.
# If s_i vertices see only anchor i and z see no anchor, summing degrees
# on the C5 gives k=1+sum(s_i)+2z. Thus at most three exceptional vertices
# remain. This is a reduction for ALL marked graphs at this density.
start = time.monotonic()
K = 13
D = 14  # 416-2*201

def weak(n, r):
    if r == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in weak(n-i, r-1):
                yield (i,)+tail

dihedral = [tuple((a+b*i)%5 for i in range(5)) for a in range(5) for b in (-1,1)]
def signatures():
    for k in (3,4):
        for d in weak(k,5):
            for z in range((k-1)//2+1):
                for s in weak(k-1-2*z,5):
                    if (d,s) != min((tuple(d[i] for i in f),tuple(s[i] for i in f)) for f in dihedral):
                        continue
                    t = [d[i]+s[i] for i in range(5)]
                    numer = [13-sum(t)+2*(t[(i-2)%5]+t[(i+2)%5]) for i in range(5)]
                    assert all(x%2 == 0 for x in numer)
                    n = tuple(x//2 for x in numer)
                    if min(n)<1: continue
                    assert all(n[i-1]+n[(i+1)%5]+s[i]==13-d[i] for i in range(5))
                    assert sum(n)+sum(s)+z==32
                    base = sum(x*y for x,y in zip(n,d))
                    if base<=D:
                        yield k,d,s,z,n,base

sigs = list(signatures())
print("minimum-cycle signatures by (k, mandatory total deficit)",
      sorted(Counter((a[-1],a[0]) for a in sigs).items()), "total",len(sigs),flush=True)

# k=1 gives a C5 blow-up, as all vertices are ordinary and a missing
# compatible edge has no possible common neighbor. For k=2, one singleton
# exception meets anchor 0. It meets every ordinary vertex of class 0,
# no vertex of classes 1,4, and splits each of 2,3. Saturation at the two
# non-neighbor anchors 2,3 makes both splits proper. This is an 8-class
# blow-up of the cubic Wagner graph. Independently enumerate its weights.
A3 = [(i,j) for i,j in it.combinations(range(8),2) if 3<=j-i<=5]
A3counts = Counter()
for v in (3,4):
    aa=[i for i in range(8) if tuple(sorted((0,i))) in A3]
    bb=[i for i in range(8) if tuple(sorted((v,i))) in A3]
    tt=sorted(set(range(8))-set(aa)-set(bb))
    sizes=[tuple(x+1 for x in a) for a in weak(10,3)]
    for a,b,t in it.product(sizes,sizes,range(1,6)):
        w=[0]*8
        for i,x in zip(aa+bb+tt,a+b+(t,6-t)):w[i]=x
        if max(sum(w[(i+j)%8] for j in range(3)) for i in range(8))>13:continue
        A3counts[sum(w[i]*w[j] for i,j in A3)]+=1
print("k=2 maximum blue edges under marked-edge and red-clique filters:",max(A3counts),flush=True)

class Model:
    def __init__(self,k,d,s,z,n,base):
        self.sol = Minicard()
        self.nv=0
        self.true=self.var()
        self.add([self.true])
        self.cap=[]
        group=[]
        anchors=[]
        for i,a in enumerate(n):
            anchors.append(len(group))
            group.extend([i]*a)
            self.cap.extend([13-d[i]]*a)
        cut=len(group)
        exc=[i for i,a in enumerate(s) for _ in range(a)]+[-1]*z
        self.cap.extend([13]*len(exc))
        self.edge={}
        self.shared={}
        self.k=k
        self.free=[]
        self.flags={}
        self.cut=cut
        self.group=group
        self.exception=exc
        for i,j in it.combinations(range(32),2):
            if j<cut:
                ok=(group[i]-group[j])%5 in (1,4)
                p=self.var() if ok else -self.true
            elif i<cut:
                t=exc[j-cut]
                if i==anchors[group[i]]:
                    p=self.true if group[i]==t else -self.true
                elif t>=0 and (t-group[i])%5 in (1,4):
                    p=-self.true
                else:
                    p=self.var()
                    self.free.append(p)
            else:
                p=self.var()
                self.free.append(p)
            self.edge[i,j]=p
        for i,j in it.combinations(range(cut),2):
            p=self.E(i,j)
            if p==-self.true:continue
            co=[self.both(self.E(i,x),self.E(j,x)) for x in range(cut,32)]
            for a in co:self.add([-p,-a])
            self.add([p]+co)  # maximality: only exceptions can be common neighbors
        for a,b,c in it.combinations(range(32),3):
            if b<cut:continue  # all-ordinary and two-ordinary triangles already excluded
            self.add([-self.E(a,b),-self.E(b,c),-self.E(a,c)])
        # Order the non-anchor twins by their entire exception mask.
        for i in range(1,cut):
            if group[i]!=group[i-1] or i-1 in anchors:continue
            p=[self.E(i-1,x) for x in range(cut,32)]
            q=[self.E(i,x) for x in range(cut,32)]
            for bit in range(len(p)):
                for pre in it.product((False,True),repeat=bit):
                    self.add([-p[bit],q[bit]]+
                             [lit for a,b,t in zip(p,q,pre) for lit in
                              ((-a,-b) if t else (a,b))])
        slack=D-base
        allflags=[]
        for v in range(32):
            row=[self.E(v,u) for u in range(32) if u!=v]
            cap=self.cap[v]
            self.atmost(row,cap)
            # d_extra(v) is represented by a unary slack allowance. In
            # any graph we may choose the allowance equal to actual slack.
            self.atmost([-p for p in row],31-cap+slack)
            for h in range(1,slack+1):
                f=self.var()
                self.flags[v,h]=f
                if h>1:self.add([-f,self.flags[v,h-1]])
                allflags.append(f)
                # If flag h is false then degree >= cap-h+1. Encode the
                # conditional bound with h-independent threshold literals.
                self.cond_atmost([-p for p in row],31-cap+h-1,f)
                # Also enforce the converse: the SAT flags are exact.
                self.cond_atmost(row,cap-h,-f)
        self.atmost(allflags,slack)
        # Complete maximality on pairs involving an exceptional vertex.
        for i,j in it.combinations(range(32),2):
            if j<cut:continue
            p=self.E(i,j)
            self.add([p]+[self.both(self.E(i,x),self.E(j,x)) for x in range(32) if x not in (i,j)])
        self.iterations=0

    def var(self):
        self.nv+=1
        return self.nv
    def E(self,u,v):
        return self.edge[min(u,v),max(u,v)]
    def add(self,lits):
        if self.true in lits and lits!=[self.true]:return
        if lits==[self.true]:
            self.sol.add_clause(lits)
            return
        a=set(lits)-{-self.true}
        if not any(-x in a for x in a):self.sol.add_clause(list(a))
    def both(self,p,q):
        if p==-self.true or q==-self.true or p==-q:return -self.true
        if p==self.true or p==q:return q
        if q==self.true:return p
        key=tuple(sorted((p,q)))
        if key not in self.shared:
            f=self.var()
            self.add([-f,p]);self.add([-f,q]);self.add([f,-p,-q])
            self.shared[key]=f
        return self.shared[key]
    def simplify(self,row,b):
        b-=row.count(self.true)
        return [p for p in row if abs(p)!=self.true],b
    def atmost(self,row,b):
        row,b=self.simplify(row,b)
        if b<0:self.add([])
        elif b<len(row):self.sol.add_atmost(row,b)
    def cond_atmost(self,row,b,relax):
        row,b=self.simplify(row,b)
        if b<0:self.add([relax]);return
        if b>=len(row):return
        # Distinct copies prevent native cardinality implementations from
        # deduplicating literals. relax=False consumes len(row)-b capacity.
        copies=[]
        for _ in range(len(row)-b):
            f=self.var()
            self.add([-f,-relax]);self.add([f,relax]);copies.append(f)
        self.sol.add_atmost(row+copies,len(row))
    def solve(self,limit):
        while time.monotonic()<limit:
            self.sol.conf_budget(3000)
            ok=self.sol.solve_limited()
            if ok is None:continue
            if not ok:return "EXHAUSTED"
            self.iterations+=1
            vals=set(self.sol.get_model())
            rows=[0]*32
            for (i,j),p in self.edge.items():
                if p in vals:rows[i]|=1<<j;rows[j]|=1<<i
            deg=[a.bit_count() for a in rows]
            assert sum(deg)>=402 and max(deg)<=13
            assert all((rows[i]>>j&1) == (not bool(rows[i]&rows[j])) for i,j in it.combinations(range(32),2))
            assert all((f in vals)==(deg[v]<=self.cap[v]-h) for (v,h),f in self.flags.items())
            cuts=[]
            # If a five-cycle has deficit below k, keeping its edges
            # requires some member to have a strictly greater deficit.
            for a in range(32):
                if 13-deg[a]>=self.k:continue
                for b in range(a+1,32):
                    if not rows[a]>>b&1:continue
                    for e in range(b+1,32):
                        if not rows[a]>>e&1:continue
                        for c in range(a+1,32):
                            if not rows[b]>>c&1:continue
                            ds=rows[c]&rows[e]&~((1<<(a+1))-1)
                            while ds:
                                bit=ds&-ds;ds-=bit;d=bit.bit_length()-1
                                vs=(a,b,c,d,e)
                                if len(set(vs))<5 or sum(13-deg[i] for i in vs)>=self.k:continue
                                cuts.append([-self.E(vs[i-1],vs[i]) for i in range(5)]+
                                            [self.flags.get((i,self.cap[i]-deg[i]+1),-self.true) for i in vs])
                                if len(cuts)>=24:break
                            if len(cuts)>=24:break
                        if len(cuts)>=24:break
                    if len(cuts)>=24:break
                if len(cuts)>=24:break
            if cuts:
                for c in cuts:self.add(c)
                continue
            def indep(av,taken):
                if len(taken)==14:return taken
                while av.bit_count()+len(taken)>=14:
                    b=av&-av;av-=b;i=b.bit_length()-1
                    result=indep(av&~rows[i],taken+[i])
                    if result:return result
            q=indep((1<<32)-1,[])
            if q:
                self.add([self.E(i,j) for i,j in it.combinations(q,2)])
                continue
            marked=[(i,j) for i,j in it.combinations(range(32),2)
                    if rows[i]>>j&1 and deg[i]==deg[j]==13]
            if marked:
                self.rows=rows
                return "SURVIVING GRAPH"
            self.add([-p if p in vals else p for p in self.free])
        return "UNKNOWN"

tot=Counter()
for j,sig in enumerate(sorted(sigs,key=lambda s:(-s[-1],s))):
    if time.monotonic()-start>253:break
    m=Model(*sig)
    status=m.solve(min(start+254,time.monotonic()+max(2,200/max(1,len(sigs)))))
    tot[status]+=1
    print("signature",sig,status,"candidate models",m.iterations,flush=True)
    if status=="SURVIVING GRAPH":
        print("unordered blue adjacency rows",*[hex(x) for x in m.rows],flush=True)
    m.sol.delete()
print("dense signatures outcome",dict(tot),"of",len(sigs),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
