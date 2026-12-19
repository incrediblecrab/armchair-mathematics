```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from math import comb
from shutil import which
from pysat.solvers import Cadical195, Glucose4, Minisat22

start = monotonic()
V = range(25)
pairs = list(combinations(V, 2))

class CNF:
    def __init__(self):
        self.n = 1
        self.C = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x != -1])
    @lru_cache(None)
    def gate(self,a,b):
        z=self.var()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z
    def AND(self,a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1: return b
        if b==1 or a==b: return a
        return self.gate(min(a,b),max(a,b))
    def OR(self,a,b): return -self.AND(-a,-b)
    def scan(self,xs,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in xs:
            p=rows[-1]
            if cap: self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1:
                    z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z); self.add(-x,-b,z)
                    self.add(-z,a,x); self.add(-z,a,b)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if not k:
            for x in xs: self.add(-x)
        else:
            self.add(self.scan(xs,k,True)[-1][k])

def ap(G):
    n=len(G)
    L=R=[1]*n
    for w in range(1,n):
        ll=[]; rr=[]
        for i in range(n-w):
            j=i+w
            ll.append(max(L[i],1+R[i+1] if G[i][j] else 1))
            rr.append(max(R[i+1],1+L[i] if G[i][j] else 1))
        if max(ll)>=8:return True
        L,R=ll,rr
    return False

# Compute both the saturated and the singly deficient local tables.
# Even without saturation, suffix-out plus prefix-in is a blue clique.
# In each signed word record the minimum defect needed at EACH of its
# red neighbours: a common red neighbour must close a directed triangle.
tables={}
for ni,no in ((7,7),(6,7),(7,6)):
    nr=ni+no
    tab=[[] for _ in range(nr+1)]
    for ss in combinations(range(nr),no):
        S=set(ss)
        if any(no+h-2*sum(j<h for j in S)>7 for h in range(nr+1)):continue
        miss=14-nr
        need=[max(0,3-miss-(sum(j not in S for j in range(i+1,nr))
                               if i in S else sum(j in S for j in range(i))))
              for i in range(nr)]
        for c in range(nr+1):
            seq=list(range(nr-c,nr))+list(range(nr-c))
            G=[[False]*nr for _ in range(nr)]
            for i,j in combinations(range(nr),2):
                a,b=sorted((seq[i],seq[j]))
                G[i][j]=G[j][i]=not(a in S and b not in S)
            if not ap(G):
                tab[c].append((sum(1<<j for j,t in enumerate(seq) if t in S),
                               tuple(need[t] for t in seq)))
    tables[ni,no]=tab
    print("directional sizes",ni,no,"survivors by cut",list(map(len,tab)),flush=True)

f=CNF()
B={e:f.var() for e in pairs}
def b(v,w):return B[min(v,w),max(v,w)]
H={};O={}
for a,c in pairs:
    x=f.var()
    H[a,c],H[c,a]=x,-x
    O[a,c]=f.AND(-B[a,c],x)
    O[c,a]=f.AND(-B[a,c],-x)
for a,c,d in combinations(V,3):
    for u,v,w in ((a,c,d),(c,d,a),(d,a,c)):
        f.add(-H[v,u],b(v,w),b(w,u))
for a,c,d,e in combinations(V,4):
    f.add(b(a,c),b(c,d),b(d,e),b(a,e))

# The exact ordered path test is separate from all density constraints.
prev={(i,j):1 for i in V for j in range(i,25)}
for s in range(2,9):
    cur={}
    for width in range(s-1,25):
        for i in range(25-width):
            j=i+width
            skip,tail=(((i,j-1),(i+1,j)) if s%2==0 else ((i+1,j),(i,j-1)))
            z=-1 if s==8 else f.var()
            cur[i,j]=z
            f.add(-cur.get(skip,-1),z)
            f.add(-B[i,j],-prev[tail],z)
    prev=cur

# Focus on 129. Any sequence of six peels from EITHER end of
# a,h,b,g,c,f,d,e must occupy every available line at every step.
# A surviving cell extends at both ends, with the two sets of
# extra vertices respectively exterior and interior to that cell.
# An unoccupied line would give the strictly smaller bound 128.
def mixed(p,outer,inner):
    depth=outer+inner
    for take_outer in (False,True):
        rows=(outer%2==1) if take_outer else (inner%2==0)
        q={}
        nlines=0
        for v in V:
            line=([(v,w) for w in V if (v,w) in p] if rows else
                  [(w,v) for w in V if (w,v) in p])
            if not line:continue
            nlines+=1
            if (rows and take_outer) or (not rows and not take_outer):line.reverse()
            f.add(*(p[e] for e in line))
            seen=-1
            for i,e in enumerate(line):
                if i:q[e]=f.AND(seen,p[e])
                seen=f.OR(seen,p[e])
        assert nlines==24-depth
        if depth==5:
            for z in q.values():f.add(-z)
        else:
            mixed(q,outer+take_outer,inner+(not take_outer))
mixed(B,0,0)
print("after all 64 extremal peel schedules:",f.n,len(f.C),flush=True)

defs=[[],[]]
inc={};out={};exc={};redpref={}
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    I=f.scan([O[w,v] for w in cyc],7,True)
    A=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
    inc[v]=I[-1];out[v]=A[0]
    for i in range(25):
        for h in range(1,8):f.add(-I[i][h],-A[i][8-h])
    for ds,row in zip(defs,(inc[v],out[v])):ds.extend(-z for z in row[1:])
    line=[w for w in V if w!=v]
    redpref[v]=f.scan([-b(v,w) for w in line],14,True)
    d=redpref[v][-1]
    exc[v]=[1]+[-d[15-k] for k in range(1,9)]+[-1]
for ds in defs:f.exact(ds,4)
f.exact([z for v in V for z in exc[v][1:-1]],8)

def ge(row,k):return 1 if k<=0 else row[k] if k<len(row) else -1

for v in V:
    line=[w for w in V if w!=v]
    pref=redpref[v]
    # Link the ranks to signs and neighbour defects in the full graph.
    rank=[f.var() for _ in range(14)]
    rneed=[[1]+[f.var() for _ in range(3)] for _ in rank]
    for i,w in enumerate(line):
        for h in range(min(i,13)+1):
            guard=(-ge(pref[i],h),ge(pref[i],h+1))
            f.add(*guard,-O[v,w],rank[h]);f.add(*guard,-O[w,v],-rank[h])
            for k in range(1,4):
                f.add(*guard,b(v,w),-rneed[h][k],exc[w][k])
    for (ni,no),tab in tables.items():
        nr=ni+no
        cond=[-inc[v][ni],-out[v][no]]
        if ni<7:cond.append(inc[v][ni+1])
        if no<7:cond.append(out[v][no+1])
        for c,patterns in enumerate(tab):
            if c>v or nr-c>24-v:continue
            opts=[]
            for word,needs in patterns:
                z=f.var();opts.append(z)
                for h in range(nr):
                    f.add(-z,rank[h] if word>>h&1 else -rank[h])
                    if needs[h]:f.add(-z,rneed[h][needs[h]])
            f.add(*cond,-ge(pref[v],c),ge(pref[v],c+1),*opts)

# Arc incidence counts and common red triangles. For each pair the
# chosen empty arc accommodates at most one incidence per interior
# vertex. For a RED pair every common neighbour is a red triangle.
tri={t:f.AND(f.AND(-b(t[0],t[1]),-b(t[1],t[2])),-b(t[0],t[2]))
     for t in combinations(V,3)}
rp={};rs={}
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    rp[v]=f.scan([-b(v,w) for w in cyc],14)
    rs[v]=f.scan([-b(v,w) for w in cyc[::-1]],14)
for v,w in pairs:
    tri_ct=f.scan([tri[tuple(sorted((v,w,x)))] for x in V if x not in (v,w)],3)[-1]
    for i in range(3):
        for j in range(3-i):
            f.add(b(v,w),exc[v][i+1],exc[w][j+1],tri_ct[3-i-j])
    for a,c in ((v,w),(w,v)):
        d=(c-a)%25
        for k in range(max(1,d-14),min(d-1,14)+1):
            f.add(-H[a,c],-rp[a][d-1][k],-rs[c][d-1][d-k])
        # On the complementary arc each endpoint must supply ALL
        # common neighbours, including >=5-d_a-d_c for a blue pair.
        for k,guard in ((3,()),(5,(-b(a,c),))):
            for i in range(k):
                for j in range(k-i):
                    need=k-i-j
                    for row in (rs[a][24-d],rp[c][24-d]):
                        f.add(-H[a,c],*guard,exc[a][i+1],exc[c][j+1],ge(row,need))

# Duplicate clauses from overlapping schedules have no logical effect.
f.C=list(dict.fromkeys(tuple(c) for c in f.C))
print("blue 129 total vars",f.n,"distinct clauses",len(f.C),
      "setup sec",round(monotonic()-start,2),"external checkers",
      [(x,which(x)) for x in ("drat-trim","gratgen","lrat-check")],flush=True)

def recount(bits):
    E={e for e,x in zip(pairs,bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(V,4))
    ap8=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
            and (c,g) not in E and (c,f) not in E and (d,f) not in E
            and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
    return 300-len(E),mc,ap8

# CaDiCaL performs its own preprocessing. If it reports UNSAT, the
# subsequent independent check decides whether its particular proof
# is RUP; a failed check is not upgraded to a certified result.
with Cadical195(bootstrap_with=f.C,with_proof=True) as s:
    ans=None
    while ans is None and monotonic()-start<176:
        s.conf_budget(3000)
        ans=s.solve_limited()
    print("blue 129 result",ans,"conflicts",s.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-start,2),flush=True)
    if ans is True:
        pos=set(s.get_model())
        bits="".join("0" if B[e] in pos else "1" for e in pairs)
        counts=recount(bits)
        print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
              "tuple totals",comb(25,4),comb(25,8),flush=True)
        assert counts==(129,0,0)
    elif ans is False:
        proof=s.get_proof() or []
        h=sha256()
        for l in proof:h.update((l+"\n").encode())
        print("proof lines",len(proof),"sha256",h.hexdigest(),flush=True)
        with Minisat22(bootstrap_with=f.C) as verifier:
            checked=0
            for l in proof+["0"]:
                if l.startswith("d "):continue
                if checked%256==0 and monotonic()-start>282:
                    print("INCOMPLETE RUP verification after",checked,flush=True)
                    break
                xs=list(map(int,l.split()))
                assert xs and xs.pop()==0
                ok,_=verifier.propagate(assumptions=[-x for x in xs])
                if ok:
                    print("not RUP at addition",checked+1,flush=True)
                    break
                checked+=1
                if not xs:
                    print("blue 129 RUP VERIFIED",checked,"additions to contradiction",flush=True)
                    break
                verifier.add_clause(xs)
```
