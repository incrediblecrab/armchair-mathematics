```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(25)
pairs = list(combinations(V,2))

def ap(G):
    n=len(G)
    L=R=[1]*n
    for d in range(1,n):
        ll=[]; rr=[]
        for i in range(n-d):
            j=i+d
            ll.append(max(L[i],1+R[i+1] if G[i][j] else 1))
            rr.append(max(R[i+1],1+L[i] if G[i][j] else 1))
        if max(ll)>=8:return True
        L,R=ll,rr
    return False

profiles=[[] for _ in range(15)]
for ss in combinations(range(14),7):
    S=set(ss)
    if any(2*sum(j<t for j in S)<t for t in range(1,15)):continue
    for c in range(15):
        seq=list(range(14-c,14))+list(range(14-c))
        G=[[False]*14 for _ in range(14)]
        for i,j in combinations(range(14),2):
            a,b=sorted((seq[i],seq[j]))
            G[i][j]=G[j][i]=not(a in S and b not in S)
        if ap(G):continue
        word=sum(1<<j for j,t in enumerate(seq) if t in S)
        forbidden=[]
        for left in (True,False):
            for h in (range(c+1) if left else range(c,15)):
                order=list(range(c))+[-1]+list(range(c,14))
                order.insert(h if left else h+1,-2)
                for plus in (True,False):
                    J=[[False]*16 for _ in range(16)]
                    for i,j in combinations(range(16),2):
                        a,b=order[i],order[j]
                        if min(a,b)>=0:blue=G[a][b]
                        elif {a,b}=={-1,-2}:blue=True
                        elif -1 in (a,b):blue=False
                        else:
                            r=max(a,b)
                            blue=(r<h if (r<c)==left else r>=c)==plus
                        J[i][j]=J[j][i]=blue
                    if ap(J):forbidden.append((left,h,plus))
        profiles[c].append((word,tuple(forbidden)))
assert sum(map(len,profiles))==188

class CNF:
    def __init__(self):self.n=1;self.C=[[1]]
    def var(self):self.n+=1;return self.n
    def add(self,*xs):
        if 1 not in xs:self.C.append([x for x in xs if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b):return -1
        if a==1:return b
        if b==1:return a
        z=self.var()
        self.add(-z,a);self.add(-z,b);self.add(z,-a,-b)
        return z
    def OR(self,a,b):return -self.AND(-a,-b)
    def scan(self,ls,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in ls:
            p=rows[-1]
            if cap:self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1:z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z);self.add(-b,-x,z)
                    self.add(-z,a,b);self.add(-z,a,x)
                q.append(z)
            rows.append(q)
        return rows
    def exactlyone(self,ls):
        self.add(*ls)
        for a,b in combinations(ls,2):self.add(-a,-b)

f=CNF()
B={e:f.var() for e in pairs}
def blue(a,b):return B[min(a,b),max(a,b)]
H={};O={};P={}
for a,b in pairs:
    x=f.var()
    H[a,b],H[b,a]=x,-x
    for v,w in ((a,b),(b,a)):
        O[v,w]=f.AND(-blue(v,w),H[v,w])
        P[v,w]=f.AND(blue(v,w),H[v,w])
for a,b,c in combinations(V,3):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        f.add(-H[v,u],blue(v,w),blue(w,u))
for a,b,c,d in combinations(V,4):f.add(blue(a,b),blue(b,c),blue(c,d),blue(a,d))
prev={(i,j):1 for i in V for j in range(i,25)}
for s in range(2,9):
    cur={}
    for d in range(s-1,25):
        for i in range(25-d):
            j=i+d
            skip,tail=(((i,j-1),(i+1,j)) if s%2==0 else ((i+1,j),(i,j-1)))
            z=-1 if s==8 else f.var()
            cur[i,j]=z
            f.add(-cur.get(skip,-1),z);f.add(-blue(i,j),-prev[tail],z)
    prev=cur
for inside in (False,True):
    p=B;misses=[]
    for t in range(6):
        q={};rows=(t%2==0) if inside else (t%2==1)
        for v in V:
            line=([(v,w) for w in V if (v,w) in p] if rows else [(w,v) for w in V if (w,v) in p])
            if (rows and not inside) or (not rows and inside):line.reverse()
            if not line:continue
            seen=-1
            for e in line:
                if seen!=-1:q[e]=f.AND(p[e],seen)
                seen=f.OR(seen,p[e])
            misses.append(-seen)
        p=q
    for z in p.values():f.add(-z)
    f.add(f.scan(misses,3,True)[-1][3])
missin=[];missout=[];defect={}
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    inc=f.scan([O[w,v] for w in cyc],7,True)
    out=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
    f.add(inc[-1][6]);f.add(out[0][6])
    mi,mo=-inc[-1][7],-out[0][7]
    missin.append(mi);missout.append(mo)
    defect[v]=[1,f.OR(mi,mo),f.AND(mi,mo),-1]
    for i in V:
        for j in range(1,8):f.add(-inc[i][j],-out[i][8-j])
f.exactlyone(missin);f.exactlyone(missout)
f.add(f.scan([defect[v][j] for v in V for j in (1,2)],2,True)[-1][2])
def ge(row,k):return 1 if k<=0 else row[k] if k<len(row) else -1
for v in V:
    line=[w for w in V if w!=v];cyc=[(v+t)%25 for t in range(1,25)]
    rp=f.scan([-blue(v,w) for w in line],14,True)
    bp=f.scan([blue(v,w) for w in line],12,True)
    f.add(bp[-1][10])
    for j in (1,2):
        f.add(-bp[-1][10+j],defect[v][j]);f.add(bp[-1][10+j],-defect[v][j])
        f.add(rp[-1][15-j],defect[v][j]);f.add(-rp[-1][15-j],-defect[v][j])
    rank=[f.var() for _ in range(14)]
    gap={(left,h,plus):f.var() for left in (True,False) for h in range(15) for plus in (True,False)}
    for i,w in enumerate(line):
        for h in range(max(0,i-12),min(i,14)+1):
            guards=(-ge(rp[i],h),ge(rp[i],h+1))
            if h<14:
                f.add(*guards,-O[v,w],rank[h]);f.add(*guards,-O[w,v],-rank[h])
            f.add(*guards,-P[v,w],gap[w<v,h,True]);f.add(*guards,-P[w,v],gap[w<v,h,False])
    opts=[]
    for c,patterns in enumerate(profiles):
        if c>v or 14-c>24-v:continue
        local=[]
        for word,forbidden in patterns:
            z=f.var();local.append(z);opts.append(z)
            f.add(-z,-defect[v][1]);f.add(-z,ge(rp[v],c));f.add(-z,-ge(rp[v],c+1))
            for h,x in enumerate(rank):f.add(-z,x if word>>h&1 else -x)
            for key in forbidden:f.add(-z,-gap[key])
        f.add(defect[v][1],-ge(rp[v],c),ge(rp[v],c+1),*local)
    f.add(defect[v][1],*opts)
    def pre(ls,k):return f.scan(ls,k)
    def suf(ls,k):return f.scan(ls[::-1],k)[::-1]
    a=pre([-P[v,w] for w in cyc],13);b=suf([H[v,w] for w in cyc],13)
    c=pre([H[w,v] for w in cyc],13);d=suf([-P[w,v] for w in cyc],13)
    r=pre([-blue(v,w) for w in cyc],12);s=suf([-blue(v,w) for w in cyc],12)
    o=pre([O[v,w] for w in cyc],3);t=suf([O[w,v] for w in cyc],3)
    for i,w in enumerate(cyc):
        for x,p,q in ((O[v,w],a[i],b[i+1]),(O[w,v],c[i],d[i+1])):
            for extra in range(3):
                bound=11+extra
                for k in range(max(0,bound-(23-i)),min(bound,i)+1):
                    f.add(-x,-ge(p,k),-ge(q,bound-k),defect[w][extra+1])
        for x,row in ((P[v,w],r[i]),(P[w,v],s[i+1])):
            for extra in range(3):f.add(-x,-ge(row,10+extra),defect[w][extra+1])
        for x,row,k in ((O[v,w],t[i+1],3),(O[w,v],o[i],3),
                        (P[v,w],s[i+1],5),(P[w,v],r[i],5)):
            for dv in range(3):
                for dw in range(3):
                    if k>dv+dw:
                        f.add(-x,defect[v][dv+1],defect[w][dw+1],ge(row,k-dv-dw))

def recount(bits):
    E={e for e,x in zip(pairs,bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(V,4))
    ap8=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
            and (c,g) not in E and (c,f) not in E and (d,f) not in E
            and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
    return 300-len(E),mc,ap8

ch=sha256(f"p cnf {f.n} {len(f.C)}\n".encode())
for c in f.C:ch.update((" ".join(map(str,c))+" 0\n").encode())
assert ch.hexdigest()=="47810193bb8cb7eeab93a02913144d2247ecf404d4f376cecfcdf0b1e948e1e8"
with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
    timer=Timer(150,s.interrupt);timer.start()
    try:ans=s.solve_limited(expect_interrupt=True)
    finally:timer.cancel();timer.join()
    print("blue 126 solve",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
    if ans is True:
        pos=set(s.get_model())
        bits="".join("0" if B[e] in pos else "1" for e in pairs)
        counts=recount(bits)
        print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,flush=True)
        assert counts==(126,0,0)
    proof=(s.get_proof() or []) if ans is False else []

if ans is False:
    ph=sha256()
    for line in proof:ph.update((line+"\n").encode())
    assert ph.hexdigest()=="f2639dcaeb5dc93f93066e42446084d6e9098be7305301f32a2f872d4d48e91e"
    # Turn 6 independently verified additions 1..237056 of this exact
    # proof, ignoring deletions. Import those proved lemmas as axioms
    # and verify the complementary suffix. Matching BOTH hashes is
    # essential: this is one induction on one fixed addition sequence.
    prefix=237056
    checked=0
    complete=False
    with Minisat22(bootstrap_with=f.C) as verifier:
        for line in proof+["0"]:
            if line.startswith("d "):continue
            xs=list(map(int,line.split()))
            assert xs and xs.pop()==0
            checked+=1
            if checked>prefix:
                ok,_=verifier.propagate(assumptions=[-x for x in xs])
                assert not ok, f"non-RUP suffix addition {checked}"
            if not xs:
                assert checked>prefix
                complete=True
                break
            verifier.add_clause(xs)
            if checked==prefix:
                print("matched CNF and proof hashes; imported previously checked prefix",
                      prefix,"elapsed",round(monotonic()-start,2),flush=True)
    assert complete
    print("blue 126 RUP VERIFIED in two contiguous pieces:",
          (1,prefix),(prefix+1,checked),"suffix length",checked-prefix,
          "final clause empty; proof sha256",ph.hexdigest(),flush=True)

# Quantify the overlap restrictions between two full directional
# neighbour classes. Count every ordered merger, not just mergers with
# a common median. For a red u->v the common red neighbours lie in
# In(u) intersect Out(v); saturated endpoints have at least three.
@lru_cache(None)
def mergers(a,b):
    if a==b==0:return [()]
    return [(x,)+s for x,da,db in ((1,1,0),(2,0,1),(3,1,1))
            if a>=da and b>=db for s in mergers(a-da,b-db)]

all_counts=Counter()
allowed=Counter()
rankpairs=[set() for _ in range(8)]
for word in mergers(7,7):
    j=word.count(3)
    all_counts[j]+=1
    G=[[bool(a&b) for b in word] for a in word]
    if ap(G):continue
    allowed[j]+=1
    a=b=0
    for x in word:
        a+=bool(x&1);b+=bool(x&2)
        if x==3:rankpairs[j].add((a,b))
print("union of two full directional classes, by intersection size 0..7",
      "tested",[all_counts[j] for j in range(8)],
      "compatible",[allowed[j] for j in range(8)],flush=True)
for j in range(3,8):
    print("intersection",j,"number of possible shared ordered rank pairs",
          len(rankpairs[j]),"same-rank possibilities",
          [k for k in range(1,8) if (k,k) in rankpairs[j]],flush=True)
```
