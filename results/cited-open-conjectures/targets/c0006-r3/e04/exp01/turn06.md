```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Glucose4, Minisat22

# Target the first unresolved branch. With 126 blue edges there is
# exactly one missing outgoing slot and exactly one missing incoming
# slot, possibly at the same vertex. No edge or defect location is fixed.
start = monotonic()
N, m = 25, 126
V = range(N)
pairs = list(combinations(V, 2))

def has_ap(G):
    n = len(G)
    L = R = [1]*n
    for d in range(1,n):
        ll, rr = [], []
        for i in range(n-d):
            j = i+d
            ll.append(max(L[i], 1+R[i+1] if G[i][j] else 1))
            rr.append(max(R[i+1], 1+L[i] if G[i][j] else 1))
        if max(ll) >= 8: return True
        L,R = ll,rr
    return False

# Abstract saturated neighbourhood in linear order. Insert a single
# BLUE neighbour into every gap, on each possible side of the centre.
# For each orientation of its empty arc, test the entire forced-blue
# graph, including the centre, rather than only testing the red ranks.
profiles = [[] for _ in range(15)]
gap_hist = Counter()
for ss in combinations(range(14),7):
    S = set(ss)
    if any(2*sum(j<t for j in S)<t for t in range(1,15)): continue
    for c in range(15):
        seq = list(range(14-c,14))+list(range(14-c))
        G = [[False]*14 for _ in range(14)]
        for i,j in combinations(range(14),2):
            a,b = sorted((seq[i],seq[j]))
            G[i][j] = G[j][i] = not (a in S and b not in S)
        if has_ap(G): continue
        word = sum(1<<j for j,t in enumerate(seq) if t in S)
        forbidden = []
        for left in (True,False):
            for h in (range(c+1) if left else range(c,15)):
                # -1 is the centre; -2 is the inserted blue neighbour.
                order = list(range(c))+[-1]+list(range(c,14))
                order.insert(h if left else h+1,-2)
                allowed = 0
                for plus in (True,False):
                    J = [[False]*16 for _ in range(16)]
                    for i,j in combinations(range(16),2):
                        a,b = order[i],order[j]
                        if min(a,b)>=0:
                            blue = G[a][b]
                        elif {a,b}=={-1,-2}:
                            blue = True
                        elif -1 in (a,b):
                            blue = False
                        else:
                            r = max(a,b)
                            earlier = (r<h if (r<c)==left else r>=c)
                            blue = earlier==plus
                        J[i][j] = J[j][i] = blue
                    if has_ap(J): forbidden.append((left,h,plus))
                    else: allowed += 1
                gap_hist[allowed] += 1
        profiles[c].append((word,tuple(forbidden)))
assert list(map(len,profiles)) == [16,9,9,8,15,9,4,7,10,10,19,24,15,17,16]
print("saturated word/cut/gap counts by number of viable blue arc signs",
      dict(sorted(gap_hist.items())),flush=True)

class CNF:
    def __init__(self):
        self.n = 1
        self.C = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b): return -1
        if a==1: return b
        if b==1: return a
        z=self.var()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z
    def OR(self,a,b): return -self.AND(-a,-b)
    def scan(self,ls,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in ls:
            p=rows[-1]
            if cap: self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1: z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z); self.add(-x,-b,z)
                    self.add(-z,a,b); self.add(-z,a,x)
                q.append(z)
            rows.append(q)
        return rows
    def exactlyone(self,ls):
        self.add(*ls)
        for a,b in combinations(ls,2): self.add(-a,-b)

f=CNF()
B={e:f.var() for e in pairs}
def blue(a,b): return B[min(a,b),max(a,b)]
H={}
O={}
P={}
for a,b in pairs:
    x=f.var()
    H[a,b],H[b,a]=x,-x
    for v,w in ((a,b),(b,a)):
        O[v,w]=f.AND(-blue(v,w),H[v,w])
        P[v,w]=f.AND(blue(v,w),H[v,w])
for a,b,c in combinations(V,3):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        f.add(-H[v,u],blue(v,w),blue(w,u))
for a,b,c,d in combinations(V,4):
    f.add(blue(a,b),blue(b,c),blue(c,d),blue(a,d))

prev={(i,j):1 for i in V for j in range(i,N)}
for s in range(2,9):
    cur={}
    for d in range(s-1,N):
        for i in range(N-d):
            j=i+d
            skip,tail=(((i,j-1),(i+1,j)) if s%2==0 else
                       ((i+1,j),(i,j-1)))
            z=-1 if s==8 else f.var()
            cur[i,j]=z
            f.add(-cur.get(skip,-1),z)
            f.add(-blue(i,j),-prev[tail],z)
    prev=cur

# Density information from both valid peel directions, not an AP test.
for inside in (False,True):
    p=B
    misses=[]
    for t in range(6):
        q={}
        rows=(t%2==0) if inside else (t%2==1)
        for v in V:
            line=([(v,w) for w in V if (v,w) in p] if rows else
                  [(w,v) for w in V if (w,v) in p])
            if (rows and not inside) or (not rows and inside): line.reverse()
            if not line: continue
            seen=-1
            for e in line:
                if seen!=-1: q[e]=f.AND(p[e],seen)
                seen=f.OR(seen,p[e])
            misses.append(-seen)
        p=q
    assert len(misses)==129
    for z in p.values(): f.add(-z)
    f.add(f.scan(misses,3,True)[-1][3])

missin=[]; missout=[]; defect={}
for v in V:
    cyc=[(v+t)%N for t in range(1,N)]
    inc=f.scan([O[w,v] for w in cyc],7,True)
    out=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
    f.add(inc[-1][6]); f.add(out[0][6])
    mi,mo=-inc[-1][7],-out[0][7]
    missin.append(mi); missout.append(mo)
    defect[v]=[1,f.OR(mi,mo),f.AND(mi,mo),-1]
    for i in range(N):
        for j in range(1,8):
            f.add(-inc[i][j],-out[i][8-j])
f.exactlyone(missin); f.exactlyone(missout)
f.add(f.scan([defect[v][j] for v in V for j in (1,2)],2,True)[-1][2])

def ge(row,k):
    return 1 if k<=0 else row[k] if k<len(row) else -1

for v in V:
    line=[w for w in V if w!=v]
    cyc=[(v+t)%N for t in range(1,N)]
    rp=f.scan([-blue(v,w) for w in line],14,True)
    bp=f.scan([blue(v,w) for w in line],12,True)
    f.add(bp[-1][10])
    for j in (1,2):
        f.add(-bp[-1][10+j],defect[v][j])
        f.add(bp[-1][10+j],-defect[v][j])
        f.add(rp[-1][15-j],defect[v][j])
        f.add(-rp[-1][15-j],-defect[v][j])

    rank=[f.var() for _ in range(14)]
    gap={(left,h,plus):f.var() for left in (True,False)
         for h in range(15) for plus in (True,False)}
    for i,w in enumerate(line):
        for h in range(max(0,i-12), min(i,14)+1):
            guards=(-ge(rp[i],h), ge(rp[i],h+1))
            if h<14:
                f.add(*guards,-O[v,w],rank[h])
                f.add(*guards,-O[w,v],-rank[h])
            f.add(*guards,-P[v,w],gap[w<v,h,True])
            f.add(*guards,-P[w,v],gap[w<v,h,False])
    opts=[]
    for c,patterns in enumerate(profiles):
        if c>v or 14-c>24-v: continue
        local=[]
        for word,forbidden in patterns:
            z=f.var()
            local.append(z); opts.append(z)
            f.add(-z,-defect[v][1])
            f.add(-z,ge(rp[v],c)); f.add(-z,-ge(rp[v],c+1))
            for h,x in enumerate(rank):
                f.add(-z,x if word>>h&1 else -x)
            for key in forbidden: f.add(-z,-gap[key])
        f.add(defect[v][1],-ge(rp[v],c),ge(rp[v],c+1),*local)
    f.add(defect[v][1],*opts)

    # Count the forced blue degree of EACH other vertex from this one
    # row. In clockwise order an earlier red vertex is blue to every
    # later H+, and every earlier H- is blue to a later red vertex.
    # These are unions (not sums counting the intersection twice).
    def pre(ls,k): return f.scan(ls,k)
    def suf(ls,k): return f.scan(ls[::-1],k)[::-1]
    a=pre([-P[v,w] for w in cyc],13)
    b=suf([H[v,w] for w in cyc],13)
    c=pre([H[w,v] for w in cyc],13)
    d=suf([-P[w,v] for w in cyc],13)
    r=pre([-blue(v,w) for w in cyc],12)
    s=suf([-blue(v,w) for w in cyc],12)
    o=pre([O[v,w] for w in cyc],3)
    t=suf([O[w,v] for w in cyc],3)
    for i,w in enumerate(cyc):
        for x,p,q in ((O[v,w],a[i],b[i+1]),(O[w,v],c[i],d[i+1])):
            for extra in range(3):
                bound=11+extra
                for k in range(max(0,bound-(23-i)),min(bound,i)+1):
                    f.add(-x,-ge(p,k),-ge(q,bound-k),defect[w][extra+1])
        for x,row in ((P[v,w],r[i]),(P[w,v],s[i+1])):
            for extra in range(3):
                f.add(-x,-ge(row,10+extra),defect[w][extra+1])
        # Number of common red neighbours of v,w is at least
        # 3-dv-dw (red chord) or 5-dv-dw (blue chord). For a red
        # chord each common red neighbour closes a directed triangle.
        for x,row,k in ((O[v,w],t[i+1],3),(O[w,v],o[i],3),
                        (P[v,w],s[i+1],5),(P[w,v],r[i],5)):
            for dv in range(3):
                for dw in range(3):
                    if k>dv+dw:
                        f.add(-x,defect[v][dv+1],defect[w][dw+1],ge(row,k-dv-dw))

print("branch",m,"vars",f.n,"clauses",len(f.C),
      "setup seconds",round(monotonic()-start,2),flush=True)

def recount(bits):
    E={e for e,x in zip(pairs,bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(V,4))
    ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
           and (c,g) not in E and (c,f) not in E and (d,f) not in E
           and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
    return len(pairs)-len(E),mc,ap

with Glucose4(bootstrap_with=f.C,with_proof=True) as solver:
    timer=Timer(max(1,179-(monotonic()-start)),solver.interrupt)
    timer.start()
    try: ans=solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("blue",m,"result",ans,"conflicts",solver.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-start,2),flush=True)
    if ans is True:
        pos=set(solver.get_model())
        bits="".join("0" if B[e] in pos else "1" for e in pairs)
        counts=recount(bits)
        print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
              "tuple totals",comb(N,4),comb(N,8),flush=True)
        assert counts==(m,0,0)
    elif ans is False:
        proof=solver.get_proof() or []
        digest=sha256()
        for line in proof: digest.update((line+"\n").encode())
        print("proof lines",len(proof),"sha256",digest.hexdigest(),flush=True)
        with Minisat22(bootstrap_with=f.C) as verifier:
            checked=0
            for line in proof+["0"]:
                if line.startswith("d "): continue
                if checked%512==0 and monotonic()-start>285:
                    print("INCOMPLETE verification after",checked,"additions",flush=True)
                    break
                xs=list(map(int,line.split()))
                assert xs and xs.pop()==0
                ok,_=verifier.propagate(assumptions=[-x for x in xs])
                if ok:
                    print("NON-RUP addition",checked+1,flush=True)
                    break
                checked+=1
                if not xs:
                    print("blue",m,"RUP VERIFIED:",checked,"additions to contradiction",flush=True)
                    break
                verifier.add_clause(xs)
```
