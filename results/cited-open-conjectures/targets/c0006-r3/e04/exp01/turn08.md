```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from math import comb
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(25)
pairs = list(combinations(V, 2))

def blue_ap(G):
    n = len(G)
    L = R = [1]*n
    for d in range(1,n):
        ll,rr = [],[]
        for i in range(n-d):
            j=i+d
            ll.append(max(L[i],1+R[i+1] if G[i][j] else 1))
            rr.append(max(R[i+1],1+L[i] if G[i][j] else 1))
        if max(ll)>=8: return True
        L,R=ll,rr
    return False

# Each surviving saturated profile is a regular language: between two
# consecutive red ranks there can be zero or more blue letters, whose
# admissible signs depend on the gap and on which side of v it lies.
# Compile the UNION of these languages, rather than asking SAT to guess
# a profile first. A shared suffix can propagate even before a profile
# is chosen.
patterns=[]
for ss in combinations(range(14),7):
    S=set(ss)
    if any(2*sum(j<t for j in S)<t for t in range(1,15)): continue
    for c in range(15):
        seq=list(range(14-c,14))+list(range(14-c))
        G=[[False]*14 for _ in range(14)]
        for a,b in combinations(range(14),2):
            x,y=sorted((seq[a],seq[b]))
            G[a][b]=G[b][a]=not (x in S and y not in S)
        if blue_ap(G): continue
        signs={}
        for left in (True,False):
            for h in (range(c+1) if left else range(c,15)):
                order=list(range(c))+[-1]+list(range(c,14))
                order.insert(h if left else h+1,-2)
                for outgoing in (True,False):
                    J=[[False]*16 for _ in range(16)]
                    for i,j in combinations(range(16),2):
                        a,b=order[i],order[j]
                        if min(a,b)>=0:
                            blue=G[a][b]
                        elif {a,b}=={-1,-2}:
                            blue=True
                        elif -1 in (a,b):
                            blue=False
                        else:
                            r=max(a,b)
                            earlier=(r<h if (r<c)==left else r>=c)
                            blue=earlier==outgoing
                        J[i][j]=J[j][i]=blue
                    if not blue_ap(J): signs[left,h,outgoing]=True
        patterns.append((c,tuple(x in S for x in seq),signs))
print("patterns",len(patterns),"allowed signed gaps",
      sum(len(p[2]) for p in patterns),flush=True)

class CNF:
    def __init__(self):
        self.n=1
        self.C=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x!=-1])
    def AND(self,a,b):
        if -1 in (a,b): return -1
        if a==1: return b
        if b==1 or a==b: return a
        z=self.var()
        self.add(-z,a);self.add(-z,b);self.add(z,-a,-b)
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
                    self.add(-a,z);self.add(-x,-b,z)
                    self.add(-z,a,b);self.add(-z,a,x)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,ls,k):
        if k==0:
            for x in ls:self.add(-x)
        else:
            self.add(self.scan(ls,k,True)[-1][k])

f=CNF()
B={e:f.var() for e in pairs}
def b(v,w):return B[min(v,w),max(v,w)]
H={}
O={}
for a,c in pairs:
    x=f.var()
    H[a,c],H[c,a]=x,-x
    O[a,c]=f.AND(-b(a,c),x)
    O[c,a]=f.AND(-b(a,c),-x)
for a,c,d in combinations(V,3):
    for u,v,w in ((a,c,d),(c,d,a),(d,a,c)):
        f.add(-H[v,u],b(v,w),b(w,u))
for a,c,d,e in combinations(V,4):
    f.add(b(a,c),b(c,d),b(d,e),b(a,e))

# Bidirectional staircase DP. out[i,j,t] means an outer extension can
# put ij at role t=0,...,6 without requiring ij itself; inn is dual.
# If both exist, ij must be red, whichever role is missing.
def extensions(outer):
    reach={}
    for t in (range(7) if outer else range(6,-1,-1)):
        if t==(0 if outer else 6):
            reach[t]={e:1 for e in pairs}
            continue
        old=reach[t-1 if outer else t+1]
        rows=(t%2==0) if outer else (t%2==0)
        # Outer predecessor of role 1,3,5 is above in its column;
        # inner successor of role 0,2,4 is BELOW in its column.
        if not outer: rows=not rows
        cur={}
        for v in V:
            line=([(v,w) for w in V if v<w] if rows else [(w,v) for w in V if w<v])
            if (outer and rows) or (not outer and not rows): line.reverse()
            seen=-1
            for e in line:
                cur[e]=seen
                seen=f.OR(seen,f.AND(B[e],old[e]))
        reach[t]=cur
    return reach
out,inn=extensions(True),extensions(False)
for e in pairs:
    for t in range(7):
        f.add(-B[e],-out[t][e],-inn[t][e])

# Keep the two small exact edge-total selectors, one for each direction
# of red deficiency. The mixed cap is unconditional, hence also covers
# the requested conditional prefix inequalities.
defs=[[],[]]
sat={}
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    I=f.scan([O[w,v] for w in cyc],7,True)
    A=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
    sat[v]=f.AND(I[-1][7],A[0][7])
    for h in range(1,8):
        for i in range(25):f.add(-I[i][h],-A[i][8-h])
    defs[0].extend(-x for x in I[-1][1:])
    defs[1].extend(-x for x in A[0][1:])

# For an empty arc the red incidence counts of its endpoints on its
# interior sum to at most its length. Explicit threshold implications
# apply to all chords, with no assumptions about witness edges.
rp={};rs={}
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    rp[v]=f.scan([-b(v,w) for w in cyc],14,True)
    rs[v]=f.scan([-b(v,w) for w in cyc[::-1]],14,True)
for v in V:
    for d in range(1,25):
        w=(v+d)%25
        for k in range(max(1,d-14),min(d,14)+1):
            if d-k>0:
                f.add(-H[v,w],-rp[v][d-1][k],-rs[w][d-1][d-k])

misses=[]
for inside in (False,True):
    p=B
    slots=[]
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
                if seen!=-1:q[e]=f.AND(p[e],seen)
                seen=f.OR(seen,p[e])
            slots.append(-seen)
        p=q
    assert len(slots)==129
    for z in p.values():f.add(-z)
    misses.append(slots)

# Profile masks; intersecting these along a row determinizes the
# nondeterministic profile language. Reduce equivalent residual BDDs.
byc=[0]*15
red=[[0,0] for _ in range(14)]
gap=[[[0,0] for _ in range(15)] for _ in range(2)]
for j,(c,word,signs) in enumerate(patterns):
    z=1<<j
    byc[c]|=z
    for h,plus in enumerate(word): red[h][plus]|=z
    for left,h,plus in signs: gap[left][h][plus]|=z

def compile_row(v):
    line=[w for w in V if w!=v]
    @lru_cache(None)
    def mux(x,lo,hi):
        if lo==hi:return lo
        if lo==-1 and hi==1:return x
        if lo==1 and hi==-1:return -x
        if lo==-1:return f.AND(x,hi)
        if hi==-1:return f.AND(-x,lo)
        if lo==1:return f.OR(-x,hi)
        if hi==1:return f.OR(x,lo)
        z=f.var()
        f.add(-z,x,lo);f.add(-z,-x,hi);f.add(-z,lo,hi)
        f.add(z,x,-lo);f.add(z,-x,-hi);f.add(z,-lo,-hi)
        return z
    @lru_cache(None)
    def build(i,h,mask):
        if not mask or h>14 or i-h>10:return -1
        if i==v:mask&=byc[h]
        if not mask:return -1
        if i==24:return 1 if h==14 else -1
        w=line[i]
        rbranch=(-1 if h==14 else
                 mux(H[v,w],build(i+1,h+1,mask&red[h][0]),
                            build(i+1,h+1,mask&red[h][1])))
        q=gap[w<v][h]
        bbranch=mux(H[v,w],build(i+1,h,mask&q[0]),build(i+1,h,mask&q[1]))
        return mux(b(v,w),rbranch,bbranch)
    mask=sum(byc[c] for c in range(max(0,14-(24-v)),min(14,v)+1))
    before=f.n
    root=build(0,0,mask)
    f.add(-sat[v],root)
    size=f.n-before
    build.cache_clear()
    mux.cache_clear()
    return size

sizes=[compile_row(v) for v in V]
print("row BDD gate counts",sizes,"base vars",f.n,"clauses",len(f.C),
      "setup seconds",round(monotonic()-start,2),flush=True)

def recount(bits):
    E={e for e,x in zip(pairs,bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(V,4))
    ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
           and (c,g) not in E and (c,f) not in E and (d,f) not in E
           and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
    return 300-len(E),mc,ap

for iteration,m in enumerate((126,129,127,128)):
    n0,c0=f.n,len(f.C)
    for ds in defs:f.exact(ds,m-125)
    for ms in misses:f.exact(ms,129-m)
    # In the outer peeling, six distinct column slots must be filled
    # inside the first four, and six distinct row slots inside the last
    # four, unless the corresponding slots are missed.
    boundary=[-B[e] for e in pairs if e[1]<4 or e[0]>=21]
    if m==129:
        for x in boundary:f.add(-x)
    else:
        f.scan(boundary,129-m,True)
    allowance=max(2,min(53,(276-(monotonic()-start))/(4-iteration)-6))
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=Timer(allowance,s.interrupt)
        timer.start()
        t=monotonic()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("blue",m,"vars",f.n,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
              flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if B[e] in pos else "1" for e in pairs)
            counts=recount(bits)
            print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
                  "tuple totals",comb(25,4),comb(25,8),flush=True)
            assert counts==(m,0,0)
            break
        if ans is False:
            proof=s.get_proof() or []
            h=sha256()
            for l in proof:h.update((l+"\n").encode())
            print("proof lines",len(proof),"sha256",h.hexdigest(),flush=True)
            deadline=min(start+283,monotonic()+max(10,55-8*iteration))
            checked=0
            with Minisat22(bootstrap_with=f.C) as verifier:
                for l in proof+["0"]:
                    if l.startswith("d "):continue
                    if checked%256==0 and monotonic()>deadline:
                        print("RUP check incomplete after",checked,flush=True)
                        break
                    xs=list(map(int,l.split()))
                    assert xs and xs.pop()==0
                    ok,_=verifier.propagate(assumptions=[-x for x in xs])
                    if ok:
                        print("non-RUP addition",checked+1,flush=True)
                        break
                    checked+=1
                    if not xs:
                        print("blue",m,"RUP VERIFIED",checked,"additions",flush=True)
                        break
                    verifier.add_clause(xs)
    del f.C[c0:]
    f.n=n0
```
