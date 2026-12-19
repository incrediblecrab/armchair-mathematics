```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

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
        if a==-b or -1 in (a,b): return -1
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
                if a==-1 or b==1: z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z); self.add(-x,-b,z)
                    self.add(-z,a,x); self.add(-z,a,b)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if k==0:
            for x in xs: self.add(-x)
        else:
            self.add(self.scan(xs,k,True)[-1][k])

def recount(n,bits):
    E={e for e,x in zip(combinations(range(n),2),bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(range(n),4))
    ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
           and (c,g) not in E and (c,f) not in E and (d,f) not in E
           and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return n*(n-1)//2-len(E),mc,ap

# Each cell has seven possible AP8 edge roles. The two extensions
# of a role use disjoint vertices. Compute both WITHOUT using the
# colour of the cell whose role is being tested.
def roles(f,n,B):
    V=range(n)
    def sweep(outer):
        old={e:1 for e in B}
        ans={0 if outer else 6:old}
        for t in (range(1,7) if outer else range(5,-1,-1)):
            rows=(t%2==0) if outer else (t%2==1)
            cur={}
            for v in V:
                line=([(v,w) for w in range(v+1,n)] if rows else
                      [(w,v) for w in range(v)])
                if (rows and outer) or (not rows and not outer):line.reverse()
                seen=-1
                for e in line:
                    cur[e]=seen
                    seen=f.OR(seen,f.AND(B[e],old[e]))
            ans[t]=old=cur
        return ans
    left,right=sweep(True),sweep(False)
    return {e:[f.AND(left[t][e],right[t][e]) for t in range(7)] for e in B}

# Differential check the single-missing-edge oracle before applying
# maximality. At n=8 this tests each path role against its definition.
E8=list(combinations(range(8),2))
P8={(0,7),(1,7),(1,6),(2,6),(2,5),(3,5),(3,4)}
for absent in list(sorted(P8))+[None]:
    B0={e:1 if e in P8 and e!=absent else -1 for e in E8}
    R0=roles(CNF(),8,B0)
    for e in E8:
        assert (1 in R0[e]) == (e in P8 and all(B0[g]==1 for g in P8 if g!=e))
print("all seven single-edge completions checked",flush=True)

f=CNF()
B={e:f.var() for e in pairs}
def b(x,y): return B[min(x,y),max(x,y)]
H={};O={}
for x,y in pairs:
    z=f.var()
    H[x,y],H[y,x]=z,-z
    O[x,y]=f.AND(-B[x,y],z)
    O[y,x]=f.AND(-B[x,y],-z)
for x,y,z in combinations(V,3):
    for a,c,d in ((x,y,z),(y,z,x),(z,x,y)):
        f.add(-H[c,a],b(c,d),b(d,a))
for a,c,d,e in combinations(V,4):
    f.add(b(a,c),b(c,d),b(d,e),b(a,e))

R=roles(f,25,B)
for e in pairs:
    for s in R[e]: f.add(-B[e],-s)
    # Lossless specifically at 129: adding a missing blue edge gives
    # 130 blue edges, which the six-round bound rules out without AP8.
    f.add(B[e],*R[e])

# Use both ends of a zigzag for the density bound. Include the two
# pure schedules and all schedules switching ends exactly once.
def peel(schedule):
    p=B; outer=inner=0
    for useouter in schedule:
        rows=(outer%2==1) if useouter else (inner%2==0)
        q={}
        for v in V:
            line=([(v,w) for w in V if (v,w) in p] if rows else
                  [(w,v) for w in V if (w,v) in p])
            if not line: continue
            if (rows and useouter) or (not rows and not useouter):line.reverse()
            f.add(*(p[e] for e in line))
            seen=-1
            for i,e in enumerate(line):
                if i:q[e]=f.AND(p[e],seen)
                seen=f.OR(seen,p[e])
        p=q
        outer+=useouter
        inner+=not useouter
    for s in p.values():f.add(-s)
for sched in sorted({tuple([x]*k+[not x]*(6-k)) for x in (False,True) for k in range(7)}):
    peel(sched)

I={};A={};pre={};suf={};exc={};defs=[[],[]]
for v in V:
    cyc=[(v+t)%25 for t in range(1,25)]
    for s,ls in ((0,[O[w,v] for w in cyc]),(1,[O[v,w] for w in cyc])):
        pre[v,s]=f.scan(ls,7,True)
        suf[v,s]=f.scan(ls[::-1],7,True)[::-1]
        (A if s else I)[v]=pre[v,s][-1]
        defs[s].extend(-z for z in pre[v,s][-1][1:])
    for i in range(25):
        for k in range(1,8):f.add(-pre[v,0][i][k],-suf[v,1][i][8-k])
    deg=f.scan([b(v,w) for w in V if w!=v],18,True)[-1]
    f.add(deg[10])
    exc[v]=[1]+deg[11:]+[-1]
    for k in range(1,9):
        for a in range(8):
            c=k-a
            if 0<=c<=7:
                z=1 if a==0 else -I[v][8-a]
                t=1 if c==0 else -A[v][8-c]
                f.add(-z,-t,exc[v][k])
for ds in defs:f.exact(ds,4)
f.exact([z for v in V for z in exc[v][1:-1]],8)

def ge(x,k):return 1 if k<=0 else x[k] if k<len(x) else -1

# Count endpoint defect sums once per unordered pair. This couples
# all full-class span inequalities using the same two endpoints.
sd={}
for u,w in pairs:
    tab=[1]+[f.var() for _ in range(8)]+[-1]
    for k in range(1,9):
        for a in range(k+1):
            f.add(-exc[u][a],-exc[w][k-a],tab[k])
        for a in range(k):
            f.add(exc[u][a+1],exc[w][k-a],-tab[k])
    sd[u,w]=tab

# Let C be a full class of v, and scan its members clockwise from v.
# For u,w in C in that order, every common red neighbour of u,w
# lies outside the arc u..w (v is already a common red neighbour).
# There are >=10-d_u-d_w common reds: both endpoints are blue to
# the other five members of C. Members of C outside u..w consume
# further vertices on that outside arc and cannot be common reds.
span_clauses=0
for v in V:
    cyc=[(v+i)%25 for i in range(1,25)]
    for s in (0,1):
        pool=[O[v,w] if s else O[w,v] for w in cyc]
        full=pre[v,s][-1][7]
        for i,u in enumerate(cyc):
            for j in range(i+1,24):
                w=cyc[j]
                outside=24-(j-i)
                if outside>=15:continue
                ds=sd[min(u,w),max(u,w)]
                both=f.AND(full,f.AND(pool[i],pool[j]))
                for h in range(min(i,5)+1):
                    for k in range(min(23-j,5-h)+1):
                        need=10+h+k-outside
                        if need<=0:continue
                        f.add(-both,-ge(pre[v,s][i],h),-ge(suf[v,s][j+1],k),
                              ge(ds,need))
                        span_clauses+=1

# A second aggregate constraint does not require full classes. If H
# chooses an empty arc, every vertex on it is blue to an endpoint.
# Every common-blue vertex ANYWHERE increases the common-red lower
# bound; on the occupied arc it also uses up a potential red position.
for u,w in pairs:
    common={x:f.AND(b(u,x),b(w,x)) for x in V if x not in (u,w)}
    bothblue=f.scan(list(common.values()),13)[-1]
    ds=sd[u,w]
    for y,z in ((u,w),(w,u)):
        length=(z-y)%25
        other=[(z+i)%25 for i in range(1,25-length)]
        outside=len(other)
        if outside>=19:continue
        side=f.scan([common[x] for x in other],min(13,outside))[-1]
        for base,guard in ((3,()),(5,(-b(u,w),))):
            for a in range(14):
                for k in range(min(outside,13,a)+1):
                    need=base+a+k-outside
                    if need>0:
                        f.add(-H[y,z],*guard,-ge(bothblue,a),-ge(side,k),ge(ds,need))

f.C=list(dict.fromkeys(map(tuple,f.C)))
print("blue 129 maximality clauses",len(R),"full-class span clauses",span_clauses,
      "variables",f.n,"distinct clauses",len(f.C),
      "setup seconds",round(monotonic()-start,2),flush=True)

with Glucose4(bootstrap_with=f.C,with_proof=True) as solver:
    timer=Timer(max(1,195-(monotonic()-start)),solver.interrupt)
    timer.start()
    try:ans=solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("blue 129",ans,"conflicts",solver.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-start,2),flush=True)
    if ans is True:
        pos=set(solver.get_model())
        bits="".join("0" if B[e] in pos else "1" for e in pairs)
        counts=recount(25,bits)
        print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
              "tuple totals 12650 1081575",flush=True)
        assert counts==(129,0,0)
    elif ans is False:
        proof=solver.get_proof() or []
        h=sha256()
        for l in proof:h.update((l+"\n").encode())
        print("proof lines",len(proof),"sha256",h.hexdigest(),flush=True)
        checked=0
        with Minisat22(bootstrap_with=f.C) as verifier:
            for l in proof+["0"]:
                if l.startswith("d "):continue
                if checked%256==0 and monotonic()-start>284:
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
                    print("blue 129 RUP VERIFIED",checked,"additions",flush=True)
                    break
                verifier.add_clause(xs)
```
