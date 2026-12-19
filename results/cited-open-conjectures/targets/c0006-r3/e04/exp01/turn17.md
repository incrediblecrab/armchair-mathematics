```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()

class CNF:
    def __init__(self):
        self.n = 1
        self.C = [[1]]
        self.cache = {}
    def var(self):
        self.n += 1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x != -1])
    def AND(self,a,b):
        if -1 in (a,b) or a == -b: return -1
        if a == 1: return b
        if b == 1 or a == b: return a
        key = (min(a,b),max(a,b))
        if key not in self.cache:
            z = self.cache[key] = self.var()
            self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return self.cache[key]
    def OR(self,a,b): return -self.AND(-a,-b)
    def any(self,xs):
        xs = tuple(dict.fromkeys(x for x in xs if x != -1))
        if not xs: return -1
        if 1 in xs: return 1
        if len(xs)==1: return xs[0]
        z=self.var()
        for x in xs: self.add(-x,z)
        self.add(-z,*xs)
        return z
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
                    self.add(-z,a,b); self.add(-z,a,x)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if k==0:
            for x in xs: self.add(-x)
        else:
            self.add(self.scan(xs,k,True)[-1][k])
    def atmost(self,xs,k):
        if not k:
            for x in xs:self.add(-x)
        elif xs:self.scan(xs,k,True)

def sweeps(f,n,B,outer):
    reach=[{e:1 for e in B}]
    axes=[]
    for k in range(6):
        rows=(k%2==1) if outer else (k%2==0)
        lines=[]
        cur={}
        for v in range(n):
            line=([(v,w) for w in range(v+1,n)] if rows else
                  [(w,v) for w in range(v)])
            if (outer and rows) or (not outer and not rows):line.reverse()
            lines.append(line)
            seen=-1
            for e in line:
                cur[e]=seen
                seen=f.OR(seen,f.AND(B[e],reach[-1][e]))
        axes.append(lines)
        reach.append(cur)
    return reach,axes

def role_constraints(f,n,m,B):
    # L_i and R_j are *exact* existence predicates without the central
    # edge, using i exterior and j interior extensions respectively.
    # Unlike ordinary peeling, neither predicate needs to be monotone
    # in its length. Count every true->false transition of their product.
    L,LA=sweeps(f,n,B,True)
    R,RA=sweeps(f,n,B,False)
    allblue={e:1 for e in B}
    l,_=sweeps(CNF(),n,allblue,True)
    r,_=sweeps(CNF(),n,allblue,False)
    for e in B:
        for i in range(7):
            f.add(-B[e],-L[i][e],-R[6-i][e])
        if m==6*n-21:
            f.add(B[e],*(f.AND(L[i][e],R[6-i][e]) for i in range(7)))

    slack=6*n-21-m
    miss={}
    gain={}
    for i in range(6):
        for j in range(6-i):
            for outer in (False,True):
                T,U,k,h,axes,gg,gg2=((L,R,i,j,LA,l,r) if outer else
                                      (R,L,j,i,RA,r,l))
                empty=[]
                gains=[]
                for line in axes[k]:
                    domain=[e for e in line if gg[k][e]==gg2[h][e]==1]
                    if not domain:continue
                    picks=[]
                    for e in domain:
                        # If the next extension is absent, e is first
                        # among B & T[k] in its scanned line. Thus at
                        # most ONE edge can be lost from this line.
                        pivot=f.AND(B[e],f.AND(T[k][e],-T[k+1][e]))
                        picks.append(f.AND(pivot,U[h][e]))
                    if not slack:f.add(*picks)
                    else:empty.append(-f.any(picks))
                assert sum(any(gg[k][e]==gg2[h][e]==1 for e in line)
                           for line in axes[k]) == n-1-i-j
                for e in B:
                    if gg[k+1][e]!=1 or gg2[h][e]!=1:continue
                    if not slack:
                        f.add(-B[e],-U[h][e],-T[k+1][e],T[k][e])
                    elif k:
                        gains.append(f.AND(f.AND(B[e],U[h][e]),
                                           f.AND(-T[k][e],T[k+1][e])))
                miss[i,j,outer]=empty
                gain[i,j,outer]=[z for z in gains if z!=-1]
    if slack:
        # Telescope along any schedule from (0,0) to i+j=6. Initially
        # there are m cells, finally zero. Vacancies + gains = slack,
        # since exactly 6n-21 lines are available along every schedule.
        # Summarize each transition cost once before combining schedules.
        costs={}
        for key in miss:
            ls=miss[key]+gain[key]
            costs[key]=f.scan(ls,slack,True)[-1][1:]
        # Longest accumulated cost of a path to a grid point. A one-way
        # threshold implication suffices for this universal upper bound.
        reach={(0,0):[1]+[-1]*slack}
        for depth in range(1,7):
            for i in range(depth+1):
                j=depth-i
                cur=[1]+[f.var() for _ in range(slack)]
                reach[i,j]=cur
                for ii,jj,o in ((i-1,j,True),(i,j-1,False)):
                    if min(ii,jj)<0:continue
                    p=reach[ii,jj]; q=[1]+costs[ii,jj,o]
                    for a in range(slack+1):
                        for b in range(slack+1):
                            if a+b:
                                f.add(-p[a],-q[b],cur[a+b] if a+b<=slack else -1)
    return L,R,l,r,LA,RA

def recount(n,bits):
    E={e for e,x in zip(combinations(range(n),2),bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(range(n),4))
    ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
           and (c,g) not in E and (c,f) not in E and (d,f) not in E
           and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return n*(n-1)//2-len(E),mc,ap

def build(n,m):
    V=range(n)
    f=CNF()
    pairs=list(combinations(V,2))
    B={e:f.var() for e in pairs}
    def b(x,y):return B[min(x,y),max(x,y)]
    H={};O={}
    for x,y in pairs:
        h=f.var()
        H[x,y],H[y,x]=h,-h
        O[x,y]=f.AND(-b(x,y),h)
        O[y,x]=f.AND(-b(x,y),-h)
    for x,y,z in combinations(V,3):
        for a,c,d in ((x,y,z),(y,z,x),(z,x,y)):
            f.add(-H[c,a],b(c,d),b(d,a))
    for a,c,d,e in combinations(V,4): f.add(b(a,c),b(c,d),b(d,e),b(a,e))

    L,R,l,r,LA,RA=role_constraints(f,n,m,B)
    if m==6*n-21:
        # For each pure pivot, every geometrically available mixed
        # transition in that same line must use the SAME pivot. Hence
        # its opposite extension is forced up to an explicit length.
        hist=[0]*6
        for T,U,g,g2,axes in ((L,R,l,r,LA),(R,L,r,l,RA)):
            for k in range(6):
                for line in axes[k]:
                    hs=[h for h in range(6-k) if any(g[k][e]==g2[h][e]==1 for e in line)]
                    if not hs:continue
                    h=max(hs);hist[h]+=1
                    for e in line:f.add(-B[e],-T[k][e],T[k+1][e],U[h][e])
        print("extremal pivot slots by required opposite depth",hist,flush=True)

    delta=m-(len(pairs)-7*n)
    D=2*delta
    defs=[[],[]]; exc={}
    for v in V:
        cyc=[(v+t)%n for t in range(1,n)]
        I=f.scan([O[w,v] for w in cyc],7,True)
        A=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
        for i in range(n):
            for k in range(1,8):f.add(-I[i][k],-A[i][8-k])
        for ds,row in zip(defs,(I[-1],A[0])):ds.extend(-x for x in row[1:])
        deg=f.scan([b(v,w) for w in V if w!=v],min(n-1,n-15+D),True)[-1]
        f.add(deg[n-15]);exc[v]=[1]+deg[n-14:]+[-1]
    for ds in defs:f.exact(ds,delta)
    f.exact([z for v in V for z in exc[v][1:-1]],D)

    # Common red neighbours must occupy the nonempty arc. Include
    # common blue neighbours when estimating how many reds are forced.
    for x,y in pairs:
        common={w:f.AND(b(x,w),b(y,w)) for w in V if w not in (x,y)}
        for v,w in ((x,y),(y,x)):
            arc=[(w+t)%n for t in range(1,(v-w)%n)]
            if len(arc)>12:continue
            base=28-n
            both=f.scan(list(common.values()),7)[-1]
            side=f.scan([common[u] for u in arc],min(5,len(arc)))[-1]
            for c in range(len(both)):
                for s in range(min(c,len(side)-1)+1):
                    for extra,guard in ((0,()),(2,(-b(x,y),))):
                        need=base+extra+c+s-len(arc)
                        if need<=0:continue
                        for i in range(min(D,need-1)+1):
                            j=need-1-i
                            f.add(-H[v,w],*guard,-both[c],-side[s],
                                  exc[x][min(i+1,len(exc[x])-1)],
                                  exc[y][min(j+1,len(exc[y])-1)])
    f.C=list(dict.fromkeys(map(tuple,f.C)))
    return f,B

def run(n,m,seconds,fixed=None):
    f,B=build(n,m)
    if fixed is not None:
        for z,x in zip(B.values(),fixed,strict=True):f.add(z if x=="0" else -z)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt);timer.start()
        t=monotonic()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print("n",n,"blue",m,"vars",f.n,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
              flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if z in pos else "1" for z in B.values())
            counts=recount(n,bits)
            print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,flush=True)
            assert counts==(m,0,0)
        elif ans is False:
            proof=s.get_proof() or []
            h=sha256()
            for l in proof:h.update((l+"\n").encode())
            print("proof lines",len(proof),"sha256",h.hexdigest(),flush=True)
            deadline=min(start+284,monotonic()+42)
            with Minisat22(bootstrap_with=f.C) as verifier:
                checked=0
                for l in proof+["0"]:
                    if l.startswith("d "):continue
                    if checked%256==0 and monotonic()>deadline:
                        print("RUP check incomplete after",checked,flush=True);break
                    xs=list(map(int,l.split()))
                    assert xs and xs.pop()==0
                    ok,_=verifier.propagate(assumptions=[-x for x in xs])
                    assert not ok,("not RUP",checked+1)
                    checked+=1
                    if not xs:
                        print("blue",m,"RUP VERIFIED",checked,"additions",flush=True);break
                    verifier.add_clause(xs)
    return ans

hx="009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
bits24="".join(f"{int(x,16):04b}" for x in hx)
assert run(24,121,10,bits24) is True
for i,m in enumerate((129,128,127)):
    left=277-(monotonic()-start)
    if left<5:break
    if run(25,m,max(1,min(85,left/(3-i)-3))) is True:break
```
