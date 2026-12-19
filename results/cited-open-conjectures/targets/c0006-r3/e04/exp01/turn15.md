```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

start = monotonic()

def recount(n, bits):
    E = {e for e,x in zip(combinations(range(n),2),bits,strict=True) if x=="1"}
    c = sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
            for a,b,c,d in combinations(range(n),4))
    p = sum((a,h) not in E and (b,h) not in E and (b,g) not in E and
            (c,g) not in E and (c,f) not in E and (d,f) not in E and
            (d,e) not in E for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return n*(n-1)//2-len(E), c, p

# For a full directional class s[0]<...<s[6], insert x at rank j.
# Compute directly from the definition which edges at x would complete
# AP8. All other required edges are present in the K7.
path = [0,7,1,6,2,5,3,4]
at = []
for j in range(8):
    neigh = [v for a,b in zip(path,path[1:]) for u,v in ((a,b),(b,a)) if u==j]
    at.append(tuple(sorted(v-(v>j) for v in neigh)))
print("single-insertion forbidden blue rank sets (zero based)",at,flush=True)
assert at == [(6,), (5,6), (4,5), (3,4), (3,), (2,3), (1,2), (0,1)]

class F:
    def __init__(self):
        self.n=1
        self.C=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.C.append([x for x in xs if x!=-1])
    @lru_cache(None)
    def gate(self,a,b):
        z=self.var()
        self.add(-z,a);self.add(-z,b);self.add(z,-a,-b)
        return z
    def AND(self,a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1:return b
        if b==1 or a==b:return a
        return self.gate(min(a,b),max(a,b))
    def OR(self,a,b):return -self.AND(-a,-b)
    def scan(self,xs,k,cap=False):
        rows=[[1]+[-1]*k]
        for x in xs:
            p=rows[-1]
            if cap:self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1:z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z);self.add(-x,-b,z)
                    self.add(-z,a,b);self.add(-z,a,x)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if k==0:
            for x in xs:self.add(-x)
        else:self.add(self.scan(xs,k,True)[-1][k])

def ge(row,k):
    return 1 if k<=0 else row[k] if k<len(row) else -1

def build(n,m):
    V=range(n)
    pairs=list(combinations(V,2))
    f=F()
    B={e:f.var() for e in pairs}
    def b(x,y):return B[min(x,y),max(x,y)]
    H={};O={}
    for x,y in pairs:
        h=f.var()
        H[x,y],H[y,x]=h,-h
        O[x,y]=f.AND(-B[x,y],h)
        O[y,x]=f.AND(-B[x,y],-h)
    for x,y,z in combinations(V,3):
        for a,c,d in ((x,y,z),(y,z,x),(z,x,y)):
            f.add(-H[c,a],b(c,d),b(d,a))
    for a,c,d,e in combinations(V,4):
        f.add(b(a,c),b(c,d),b(d,e),b(a,e))

    prev={(i,j):1 for i in V for j in range(i,n)}
    for t in range(2,9):
        cur={}
        for width in range(t-1,n):
            for i in range(n-width):
                j=i+width
                skip,tail=(((i,j-1),(i+1,j)) if t%2==0 else
                           ((i+1,j),(i,j-1)))
                z=-1 if t==8 else f.var()
                cur[i,j]=z
                f.add(-cur.get(skip,-1),z)
                f.add(-b(i,j),-prev[tail],z)
        prev=cur

    delta=m-(len(pairs)-7*n)
    D=2*delta
    deficits=[[],[]]
    full={}
    for v in V:
        cyc=[(v+t)%n for t in range(1,n)]
        I=f.scan([O[w,v] for w in cyc],7,True)
        A=f.scan([O[v,w] for w in reversed(cyc)],7,True)[::-1]
        for j in range(n):
            for k in range(1,8):f.add(-I[j][k],-A[j][8-k])
        for s,row in enumerate((I[-1],A[0])):
            deficits[s].extend(-z for z in row[1:])
            full[v,s]=row[7]
    for ds in deficits:f.exact(ds,delta)

    # A vertex owning a full class chooses its fourth member h.
    # This median indexes a unique clique: starting at s[3], reconstruct
    # s[4],s[2],s[5],s[1],s[6],s[0] successively, taking the nearest
    # candidate on the appropriate side adjacent to the ranks in at[j].
    # A nearer candidate would complete AP8 by insertion into gap j.
    hs=range(3,n-3)
    owner={}
    for v in V:
        for s in (0,1):
            opts=[]
            for h in hs:
                if h==v:continue
                q=owner[v,s,h]=f.var()
                opts.append(q)
                f.add(-q,full[v,s])
                f.add(-q,O[v,h] if s else O[h,v])
            f.add(-full[v,s],*opts)
            f.scan(opts,1,True)

    blueprefix={}
    dmin=n-15
    ex=[]
    for v in V:
        row=f.scan([b(v,w) for w in V if w!=v],min(n-1,dmin+D),True)
        blueprefix[v]=row
        f.add(row[-1][dmin])
        ex.extend(row[-1][dmin+1:])
    f.exact(ex,D)

    memberships={w:[] for w in V}
    for h in hs:
        active=f.var()
        own=[owner[v,s,h] for v in V if v!=h for s in (0,1)]
        f.add(-active,*own)
        for z in own:f.add(-z,active)
        M=[active if w==h else f.var() for w in V]
        for w in V:
            memberships[w].append(M[w])
            f.add(-M[w],active)
        for x,y in pairs:f.add(-M[x],-M[y],b(x,y))
        pref=f.scan(M,7,True)
        f.add(-active,pref[-1][7])
        f.add(-active,pref[h][3]); f.add(-active,-pref[h][4])
        ranks=[{} for _ in range(7)]
        for t in range(7):
            for w in V:
                if (w<h)!=(t<3) or (w>h)!=(t>3):continue
                if w<t or n-1-w<6-t or abs(w-h)<abs(t-3):continue
                z=f.AND(M[w],f.AND(pref[w][t],-ge(pref[w],t+1)))
                ranks[t][w]=z
            f.add(-active,*ranks[t].values())

        # redrank[x,t] is the colour from outsider x to selected rank t.
        # For an active clique, exactly one rank position selects its
        # value. The value is not needed if that position equals x.
        for x in V:
            rr=[]
            for rank in ranks:
                z=f.var()
                for w,sel in rank.items():
                    if w==x:continue
                    f.add(-sel,-z,-b(x,w));f.add(-sel,z,b(x,w))
                rr.append(z)
            gaps=[]
            for j in range(8):
                g=f.AND(active,f.AND(-M[x],f.AND(pref[x][j],-ge(pref[x],j+1))))
                gaps.append(g)
                f.add(-g,*(rr[t] for t in at[j]))

            # An owner is red to ALL seven clique members. Any two vertices
            # red to all seven lie in the same cyclic gap (otherwise choose
            # a member on each side for a red MC4). For every outsider x,
            # all its red clique-neighbours must lie on just one of the two
            # arcs between x and that owner gap. This even applies to
            # outsiders which do not themselves own a full class.
            if x==0: gaproot=[f.var() for _ in range(7)]
            if x!=h:
                for s in (0,1):
                    q=owner[x,s,h]
                    for j,g in enumerate(gaps):f.add(-q,-g,gaproot[j%7])
                    for w in V:
                        if w==x:continue
                        o=O[x,w] if s else O[w,x]
                        f.add(-q,-M[w],o);f.add(-q,M[w],-o)
            for j,g in enumerate(gaps):
                for root in range(7):
                    k=j%7
                    if k==root:continue
                    side=f.var()
                    first={(root+i)%7 for i in range((k-root)%7)}
                    for t,z in enumerate(rr):
                        f.add(-g,-gaproot[root],-z,side if t in first else -side)
        f.add(-active,*gaproot)
        f.scan(gaproot,1,True)

    # Every active clique containing w is contained in the closed blue
    # neighbourhood of w. Its median must have at least three members
    # of that neighbourhood on either side. Hence the number of distinct
    # active cliques containing w is at most blue_degree(w)-5.
    for w in V:
        cnt=f.scan(memberships[w],min(len(memberships[w]),dmin+D-5),True)[-1]
        for k in range(1,len(cnt)):
            f.add(-cnt[k],ge(blueprefix[w][-1],k+5))
        for h,z in zip(hs,memberships[w],strict=True):
            left=sum(1 for u in V if u<h and u!=w)
            f.add(-z,ge(blueprefix[w][left],3-int(w<h)))
            # The right-hand counterpart uses the suffix directly.
        suffix=f.scan([b(w,u) for u in reversed(V) if u!=w],3)
        for h,z in zip(hs,memberships[w],strict=True):
            right=sum(1 for u in V if u>h and u!=w)
            f.add(-z,ge(suffix[right],3-int(w>h)))
    return f,B

def run(n,m,seconds,fixed=None,phase=None):
    f,B=build(n,m)
    if fixed is not None:
        for z,x in zip(B.values(),fixed,strict=True):f.add(z if x=="0" else -z)
    print("instance",n,m,"variables",f.n,"clauses",len(f.C),flush=True)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        if phase:s.set_phases(phase(B))
        timer=Timer(seconds,s.interrupt);timer.start()
        t=monotonic()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print("blue",m,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t,2),flush=True)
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
            with Minisat22(bootstrap_with=f.C) as verifier:
                checked=0
                for l in proof+["0"]:
                    if l.startswith("d "):continue
                    if checked%256==0 and monotonic()-start>285:
                        print("RUP check incomplete after",checked,flush=True)
                        break
                    xs=list(map(int,l.split()))
                    assert xs and xs.pop()==0
                    ok,_=verifier.propagate(assumptions=[-x for x in xs])
                    if ok:
                        print("not RUP at addition",checked+1,flush=True)
                        break
                    checked+=1
                    if not xs:
                        print("blue",m,"RUP VERIFIED",checked,"additions",flush=True)
                        break
                    verifier.add_clause(xs)
    f.gate.cache_clear()
    return ans

hx="009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
bits24="".join(f"{int(x,16):04b}" for x in hx)
assert run(24,121,12,fixed=bits24) is True
old=dict(zip(combinations(range(24),2),bits24,strict=True))
def hints(B):
    # Duplicate a middle vertex for phases only; no N=25 edge is fixed.
    q=[min(i,12) if i<=13 else i-1 for i in range(25)]
    return [z if q[a]==q[b] or old[q[a],q[b]]=="0" else -z for (a,b),z in B.items()]
run(25,127,max(1,196-(monotonic()-start)),phase=hints)
```
