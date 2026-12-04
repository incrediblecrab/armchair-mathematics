```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(25)
edges = list(combinations(V, 2))

def has_ap(G):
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

# Compute single-blue-insertion tables as before, but also record how
# many OTHER red neighbours a signed red rank can share with its centre.
# If both vertices are saturated this must be >=3. A shortfall identifies
# the *specific* neighbour that has to absorb degree defect.
profiles=[[] for _ in range(15)]
for ss in combinations(range(14),7):
    S=set(ss)
    if any(2*sum(j<t for j in S)<t for t in range(1,15)): continue
    for c in range(15):
        seq=list(range(14-c,14))+list(range(14-c))
        G=[[False]*14 for _ in range(14)]
        for i,j in combinations(range(14),2):
            a,b=sorted((seq[i],seq[j]))
            G[i][j]=G[j][i]=not(a in S and b not in S)
        if has_ap(G): continue
        signs={}
        for left in (True,False):
            for h in (range(c+1) if left else range(c,15)):
                order=list(range(c))+[-1]+list(range(c,14))
                order.insert(h if left else h+1,-2)
                allowed=[]
                for plus in (False,True):
                    J=[[False]*16 for _ in range(16)]
                    for i,j in combinations(range(16),2):
                        a,b=order[i],order[j]
                        if min(a,b)>=0: blue=G[a][b]
                        elif {a,b}=={-1,-2}: blue=True
                        elif -1 in (a,b): blue=False
                        else:
                            r=max(a,b)
                            blue=(r<h if (r<c)==left else r>=c)==plus
                        J[i][j]=J[j][i]=blue
                    if not has_ap(J): allowed.append(plus)
                assert len(allowed)<=1
                signs[left,h]=tuple(allowed)
        needs=tuple(max(0,3-sum(not G[i][j] for j in range(14) if i!=j))
                    for i in range(14))
        profiles[c].append((tuple(x in S for x in seq),signs,needs))
print("saturated profiles by minimum number of defective red neighbours",
      {k:sum(sum(x>0 for x in need)==k for group in profiles for _,_,need in group)
       for k in sorted({sum(x>0 for x in need) for group in profiles for _,_,need in group})},
      flush=True)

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
                    self.add(-z,a,x);self.add(-z,a,b)
                q.append(z)
            rows.append(q)
        return rows
    def exact(self,xs,k):
        if not k:
            for x in xs:self.add(-x)
        else:self.add(self.scan(xs,k,True)[-1][k])

def ge(row,k):return 1 if k<=0 else row[k] if k<len(row) else -1

def build(m,maxdef):
    f=F()
    delta=m-125
    D=2*delta
    B={e:f.var() for e in edges}
    def b(x,y):return B[min(x,y),max(x,y)]
    H={};O={};P={}
    for x,y in edges:
        z=f.var()
        H[x,y],H[y,x]=z,-z
        for v,w in ((x,y),(y,x)):
            O[v,w]=f.AND(-b(v,w),H[v,w])
            P[v,w]=f.AND(b(v,w),H[v,w])
    for a,c,d in combinations(V,3):
        for x,y,z in ((a,c,d),(c,d,a),(d,a,c)):
            f.add(-H[y,x],b(y,z),b(z,x))
    for a,c,d,e in combinations(V,4):f.add(b(a,c),b(c,d),b(d,e),b(a,e))

    prev={(i,j):1 for i in V for j in range(i,25)}
    for t in range(2,9):
        cur={}
        for width in range(t-1,25):
            for i in range(25-width):
                j=i+width
                x,y=(((i,j-1),(i+1,j)) if t%2==0 else ((i+1,j),(i,j-1)))
                z=-1 if t==8 else f.var()
                cur[i,j]=z
                f.add(-cur.get(x,-1),z);f.add(-b(i,j),-prev[y],z)
        prev=cur

    exc={};rp={};defs=[[],[]]
    for v in V:
        cyc=[(v+t)%25 for t in range(1,25)]
        I=f.scan([O[w,v] for w in cyc],7,True)
        A=f.scan([O[v,w] for w in cyc[::-1]],7,True)[::-1]
        for i in range(25):
            for k in range(1,8):f.add(-I[i][k],-A[i][8-k])
        line=[w for w in V if w!=v]
        rp[v]=f.scan([-b(v,w) for w in line],14,True)
        row=rp[v][-1]
        exc[v]=[1]+[-row[15-k] for k in range(1,D+1)]+[-1]
        f.add(row[14-D])
        for ds,r in zip(defs,(I[-1],A[0])):
            ds.extend(-z for z in r[1:])
            f.add(r[7],exc[v][1])
            if maxdef==1:
                f.add(r[7-delta])
                f.add(-exc[v][1],-r[8-delta])
        if maxdef==1:
            for k in range(2,D+1):f.add(-exc[v][1],exc[v][k])
    for ds in defs:f.exact(ds,delta)
    f.exact([z for v in V for z in exc[v][1:-1]],D)
    if maxdef<min(25,D):
        f.scan([exc[v][1] for v in V],maxdef,True)
    if maxdef==1:f.add(*(exc[v][1] for v in V))

    # Apply the blue edge-slot bounds, with the exact ordered AP test
    # already imposed. No colour of any witness edge is assumed.
    for inner in (False,True):
        p=B;vac=[]
        for t in range(6):
            q={};rows=(t%2==0) if inner else (t%2==1)
            for v in V:
                line=([(v,w) for w in V if (v,w) in p] if rows else
                      [(w,v) for w in V if (w,v) in p])
                if not line:continue
                if (rows and not inner) or (inner and not rows):line.reverse()
                seen=-1
                for i,e in enumerate(line):
                    if i:q[e]=f.AND(seen,p[e])
                    seen=f.OR(seen,p[e])
                vac.append(-seen)
            p=q
        for z in p.values():f.add(-z)
        f.exact(vac,129-m)

    for v in V:
        line=[w for w in V if w!=v]
        pref=rp[v]
        rank=[f.var() for _ in range(14)]
        nr=[[1]+[f.var() for _ in range(3)] for h in rank]
        gap={(left,h,s):f.var() for left in (False,True)
             for h in range(15) for s in (False,True)}
        for i,w in enumerate(line):
            for h in range(max(0,i-(10+D)),min(i,14)+1):
                g=(-ge(pref[i],h),ge(pref[i],h+1))
                if h<14:
                    f.add(*g,-O[v,w],rank[h]);f.add(*g,-O[w,v],-rank[h])
                    for k in range(1,4):
                        f.add(*g,b(v,w),-nr[h][k],exc[w][k])
                for s,p in ((True,P[v,w]),(False,P[w,v])):
                    f.add(*g,-p,gap[w<v,h,s])
        for c,group in enumerate(profiles):
            if c>v or 14-c>24-v:continue
            opts=[]
            for word,signs,needs in group:
                if sum(x>0 for x in needs)>maxdef or sum(needs)>D:continue
                z=f.var();opts.append(z)
                for h,plus in enumerate(word):
                    f.add(-z,rank[h] if plus else -rank[h])
                    if needs[h]:f.add(-z,nr[h][needs[h]])
                for (left,h),sign in signs.items():
                    for s in (False,True):
                        if s not in sign:f.add(-z,-gap[left,h,s])
            f.add(exc[v][1],-ge(pref[v],c),ge(pref[v],c+1),*opts)

        # Pairwise lower bounds on triangles and forced blue degrees.
        cyc=[(v+t)%25 for t in range(1,25)]
        def pre(ls,k):return f.scan(ls,k)
        def suf(ls,k):return f.scan(ls[::-1],k)[::-1]
        a=pre([-P[v,w] for w in cyc],11)
        c=suf([H[v,w] for w in cyc],11)
        d=pre([H[w,v] for w in cyc],11)
        e=suf([-P[w,v] for w in cyc],11)
        r=pre([-b(v,w) for w in cyc],10)
        s=suf([-b(v,w) for w in cyc],10)
        o=pre([O[v,w] for w in cyc],3)
        ii=suf([O[w,v] for w in cyc],3)
        for i,w in enumerate(cyc):
            for z,p,q in ((O[v,w],a[i],c[i+1]),(O[w,v],d[i],e[i+1])):
                for k in range(max(0,11-(23-i)),min(11,i)+1):
                    f.add(-z,-ge(p,k),-ge(q,11-k),exc[w][1])
            for z,p in ((P[v,w],r[i]),(P[w,v],s[i+1])):
                f.add(-z,-ge(p,10),exc[w][1])
            for z,p,k in ((O[v,w],ii[i+1],3),(O[w,v],o[i],3),
                          (P[v,w],s[i+1],5),(P[w,v],r[i],5)):
                for du in range(min(D,k-1)+1):
                    for dw in range(min(D,k-1-du)+1):
                        f.add(-z,exc[v][du+1],exc[w][dw+1],ge(p,k-du-dw))
    f.gate.cache_clear()
    return f,B

def recount(bits):
    E={e for e,x in zip(edges,bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(V,4))
    ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
           and (c,g) not in E and (c,f) not in E and (d,f) not in E
           and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(V,8))
    return 300-len(E),mc,ap

def run(m,limit,budget,checkbudget):
    f,B=build(m,limit)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=Timer(budget,s.interrupt);timer.start()
        t=monotonic()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print("blue",m,"at most",limit,"defective vertices, unrestricted locations",
              "vars",f.n,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
              flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if B[e] in pos else "1" for e in edges)
            counts=recount(bits)
            print("lex red bits",bits,"independent (blue,MC4,AP8)",counts,
                  "over 12650 and 1081575 tuples",flush=True)
            assert counts==(m,0,0)
        elif ans is False:
            proof=s.get_proof() or []
            h=sha256()
            for l in proof:h.update((l+"\n").encode())
            deadline=min(start+284,monotonic()+checkbudget)
            checked=0
            with Minisat22(bootstrap_with=f.C) as verifier:
                for l in proof+["0"]:
                    if l.startswith("d "):continue
                    if checked%256==0 and monotonic()>deadline:
                        print("RUP incomplete after",checked,"additions",flush=True)
                        break
                    xs=list(map(int,l.split()))
                    assert xs and xs.pop()==0
                    ok,_=verifier.propagate(assumptions=[-x for x in xs])
                    assert not ok,("not RUP",checked+1)
                    checked+=1
                    if not xs:
                        print("RUP VERIFIED",m,limit,checked,
                              "additions; proof sha256",h.hexdigest(),flush=True)
                        break
                    verifier.add_clause(xs)
    return ans

for m,k,sec,chk in ((129,1,16,15),(128,1,17,15),(127,1,23,20),
                     (129,2,40,22),(128,2,40,22),(127,2,45,24)):
    left=281-(monotonic()-start)
    if left<5:break
    if run(m,k,min(sec,left-3),min(chk,max(1,left-sec))) is True:break
```
