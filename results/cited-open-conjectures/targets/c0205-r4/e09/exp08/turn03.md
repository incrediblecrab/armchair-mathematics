```python
from itertools import combinations
from math import ceil
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, ITotalizer
from pysat.solvers import Solver

seed = (164,305,168,338,329,196,148,38,11)

def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def build(t):
    f=[i for i in range(9) for _ in range(1 if i in (0,6) else t)]
    n=len(f); u=f.index(1); v=f.index(5)
    X=sum(1<<i for i in range(n) if f[i] in (1,3,4,8))
    S=(1<<f.index(0))|(1<<f.index(6))
    pool=IDPool(); var=pool.id; F=[]; add=F.append
    a={(i,j):var() for i in range(n) for j in range(n) if i!=j
       and (f[i]==f[j] or seed[f[i]]>>f[j]&1)
       and ((f[i],f[j])!=(1,5) or (i,j)==(u,v))}
    def cm(xs,k,lower=False,guard=()):
        xs=list(xs)
        if lower and k<=0 or not lower and k>=len(xs):return
        if lower and k>len(xs) or not lower and k<0:add(list(guard));return
        F.extend(list(guard)+cl for cl in
                 (CardEnc.atleast if lower else CardEnc.atmost)(xs,k,vpool=pool).clauses)
    def unary(xs,m):
        with ITotalizer(lits=list(xs),ubound=m,top_id=pool.top) as enc:
            pool.top=enc.top_id
            F.extend(enc.cnf.clauses)
            return list(enc.rhs)
    o=[var() for _ in f]; d=[var() for _ in f]; both=[var() for _ in f]
    for i in range(n):
        for high,ls in ((o[i],[b for (p,q),b in a.items() if p==i]),
                        (d[i],[b for (p,q),b in a.items() if q==i])):
            cm(ls,3,True);cm(ls,3,guard=[high]);cm(ls,4,True,[-high])
        add([o[i],d[i]])
        add([-both[i],o[i]]);add([-both[i],d[i]]);add([-o[i],-d[i],both[i]])
    for i,row in enumerate(seed):
        for j in ids(row):
            add([z for (p,q),z in a.items() if (f[p],f[q])==(i,j)])
    add([o[u]]);add([d[v]]);add([a[u,v]])
    h={}; light={}; L={}; R={}
    for e,b in a.items():
        i,j=e
        z=h[e]=var();g=light[e]=var()
        for k in (b,o[i],d[j]):add([-z,k])
        add([z,-b,-o[i],-d[j]])
        for k in (b,-o[i],-d[j]):add([-g,k])
        add([g,-b,o[i],d[j]])
        l=L[e]=[var() for _ in f];rr=R[e]=[var() for _ in f];ss=[var() for _ in f]
        add([-z,l[i]]);add([-z,rr[j]])
        for k in range(n):
            add([-z,l[k],rr[k],ss[k]])
            add([-l[k],-rr[k]]);add([-l[k],-ss[k]]);add([-rr[k],-ss[k]])
            add([-l[k],z]);add([-rr[k],z]);add([-ss[k],z])
            if e==(u,v):
                add([l[k] if X>>k&1 else ss[k] if S>>k&1 else rr[k]])
        cm(ss,2)
        add([-z]+[l[k] for k in range(n) if k!=i and (i,k) in a])
        add([-z]+[rr[k] for k in range(n) if k!=j and (k,j) in a])
        for (p,q),ab in a.items():
            if (p,q)!=e:add([-ab,-l[p],-rr[q]])
    for eps,sh in ((0,R),(1,L)):
        for i in range(n):
            es=[e for e in a if e[eps]==i]
            for k in range(n):cm([sh[e][k] for e in es],1)
    profiles=[]
    for r in range(n+1):
        for p in range(n-r+1):
            q=n-r-p
            if min(p,q)<4+r:continue
            nc=max(ceil((n+r)/(n-6)),ceil((max(p,q)+r)/((n-5)//2)))
            hi=n+r-nc
            lo=max(p,q)+4*r+max(0,3-r)
            if lo<=hi:profiles.append((r,p,q,lo,hi))
    hh=unary(h.values(),max(P[4] for P in profiles))
    ll=unary(light.values(),max(P[4]-max(P[1],P[2])-4*P[0] for P in profiles))
    sels=[]
    for r,p,q,lo,hi in profiles:
        z=var();sels.append(z);add([-z,-hh[hi]])
        base=max(p,q)+4*r
        add([-z,-ll[hi-base]])
        # If at least j light arcs are present, there must be >=base+j heavy arcs.
        # Negative heavy-count literals below use the totalizer of absent heavy arcs.
    add(sels)
    for arr,j in ((both,0),(o,1),(d,2)):
        ks=[P[j] if j==0 else n-P[j] for P in profiles]
        plus=unary(arr,max(ks));minus=unary([-x for x in arr],n-min(ks))
        for z,k in zip(sels,ks):
            if k<len(plus):add([-z,-plus[k]])
            if n-k<len(minus):add([-z,-minus[n-k]])
    # Symmetry of labels within each fiber, except at the fixed plant endpoints.
    for i,j in combinations(range(n),2):
        if f[i]!=f[j] or i in (u,v) or j in (u,v):continue
        def sw(k):return j if k==i else i if k==j else k
        other=[o[sw(k)] for k in range(n)]+[d[sw(k)] for k in range(n)]+[
            a[sw(p),sw(q)] for p,q in a]
        pref=[]
        for b,c in zip(o+d+list(a.values()),other):
            if b==c:continue
            add(pref+[-b,c])
            nxt=var()
            add(pref+[b,c,nxt]);add(pref+[-b,-c,nxt])
            pref=[-nxt]
    for i,j in combinations(range(n),2):
        common=[k for k in range(n) if (i,k) in h and (j,k) in h]
        for x,y in combinations(common,2):add([-h[i,x],-h[i,y],-h[j,x],-h[j,y]])
    small=set()
    pairs=list(combinations(range(n),2))
    for mf in range(1,511):
        xx=sum(1<<i for i in range(n) if mf>>f[i]&1)
        yy=(1<<n)-1-xx
        cross=[(i,j,b) for (i,j),b in a.items() if xx>>i&1 and yy>>j&1]
        deg=sorted((sum(p==i or q==i for p,q,_ in cross) for i in range(n)),reverse=True)
        if len(cross)-sum(deg[:2])>8:continue
        for i,j in pairs:
            s=(1<<i)|(1<<j)
            if not xx&~s or not yy&~s:continue
            cl=tuple(b for p,q,b in cross if i!=p and i!=q and j!=p and j!=q)
            if len(cl)<=8:small.add(cl)
    F.extend(map(list,sorted(small)))
    return f,(u,v),X,S,a,h,L,R,profiles,sels,F,pool.top

def reach(A,i,s):
    seen=front=1<<i
    while front:
        z=0
        for j in ids(front):z|=A[j]
        front=z&~(seen|s);seen|=front
    return seen

def cuts(A,a):
    n=len(A);full=(1<<n)-1
    B=[sum(1<<i for i in range(n) if A[i]>>j&1) for j in range(n)]
    new=set();good=total=0
    for k in (0,1,2):
        for ds in combinations(range(n),k):
            s=sum(1<<i for i in ds);rem=full^s
            rt=(rem&-rem).bit_length()-1
            ok=True
            for flip,D in enumerate((A,B)):
                x=reach(D,rt,s);y=rem^x
                if not y:continue
                ok=False
                if flip:x,y=y,x
                new.add(tuple(b for (p,q),b in a.items() if x>>p&1 and y>>q&1))
            good+=ok;total+=1
    return good,total,new

for t in (2,3):
    st=monotonic()
    f,plant,X,S,a,h,L,R,profiles,sels,F,nvar=build(t)
    n=len(f);full=(1<<n)-1
    print("t",t,"n",n,"vars/clauses",nvar,len(F),"build",round(monotonic()-st,2),
          "profiles",profiles,flush=True)
    with Solver(name="g4",bootstrap_with=F) as s:
        def run(ass,sec):
            tm=Timer(sec,s.interrupt);s.clear_interrupt();tm.start()
            ncut=0
            try:
                while True:
                    res=s.solve_limited(assumptions=ass,expect_interrupt=True)
                    if res is not True:break
                    pos=set(s.get_model())
                    A=[sum(1<<j for (p,j),b in a.items() if p==i and b in pos) for i in range(n)]
                    good,total,new=cuts(A,a)
                    if not new:
                        B=[sum(1<<i for i in range(n) if A[i]>>j&1) for j in range(n)]
                        assert good==total and all(min(x.bit_count(),y.bit_count())>=3 and
                            max(x.bit_count(),y.bit_count())>3 for x,y in zip(A,B))
                        assert {(f[i],f[j]) for i in range(n) for j in ids(A[i]) if f[i]!=f[j]}=={
                            (i,j) for i in range(9) for j in ids(seed[i])}
                        W=[];H=[]
                        for i in range(n):
                            for j in ids(A[i]):
                                e=i,j
                                if A[i].bit_count()==3:
                                    x=1<<i;ss=A[i]^(1<<j)
                                elif B[j].bit_count()==3:
                                    ss=B[j]^(1<<i);x=full^(ss|(1<<j))
                                else:
                                    x=sum(1<<k for k in range(n) if L[e][k] in pos)
                                    y=sum(1<<k for k in range(n) if R[e][k] in pos)
                                    ss=full^(x|y);H.append(e)
                                y=full^(x|ss)
                                assert ss.bit_count()==2 and x>>i&1 and y>>j&1
                                assert [(p,q) for p in ids(x) for q in ids(A[p]&y)]==[e]
                                W.append((i,j,x,ss))
                        assert plant in H and (*plant,X,S) in W
                        print("CERTIFIED",t,"rows",A,"heavy",H,"checks",good,total,"W",W,flush=True)
                        break
                    for cl in new:s.add_clause(cl)
                    ncut+=len(new)
            finally:tm.cancel();tm.join()
            print("result",t,ass,res,"connectivity cuts",ncut,
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            return res
        # The tightest profile is a separate, exactly identifiable shard.
        idx=min(range(len(profiles)),key=lambda j:(profiles[j][4]-profiles[j][3],-profiles[j][0],
                                                   abs(profiles[j][1]-profiles[j][2])))
        print("first shard",profiles[idx],flush=True)
        first=run([sels[idx]],36)
        if first is False:s.add_clause([-sels[idx]])
        if first is not True:run([],78)
```
