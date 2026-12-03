```python
from itertools import combinations
from math import ceil
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

seed=(164,305,168,338,329,196,148,38,11)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def build(t):
    f=[i for i in range(9) for _ in range(1 if i in (0,6) else t)]
    n=len(f); full=(1<<n)-1; u=f.index(1);v=f.index(5)
    X=sum(1<<i for i,x in enumerate(f) if x in (1,3,4,8))
    S=(1<<f.index(0))|(1<<f.index(6))
    pool=IDPool();V=pool.id;F=[];add=F.append
    a={(i,j):V() for i in range(n) for j in range(n)
       if i!=j and (f[i]==f[j] or seed[f[i]]>>f[j]&1)
       and ((f[i],f[j])!=(1,5) or (i,j)==(u,v))}
    def thresholds(xs,k=None):
        xs=list(xs)
        if not xs or len(xs)==1:return xs
        if k is None:k=len(xs)
        mid=len(xs)//2
        A=thresholds(xs[:mid],k);B=thresholds(xs[mid:],k)
        C=[V() for _ in range(min(k,len(A)+len(B)))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if 0<i+j<=len(C):
                    add(([-A[i-1]] if i else [])+([-B[j-1]] if j else [])+[C[i+j-1]])
                if i+j<len(C):
                    add(([A[i]] if i<len(A) else [])+([B[j]] if j<len(B) else [])+[-C[i+j]])
        return C
    def atleast(T,i,gate=[]):
        if i>0:add(gate+([T[i-1]] if i<=len(T) else []))
    def atmost(T,i,gate=[]):
        if i<0:add(gate)
        elif i<len(T):add(gate+[-T[i]])
    def equiv_and(xs):
        z=V()
        for b in xs:add([-z,b])
        add([z]+[-b for b in xs])
        return z
    out=[[b for (p,q),b in a.items() if p==i] for i in range(n)]
    inc=[[b for (p,q),b in a.items() if q==i] for i in range(n)]
    DO=[thresholds(ls) for ls in out];DI=[thresholds(ls) for ls in inc]
    o=[xs[3] for xs in DO];d=[xs[3] for xs in DI]
    for i in range(n):
        add([DO[i][2]]);add([DI[i][2]]);add([o[i],d[i]])
    both=[equiv_and([x,y]) for x,y in zip(o,d)]
    for i,row in enumerate(seed):
        for j in bits(row):
            add([z for (p,q),z in a.items() if (f[p],f[q])==(i,j)])
    add([o[u]]);add([d[v]])
    h={};light={};L={};R={}
    for e,b in a.items():
        i,j=e
        z=h[e]=equiv_and([b,o[i],d[j]])
        light[e]=equiv_and([b,-o[i],-d[j]])
        l=L[e]=[V() for _ in f];y=R[e]=[V() for _ in f];s=[V() for _ in f]
        add([-z,l[i]]);add([-z,y[j]])
        for k in range(n):
            add([-z,l[k],y[k],s[k]])
            for b0,b1 in combinations((l[k],y[k],s[k]),2):add([-b0,-b1])
            for b0 in (l[k],y[k],s[k]):add([-b0,z])
            if e==(u,v):add([l[k] if X>>k&1 else s[k] if S>>k&1 else y[k]])
        ts=thresholds(s,3);atleast(ts,2,[-z]);atmost(ts,2)
        for (p,q),b0 in a.items():
            if (p,q)==e:continue
            if p==i:add([-b0,-y[q]])
            elif q==j:add([-b0,-l[p]])
            else:add([-b0,-l[p],-y[q]])
        # A heavy endpoint of degree >=4 needs another neighbor on its own shore.
        for side,nb in [(l,[k for k in range(n) if k!=j and (i,k) in a]),
                        (y,[k for k in range(n) if k!=i and (k,j) in a])]:
            add([-z]+[side[k] for k in nb])
    for eps,sh in ((0,R),(1,L)):
        for i in range(n):
            es=[e for e in a if e[eps]==i]
            for k in range(n):
                xs=[sh[e][k] for e in es]
                for b,c in combinations(xs,2):add([-b,-c])
    for i,j in combinations(range(n),2):
        common=[k for k in range(n) if (i,k) in h and (j,k) in h]
        for x,y in combinations(common,2):add([-h[i,x],-h[i,y],-h[j,x],-h[j,y]])
    profiles=[]
    for r in range(n+1):
        for p in range(n-r+1):
            q=n-r-p
            if min(p,q)<4+r:continue
            nc=max(ceil((n+r)/(n-6)),ceil((max(p,q)+r)/((n-5)//2)))
            hi=n+r-nc
            lo=max(p,q)+4*r+max(0,3-r)
            if lo<=hi:profiles.append((r,p,q,lo,hi))
    H=thresholds(h.values(),max(P[4] for P in profiles)+1)
    E=thresholds(light.values(),max(P[4]-4*P[0]-max(P[1:3]) for P in profiles)+1)
    O=thresholds(o);D=thresholds(d);BR=thresholds(both)
    EO=thresholds([b for ls in DO for b in ls[4:]],max(P[4]-4*P[0]-P[2] for P in profiles)+1)
    EI=thresholds([b for ls in DI for b in ls[4:]],max(P[4]-4*P[0]-P[1] for P in profiles)+1)
    sels=[]
    for r,p,q,lo,hi in profiles:
        z=V();sels.append(z);base=4*r+max(p,q);emin=max(0,3-r)
        for ts,k in [(O,n-p),(D,n-q),(BR,r)]:
            atleast(ts,k,[-z]);atmost(ts,k,[-z])
        atleast(H,lo,[-z]);atmost(H,hi,[-z])
        atleast(E,emin,[-z]);atmost(E,hi-base,[-z])
        for ell in range(emin,hi-base+1):
            g=[-z]+([-E[ell-1]] if ell else [])
            atleast(H,base+ell,g)
            atmost(EO,hi-4*r-q-ell,g);atmost(EI,hi-4*r-p-ell,g)
        if hi-base==emin:
            for i in range(n):
                for eps in (0,1):
                    for b,c in combinations([b for e,b in light.items() if e[eps]==i],2):
                        add([-z,-b,-c])
    add(sels)
    # Share quotient-level constraints that apply in every completion.
    for mf in range(1,511):
        xx=sum(1<<i for i in range(n) if mf>>f[i]&1); yy=full^xx
        cross=[(i,j,b) for (i,j),b in a.items() if xx>>i&1 and yy>>j&1]
        deg=sorted((sum(p==i or q==i for p,q,_ in cross) for i in range(n)),reverse=True)
        if len(cross)-sum(deg[:2])>9:continue
        cuts=set()
        for i,j in combinations(range(n),2):
            s=(1<<i)|(1<<j)
            if xx&~s and yy&~s:
                cl=tuple(b for p,q,b in cross if i not in (p,q) and j not in (p,q))
                if len(cl)<=9:cuts.add(cl)
        F.extend(map(list,sorted(cuts)))
    mixed=[]
    for g in range(9):
        I=[i for i in range(n) if f[i]==g]
        if len(I)==1:continue
        dif=[]
        for i,j in combinations(I,2):
            for b,c in ((o[i],o[j]),(d[i],d[j])):
                dif.extend([equiv_and([b,-c]),equiv_and([-b,c])])
            if i in (u,v) or j in (u,v):continue
            def sw(k):return j if k==i else i if k==j else k
            other=[o[sw(k)] for k in range(n)]+[d[sw(k)] for k in range(n)]+[
                a[sw(p),sw(q)] for p,q in a]
            pref=[]
            for b,c in zip(o+d+list(a.values()),other):
                if b==c:continue
                add(pref+[-b,c])
                nxt=V();add(pref+[b,c,nxt]);add(pref+[-b,-c,nxt]);pref=[-nxt]
        mixed.append(-equiv_and([-b for b in dif]))
    M=thresholds(mixed)
    return locals()

def check(J,sol):
    n=J['n'];a=J['a'];f=J['f'];full=(1<<n)-1
    pos=set(sol.get_model())
    A=[sum(1<<j for (p,j),b in a.items() if p==i and b in pos) for i in range(n)]
    B=[sum(1<<i for i in range(n) if A[i]>>j&1) for j in range(n)]
    new=set();good=total=0
    for k in (0,1,2):
        for ds in combinations(range(n),k):
            s=sum(1<<i for i in ds);rem=full^s
            rt=rem&-rem;ok=True
            for flip,G in enumerate((A,B)):
                x=pending=rt
                while pending:
                    b0=0
                    for i in bits(pending):b0|=G[i]
                    pending=b0&~(x|s);x|=pending
                y=rem^x
                if y:
                    ok=False
                    if flip:x,y=y,x
                    new.add(tuple(b for (p,q),b in a.items() if x>>p&1 and y>>q&1))
            good+=ok;total+=1
    if new:
        for cl in new:sol.add_clause(cl)
        return False
    assert good==total and all(min(x.bit_count(),y.bit_count())>=3 and
                               max(x.bit_count(),y.bit_count())>=4 for x,y in zip(A,B))
    assert {(f[i],f[j]) for i in range(n) for j in bits(A[i]) if f[i]!=f[j]}=={
        (i,j) for i in range(9) for j in bits(seed[i])}
    W=[];H=[]
    for i,row in enumerate(A):
        for j in bits(row):
            e=i,j
            if row.bit_count()==3:x=1<<i;s=row^(1<<j)
            elif B[j].bit_count()==3:s=B[j]^(1<<i);x=full^(s|(1<<j))
            else:
                x=sum(1<<k for k in range(n) if J['L'][e][k] in pos)
                y=sum(1<<k for k in range(n) if J['R'][e][k] in pos)
                s=full^(x|y);H.append(e)
            y=full^(x|s)
            assert x>>i&1 and y>>j&1 and s.bit_count()==2 and not x&s
            assert [(p,q) for p in bits(x) for q in bits(A[p]&y)]==[e]
            W.append((i,j,x,s))
    plant=J['u'],J['v']
    assert plant in H and (*plant,J['X'],J['S']) in W
    print("CERTIFIED",A,H,W,(good,total),flush=True)
    return True

J=build(3);F=J['F'];M=J['M']
print("t=3 clauses",len(F),"vars",J['pool'].top,"mixed counts use all seven expanded fibers",flush=True)
with Solver(name='cadical195',bootstrap_with=F) as s:
    def run(ass,seconds):
        stop=monotonic()+seconds
        while monotonic()<stop:
            s.conf_budget(1800)
            r=s.solve_limited(assumptions=ass)
            if r is False:return False
            if r is True and check(J,s):return True
        return None
    done=False
    for j,sec in [(0,15),(1,25),(2,35),(3,45)]:
        st=monotonic();r=run([-M[j]],sec)
        print("at most",j,"mixed fibers:",r,"seconds",round(monotonic()-st,2),
              "conflicts",s.accum_stats()['conflicts'],flush=True)
        if r is False:s.add_clause([M[j]])
        else:
            done=r is True
            break
    if not done:
        st=monotonic();r=run([],125)
        print("unrestricted within t=3:",r,"seconds",round(monotonic()-st,2),
              "conflicts",s.accum_stats()['conflicts'],flush=True)
```
