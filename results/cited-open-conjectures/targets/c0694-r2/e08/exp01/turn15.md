```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from math import factorial as fac, prod
from fractions import Fraction
from hashlib import sha256
from time import monotonic
import sympy as sp
from pysat.solvers import Solver

# At an intermediate marker split, identify coordinates only under a
# subgroup preserving BOTH the parent vector and the child's pin totals.
# Drop fixed-marker rows implied by the four-row and the other fiber rows.
I=bytes(range(16)); T=list(combinations(I,2))
P=list(permutations(range(4))); W=[(0,)+s for s in permutations((1,2,3))]
def parts(n,lo=1):
    if not n:yield ()
    for k in range(lo,n+1):
        for s in parts(n-k,k):yield (k,)+s
def cen(s):return prod(k**a*fac(a) for k,a in Counter(s).items())
def rep(s):
    a=bytearray(I);j=0
    for k in s:
        for i in range(j,j+k-1):a[i]=i+1
        a[j+k-1]=j;j+=k
    return bytes(a)
@lru_cache(None)
def shape(g):
    seen=set();ds=[]
    for i in I:
        if i in seen:continue
        j=i;d=0
        while j not in seen:seen.add(j);j=g[j];d+=1
        ds.append(d)
    return tuple(sorted(ds))
def sw(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i];return bytes(a)
even=[s for s in parts(16) if len(s)%2==0];mat=[];rhs=[]
for s in parts(16):
    if not len(s)%2:continue
    g=rep(s);c=Counter(shape(sw(g,i,j)) for i,j in T)
    mat.append([c[t] for t in even]);rhs.append(1)
for ds,count in [((4,4),343980),((7,),68640),((2,)*8,1365),((3,3),7280),((5,),0),
                 ((),1),((3,),0),((2,2),0)]:
    s=(1,)*(16-sum(ds))+ds
    mat.append([int(t==s) for t in even]);rhs.append(sp.Rational(count*cen(s),fac(16)))
v,=sp.linsolve((sp.Matrix(mat),sp.Matrix(rhs)))
f={s:Fraction(int(vv.p),int(vv.q)) for s,vv in zip(even,v)}
def canon(g,m):
    a=bytearray(I);seen=(1<<m)-1;k=m
    for i in range(m):
        j,v=i,g[i]
        while v>=m:
            seen|=1<<v;a[j]=k;j,k,v=k,k+1,g[v]
        a[j]=v
    ds=[]
    for i in range(m,16):
        if seen>>i&1 or g[i]==i:continue
        j,d=i,0
        while not (seen>>j&1):
            seen|=1<<j;j,d=g[j],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1):a[j]=j+1
        a[k+d-1]=k;k+=d
    return bytes(a)
@lru_cache(None)
def sz(g,m):
    seen=set();ds=[]
    for i in I:
        if i in seen:continue
        j,d,b=i,0,False
        while j not in seen:seen.add(j);b|=j<m;j,d=g[j],d+1
        if not b:ds.append(d)
    return fac(16-m)//cen(ds)
def gaps(k,m):
    if m==1:yield (k,)
    else:
        for d in range(k+1):
            for r in gaps(k-d,m-1):yield (d,)+r
def odd5(cap):
    sig=[[],[]]
    for s in permutations(range(5)):
        sig[sum(i>j for i,j in combinations(s,2))&1].append(s)
    for k in range(12):
        for r in range(k+1):
            for ds in parts(k-r,2):
                v=fac(11)//(fac(11-k)*cen(ds))
                if v>cap:continue
                for gs in gaps(r,5):
                    for s in sig[(1-k+len(ds))&1]:
                        a=bytearray(I);j=5
                        for i,d in enumerate(gs):
                            x=i
                            for _ in range(d):a[x]=j;x,j=j,j+1
                            a[x]=s[i]
                        for d in ds:
                            for l in range(j,j+d-1):a[l]=l+1
                            a[j+d-1]=j;j+=d
                        yield bytes(a)
@lru_cache(None)
def fiber(o):
    r=Counter()
    for p in range(4,16):
        a=bytearray(o);a[4],a[p]=a[p],a[4]
        a=bytes(p if j==4 else 4 if j==p else j for j in a)
        r[canon(a,5)]+=1
    return r
@lru_cache(None)
def nb(q):
    c=Counter(canon(sw(q,i,j),5) for i,j in T);r={}
    for b,a in c.items():
        w,t=divmod(sz(q,5)*a,sz(b,5));assert not t
        r[b]=w
    return r
def cyc(*ww):
    a=bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]):a[i]=j
    return bytes(a)
pin={canon(cyc(w,(4,5)),4):i for i,w in enumerate(W)}
def action(b,p):
    pp=bytes(p)+I[4:];a=bytearray(I)
    for i,j in enumerate(b):a[pp[i]]=pp[j]
    return canon(a,5)
def run(cap):
    Q=sorted(odd5(cap));qs=set(Q)
    O=sorted({canon(b,4) for q in Q for b in nb(q)})
    V=sorted(b for o in O for b in fiber(o));ix={b:j for j,b in enumerate(V)}
    def integer(q):
        assert q.denominator==1
        return int(q)
    X={o:integer(f[shape(o)]*sz(o,4)) for o in O}
    parent=[canon(b,4) for b in V]
    root=[fiber(o)[b]*X[o] for b,o in zip(V,parent)]
    cov=[([(ix[b],a) for b,a in nb(q).items()],sz(q,5)) for q in Q]
    part=[([(ix[b],1) for b in fiber(o)],X[o]) for o in O]
    rows=[row for q,row in zip(Q,cov) if q[4]!=4 or not set(fiber(canon(q,4)))<=qs]+part
    U=[min(sz(b,5),X[o]) for b,o in zip(V,parent)]
    forced={j:tuple(int((p//2==pin[o])==(b[4]!=4)) for p in range(12))
            for j,(b,o) in enumerate(zip(V,parent)) if o in pin}
    sym=[[ix[action(b,p)] for b in V] for p in P]
    def check(y,n):return all(sum(y[j]*a for j,a in r)==n*d for r,d in cov+part)
    assert check(root,12)
    start=monotonic()
    def split(S,L,y,w,mode):
        R=tuple(p for p in S if p not in L)
        want={j:sum(z[p] for p in L) for j,z in forced.items()}
        group=[s for s,p in zip(sym,P)
               if (mode==4 or mode==3 and p[0]==0 or mode==1 and p==P[0])
               and all(want[s[j]]==v for j,v in want.items())
               and all(y[s[j]]==v for j,v in enumerate(y))]
        key=[min(s[j] for s in group) for j in range(len(V))]
        K=sorted(set(key));lo={};hi={};bits={};top=1;cs=[[1]]
        for k in K:
            t=y[k];v=t*len(L)
            l=max(0,t-len(R)*U[k],v//len(S)-w)
            h=min(t,len(L)*U[k],(v+len(S)-1)//len(S)+w)
            if k in want:l=h=want[k]
            assert l<=h
            lo[k]=l;hi[k]=h
            z=list(range(top+1,top+1+h-l));bits[k]=z;top+=len(z)
            cs.extend([u,-v] for u,v in zip(z,z[1:]))
        eq=set()
        for row,d in rows:
            goal=d*len(L);r=Counter()
            for j,a in row:
                k=key[j];goal-=a*lo[k]
                if bits[k]:r[k]+=a
            z=(tuple(sorted(r.items())),goal)
            if z in eq:continue
            eq.add(z)
            terms=sorted(((a,t) for k,a in r.items() for t in bits[k]),reverse=True)
            tot=sum(a for a,t in terms)
            if goal<0 or goal>tot:return None,len(group),"interval"
            if goal>tot//2:goal=tot-goal;terms=[(a,-t) for a,t in terms]
            tail=[0]*(len(terms)+1)
            for i in reversed(range(len(terms))):tail[i]=tail[i+1]+terms[i][0]
            @lru_cache(None)
            def node(i,d):
                nonlocal top
                if d<0 or d>tail[i]:return -1
                if i==len(terms):return 1
                a,t=terms[i];z=node(i+1,d);u=node(i+1,d-a)
                if z==u:return z
                top+=1;v=top
                if z!=1:cs.append([-v,t]+([] if z==-1 else [z]))
                if u!=1:cs.append([-v,-t]+([] if u==-1 else [u]))
                return v
            rt=node(0,goal);node.cache_clear()
            if rt==-1:return None,len(group),"subset"
            if rt!=1:cs.append([rt])
        with Solver(name="cadical195",bootstrap_with=cs) as sat:
            sat.conf_budget(3000 if len(group)<=2 else 12000)
            ok=sat.solve_limited()
            if ok is not True:return None,len(group),"UNSAT" if ok is False else "budget"
            m={t for t in sat.get_model() if t>0}
        a=[lo[k]+sum(t in m for t in bits[k]) for k in key];b=[v-u for v,u in zip(y,a)]
        assert check(a,len(L)) and check(b,len(R))
        return (a,b),len(group),f"SAT/{top}"
    ans={}
    def rec(S,y):
        if len(S)==1:ans[S[0]]=y;return True
        L=S[:len(S)//2];R=S[len(L):]
        for mode,w in [(4,0),(4,1),(4,2),(3,1),(3,2),(1,1)]:
            if monotonic()-start>190:return False
            ts=monotonic();z,gr,msg=split(S,L,y,w,mode)
            print("markers",S,"left",L,"group",gr,"radius",w,msg,round(monotonic()-ts,2),flush=True)
            if z is not None:return rec(L,z[0]) and rec(R,z[1])
        return False
    order=(0,2,4,6,8,10,1,3,5,7,9,11)
    done=rec(order,root)
    if not done:
        print("partial split only; completed leaves",sorted(ans),flush=True);return False
    assert [sum(t) for t in zip(*(ans[p] for p in range(12)))]==root
    for p,y in ans.items():
        assert check(y,1) and all(0<=v<=u for v,u in zip(y,U))
        assert all(y[j]==s[p] for j,s in forced.items())
    raw=b''.join(b+b''.join(ans[p][j].to_bytes(4,'big') for p in range(12)) for j,b in enumerate(V))
    print("EXACT full four-marker lift + bounded cap",cap,"odd fifth rows",len(Q),
          "parents",len(O),"suborbits",len(V),"SHA",sha256(raw).hexdigest(),flush=True)
    return True
run(110)
```
