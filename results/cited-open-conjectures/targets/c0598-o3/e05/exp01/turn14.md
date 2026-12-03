```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Seek shorter, independent last-branch certificates. No prior P5
# lemma, state caps, forced trace, or restriction on the edges between
# winning private classes is used in this test. Each allowed extra
# trace is pinned separately, with completely unrestricted multiplicity.
E=list(C(range(4),2)); O=[tuple(i for i in range(4) if i!=d) for d in range(4)]
es={'P4':[(0,1),(1,2),(2,3)],'paw':[(0,1),(1,2),(0,2),(0,3)],
    'diamond':E[:-1],'K4':E,'claw':[(0,1),(0,2),(0,3)],
    'C4':[(0,1),(1,2),(2,3),(3,0)]}
def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def ext(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
names={code(graph(4,ee),p):name for name,ee in es.items() for p in permutations(range(4))}
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool);P6=set()
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
    P6.add(code(a,range(6)))
@lru_cache(maxsize=2400)
def pr(b,q):
    x=np.arange(1<<b,dtype=np.int32)
    return sum(((x>>v)&1)<<i for i,v in enumerate(q))
@lru_cache(None)
def cops(b):
    cs=list(CR(range(b),3));return cs,{c:i for i,c in enumerate(cs)}
def envelope(a,old=None):
    b=len(a);T=np.arange(1<<b,dtype=np.int32);ok=T&15!=0
    if old is not None:
        ok&=np.isin(T&((1<<(b-1))-1),old)
        qs=(q+(b-1,) for q in C(range(b-1),4))
    else:qs=C(range(b),5)
    for q in qs:
        h=code(a,q)
        if F[h].any():ok&=~F[h,pr(b,q)]
    T=T[ok];n=len(T);ff=(1<<n)-1
    mat=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        h=code(a,q)
        if F2[:,h].any():
            u=pr(b,q)[T]
            mat &= ~np.packbits(F2[:,h][:,:,u],axis=2,bitorder='little')[:,u,:]
    rows=[[int.from_bytes(r.tobytes(),'little')&ff for r in mat[e]] for e in range(2)]
    B=[m|1<<i|pack((T>>i)&1)<<b for i,m in enumerate(a)]
    B += [int(t)|1<<(b+j)|rows[1][j]<<b for j,t in enumerate(T)]
    return T,B,rows
def masks(name):
    g=graph(4,es[name])
    aut=[p for p in permutations(range(4)) if code(g,p)==code(g,range(4))]
    for h in range(64):
        sat=graph(4,[e for j,e in enumerate(E) if h>>j&1])
        if min(code(sat,p) for p in aut)!=h:continue
        a=graph(8,es[name]+[(j,4+j) for j in range(4)]
                +[(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
        if all(code(a,q) not in P6 for q in C(range(8),6)):
            yield h,a,tuple(zip(O,range(4,8)))

def run(name,h,a,req,excluded,deadline):
    b0=len(a);T0,B0,pair=envelope(a);n=len(T0);low=(1<<b0)-1
    ixT={int(t):j for j,t in enumerate(T0)}
    sat=Solver(name="g4");seen=set();groups={};notes={};nextvar=n
    def add(lits,src,desc):
        nonlocal nextvar
        q=tuple(sorted(set(lits)))
        if any(-l in q for l in q) or q in seen:return
        seen.add(q)
        if src not in groups:nextvar+=1;groups[src]=nextvar
        sat.add_clause([-groups[src]]+list(q))
        notes.setdefault(src,[]).append((q,desc))
    for j in range(n):
        co=pair[0][j]|pair[1][j]
        for k in range(j+1,n):
            if not co>>k&1:add([-1-j,-1-k],('incompat',),None)
    def analyze(ap,T,B,j):
        b=len(ap);fp=(1<<b)-1;full=(1<<(b+len(T)))-1;cs,ix=cops(b)
        tr=[ixT[int(t)&low]+1 for t in T];precond=[] if j<0 else [-1-j]
        branch='root' if j<0 else hex(int(T0[j]))
        def group(tag):return branch,tag
        def need(m,tag,desc):
            if not m&fp:add(precond+[tr[v] for v in bits(m>>b)],group(tag),desc)
        for q in C(range(b),4):
            kind=names.get(code(ap,q))
            if kind in excluded:
                m=full
                for v in q:m&=~B[v]
                need(m,'not '+kind,q)
        L=[full&~(B[i]|B[jj]|B[k]) for i,jj,k in cs]
        step=[tuple(bits(m|1<<i)) for i,m in enumerate(ap)]
        M=[tuple({ix[tuple(sorted(t))] for t in product(*(step[i] for i in c))}) for c in cs]
        while True:
            if not all(L) or any(not L[ix[c]]>>r&1 for c,r in req):
                add(precond,group("game dead"),None);return
            d={}
            for m in set(L):
                y=0
                for v in bits(m):y|=B[v]
                d[m]=y
            P=[d[m] for m in L];N=L.copy()
            for i,ds in enumerate(M):
                y=L[i]
                for k in ds:
                    y&=P[k]
                    if not y:break
                N[i]=y
            if N==L:break
            L=N
        for c,m in zip(cs,L):need(m,'opening',c)
        for c,r in req:
            for k in M[ix[c]]:need(L[k]&B[r],'reply',(c,r,cs[k]))
    analyze(a,T0,B0,-1);done=0
    for j,t in enumerate(T0):
        gg=list(groups.values())
        if not sat.solve(assumptions=gg) or time.monotonic()>deadline:break
        if not sat.solve(assumptions=gg+[j+1]):continue
        aa=ext(a,int(t));T,B,_=envelope(aa,T0)
        analyze(aa,T,B,j);done+=1
    gg=list(groups.values());out=sat.solve(assumptions=gg)
    if not out:
        core=sat.get_core()
        for v in core.copy():
            cc=[w for w in core if w!=v]
            if not sat.solve(assumptions=cc):core=cc
        short=[k for k,v in groups.items() if v in core]
        print(name,h,'UNSAT',n,'types',done,'child games; necessary group core',short,flush=True)
        if name=='C4' and h==63:
            # Remove individual clauses as well, reporting a short
            # structural-game obstruction if one exists.
            ss=Solver(name='g4');reverse={};vv=n
            for src in short:
                for q,desc in notes[src]:
                    vv+=1;ss.add_clause([-vv]+list(q));reverse[vv]=(src,q,desc)
            assert not ss.solve(assumptions=list(reverse))
            cc=ss.get_core()
            for z in cc.copy():
                cc2=[w for w in cc if w!=z]
                if not ss.solve(assumptions=cc2):cc=cc2
            print('  minimal clause core:',[(reverse[z][0],reverse[z][2],
                  [('-' if v<0 else '+')+hex(int(T0[abs(v)-1])) for v in reverse[z][1]]) for z in cc],flush=True)
            ss.delete()
    else:print(name,h,'unresolved',n,'types',done,'child games',flush=True)
    sat.delete()
    return not out

start=time.monotonic()
excluded={'P4','paw','diamond','K4'}
qa=graph(11,es['claw']+[(0,4)]+[(i,3+2*i+j) for i in (1,2,3) for j in (0,1)]
         +[(4,i) for i in range(5,11)]+
         [(3+2*i+x,3+2*j+1-x) for i,j in C((1,2,3),2) for x in (0,1)])
qr=((O[0],4),)+tuple((O[i],3+2*i+j) for i in (1,2,3) for j in (0,1))
run('claw','split-bit template',qa,qr,excluded,start+28)
# These scans also include patterns already excluded by earlier tests.
for name in ('claw','C4'):
    if name=='C4':excluded.add('claw')
    jobs=list(masks(name))
    jobs.sort(key=lambda t:(t[0]!=63,t[0]))
    ans=[]
    stop=start+(115 if name=='claw' else 275)
    for k,(h,a,r) in enumerate(jobs):
        now=time.monotonic()
        if now>=stop:break
        ans.append((h,run(name,h,a,r,excluded,now+(stop-now)/(len(jobs)-k))))
    print(name,'raw surviving canonical masks',[h for h,z in ans if not z],
          'tested',len(ans),'of',len(jobs),flush=True)
```
