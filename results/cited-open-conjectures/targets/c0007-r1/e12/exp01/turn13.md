```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes, shutil, subprocess
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Finish the low-double-edge part of the only s=26 profile with no
# compulsory 12-set. The accounting variables below represent the EXACT
# slack, including multiple nonincident blue edges in the same block.
start=monotonic()
V=range(25)
D=range(20,25)
ends=[(0,2),(0,3),(1,2),(1,3),(2,3)]
dp=list(combinations(range(5),2))
P=IDPool()
F=10**8
X={}
free=[]
for i,j in combinations(V,2):
    if j<20:
        if i//5==j//5: x=F
        elif i%5==4 or j%5==4: x=-F
        else: x=P.id((i,j))
    elif i<20 and i%5==4:
        x=F if i//5 in ends[j-20] else -F
    else: x=P.id((i,j))
    X[i,j]=X[j,i]=x
    if abs(x)!=F and i<20: free.append(x)

C=[]
def clause(ls):
    c=set(ls)
    if F in c or any(-x in c for x in c):return
    c.discard(-F)
    C.append(sorted(c))
def bound(ls,k):
    fixed=ls.count(F)
    vs=[x for x in ls if abs(x)!=F]
    k-=fixed
    if k>len(vs):C.append([])
    elif k>0:C.extend(CardEnc.atleast(vs,bound=k,vpool=P,encoding=EncType.seqcounter).clauses)

for t in combinations(V,5):
    clause([X[i,j] for i,j in combinations(t,2)])
# A complete blue K6 is separated below as well. These short clauses
# include all K6 confined to a block and the five double vertices.
for g in range(4):
    for t in combinations(list(range(5*g,5*g+5))+list(D),6):
        clause([-X[i,j] for i,j in combinations(t,2)])

for i in V:
    lb=(4+sum(i//5 in e for e in ends)) if i<20 else 6
    bound([X[i,j] for j in V if i!=j],max(6,lb))

# Simultaneously valid lex leaders: first the D incidence matrix, then
# the six cross-block matrices in lex block-pair order, row-major.
for g in range(4):
    cols=list(D)+[u for u in range(20) if u//5!=g and u%5!=4]
    for i in range(5*g,5*g+3):
        prefix=F
        for j in cols:
            x,y=X[i,j],X[i+1,j]
            clause([-prefix,-x,y])
            nex=P.id()
            clause([-prefix,-x,-y,nex])
            clause([-prefix,x,y,nex])
            prefix=nex

cost=[]
for z,(g,h) in enumerate(ends,20):
    th=[]
    for group in (g,h):
        red=[-X[5*group+i,z] for i in range(4)]
        clause(red)  # otherwise z makes a blue K6 with this block
        out=[]
        for k in (2,3,4):
            t=P.id()
            for S in combinations(red,k):clause([-v for v in S]+[t])
            for S in combinations(red,5-k):clause(list(S)+[-t])
            out.append(t)
        th.append(out)
    for x in th[0]:
        for y in th[1]:
            v=P.id()
            C.extend([[-x,-y,v],[-v,x],[-v,y]])
            cost.append(v)
    for i in range(20):
        if i%5!=4 and i//5 not in (g,h):cost.append(X[i,z])
for g,h in combinations(range(4),2):
    z=20+ends.index((g,h)) if (g,h) in ends else None
    for i in range(5*g,5*g+4):
        for j in range(5*h,5*h+4):
            y=X[i,j]
            if z is None:cost.append(y);continue
            u,v=X[i,z],X[j,z]
            t=P.id()
            # Forced blue rectangle iff both incidences are red.
            # t charges a blue edge outside that rectangle.
            C.extend([[u,v,y],[-y,-u,t],[-y,-v,t],[-t,y],[-t,u,v]])
            cost.append(t)
base=len(C)
def card(k):
    return CardEnc.atmost(cost,bound=k,vpool=P,encoding=EncType.seqcounter).clauses

cpp=r'''
#include <algorithm>
#include <cassert>
using namespace std;
using U=unsigned;
const U ALL=(1u<<25)-1;
U G[25],pre[25],shared[25],tw[25];int ord[25],slack,nodes;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
bool dfs(int n,U used,U rows1,U rows3,U blocked,int di,int dout,U near,U elig){
    if(++nodes>400000)return false;
    if(n==25)return true;
    U opts=ALL^used;
    while(opts&&nodes<=400000){
        int v=ct(opts);U vv=bit(v);opts&=~(vv|tw[v]);
        U fut=ALL^(used|vv),N=G[v]&used,r2=N&rows1,nbk=blocked,early=N;
        if(early){int i=0;while(!(early&bit(ord[i])))++i;early^=bit(ord[i]);}
        if(early&blocked)continue;
        int loss=di+(n>=2&&!r2);if(loss>slack)continue;
        if(r2){
            int t=n-1;while(!(r2&bit(ord[t])))--t;
            nbk|=N&pre[ord[t]];r2^=bit(ord[t]);
        }
        U last=r2&rows3;
        if(last&&((last&(last-1))||(N&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);if(loss>slack)continue;
        U share=G[v]&near;
        int ol=dout+(n>=1&&!N)+(n>=1&&n<=23&&!(share&fut));
        if(ol>slack)continue;
        U s=0;for(U q=early;q;q&=q-1){int x=ct(q);if(shared[x]&fut)s|=bit(x);}
        ol+=(n>=2&&n<=23&&!s);if(ol>slack)continue;
        if(s){int i=0;while(!(s&bit(ord[i])))++i;s^=bit(ord[i]);}
        if(s&rows1)continue;
        ol+=pc(elig&N&~(rows1|s))+(n>=2&&n<=22&&!(G[v]&fut));
        if(ol>slack)continue;
        U u=used|vv,x1=rows1|N,x3=rows3|r2;
        ord[n]=v;pre[v]=used;shared[v]=share;int dead=0;
        for(U q=u&~x3;q;q&=q-1){
            int x=ct(q),rank=pc(pre[x]),need=(rank<24&&!(x1&bit(x)))+(rank<22);
            int raw=pc(G[x]&fut),over=pc(shared[x]&fut);
            dead+=max(0,need-raw);
            if(n>=3)dead+=max(0,min(need,raw)-over);
            if(dead+loss>slack)break;
        }
        if(dead+loss>slack)continue;
        if(dfs(n+1,u,x1,x3,nbk,loss,ol,near|G[v],elig|((n>=2&&n<=22)?vv:0)))return true;
    }
    return false;
}
extern "C" int order25(U *A,int E,int*out){
    copy(A,A+25,G);slack=90-E;nodes=0;
    for(int i=0;i<25;++i){tw[i]=0;for(int j=i+1;j<25;++j)
        if(!((G[i]^G[j])&~(bit(i)|bit(j))))tw[i]|=bit(j);}
    bool ok=dfs(0,0,0,0,0,0,0,0,0);
    if(ok){copy(ord,ord+25,out);return 1;}
    return nodes>400000?-1:0;
}
'''
def cliques(A,k):
    def rec(m,seq,k):
        if not k:
            yield seq
            return
        while m.bit_count()>=k:
            l=m&-m;m^=l;v=l.bit_length()-1
            yield from rec(m&A[v],seq+(v,),k-1)
    return rec((1<<25)-1,(),k)
def orbit(m):
    images=set()
    for a in range(2):
        for c in range(2):
            f=(a,1-a,2+c,3-c)
            z=[ends.index(tuple(sorted((f[i],f[j])))) for i,j in ends]
            images.add(sum(1<<dp.index(tuple(sorted((z[i],z[j])))) for t,(i,j) in enumerate(dp) if m>>t&1))
    return images
with TemporaryDirectory(prefix="anchor_low_d_") as tmp:
    p=Path(tmp)
    (p/"o.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-shared","-fPIC","o.cpp","-o","o.so"],cwd=p,check=True)
    order=ctypes.CDLL(str(p/"o.so")).order25
    uints=ctypes.c_uint*25
    ints=ctypes.c_int*25
    order.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.c_int,ctypes.POINTER(ctypes.c_int)]
    print("base clauses",base,"slack bits",len(cost),"model projection bits",len(free),flush=True)
    for ne in (0,1,2,3):
        masks=[m for m in range(1024) if m.bit_count()==ne and m==min(orbit(m))]
        st=Counter()
        unresolved=[]
        # Single search covers BOTH budgets; any lower-budget graph must
        # be explicitly accounted for rather than called a counterexample.
        with Solver(name="cadical195",bootstrap_with=C+card(5-ne)) as sat:
            for m in masks:
                if monotonic()-start>258:
                    unresolved.append((m,"not started"))
                    continue
                pin=[X[20+i,20+j]*(1 if m>>k&1 else -1) for k,(i,j) in enumerate(dp)]
                badorder=False
                while monotonic()-start<=258:
                    sat.conf_budget(18000)
                    ans=sat.solve_limited(assumptions=pin)
                    if ans is None:
                        unresolved.append((m,"SAT unknown"));break
                    if not ans:
                        if badorder:unresolved.append((m,"order unknown"))
                        else:st["exhausted orbits"]+=1
                        break
                    positive={x for x in sat.get_model() if x>0}
                    A=[0]*25
                    for i,j in combinations(V,2):
                        if X[i,j]==F or X[i,j] in positive:
                            A[i]|=1<<j;A[j]|=1<<i
                    E=sum(a.bit_count() for a in A)//2
                    assert E==85+ne+sum(x in positive for x in cost) and E<=90
                    blue6=list(cliques(A,6))
                    if blue6:
                        for t in blue6:
                            sat.add_clause([-X[i,j] for i,j in combinations(t,2) if X[i,j]!=F])
                        st["separated blue K6 models"]+=1
                        continue
                    assert not list(cliques([((1<<25)-1)^a^(1<<i) for i,a in enumerate(A)],5))
                    if E>=89:
                        out=ints()
                        ans=order(uints(*A),E,out)
                        if ans==1:
                            o=list(out)
                            rc=sum(all(not(A[i]>>j&1) for i,j in combinations(t,2)) for t in combinations(o,5))
                            ap=sum(all(A[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                                   for a,b,c,d,e,f in combinations(o,6))
                            assert not rc and not ap
                            print("VERIFIED",E,rc,ap,"ordered blue rows",*[hex(sum(((A[i]>>j)&1)<<k for k,j in enumerate(o))) for i in o])
                            raise SystemExit
                        st[E,"no order" if ans==0 else "order UNKNOWN"]+=1
                        badorder|=ans<0
                    else:st[E,"below budgets"]+=1
                    sat.add_clause([-v for v in pin]+[-x if x in positive else x for x in free])
                else:unresolved.append((m,"time limit"))
        print("double edges",ne,"orbits",len(masks),"results",dict(st),"unresolved",unresolved,
              "elapsed",round(monotonic()-start,1),flush=True)
```
