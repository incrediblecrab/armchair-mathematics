```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Target the degree-six branch with no triangle-free red 12-set.
# Turn 16 leaves e(A)=58 or 59 at budget 90, only 58 at 89,
# and nothing at 88. Here A is the 18-element red neighbourhood.
# Its minimum blue degree is six. A red triangle of degree-six
# vertices has 18 blue incidences on 15 outsiders. Each of its three
# private classes has size <=4. Hence there are exactly 3 connectors,
# all double, one of each pair type, and all private classes have size 4.
# If there is no such triangle, two low red-adjacent vertices have
# either 0 or 1 common blue neighbour: their 4 or 5 common red
# neighbours form a blue clique, and they all have degree >=7.

cpp=r'''
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
using U=unsigned;
int n,rankloss,ord[20],answer[20];U nbr[20],before[20];
unsigned long long nodes,bound;bool stopped;
int pc(U x){return __builtin_popcount(x);}
bool dfs(int j,U used,U r1,U t3,U r3,int loss){
    if(++nodes>bound){stopped=true;return false;}
    if(j==n){copy(ord,ord+n,answer);return true;}
    U left=((1u<<n)-1)^used;
    for(U q=left;q;q&=q-1){
        U b=q&-q;int v=__builtin_ctz(b);
        if(before[v]&left)continue;
        U S=nbr[v]&used,newt=t3,newr=r3,new1=r1|S;
        bool t2=false,t4=false,c2=false,c4=false,hit=false;
        for(int k=j-1;k>=0;k--){
            U i=1u<<ord[k];if(!(S&i))continue;
            if(t4){hit=true;break;}
            bool a=r1&i,h=t3&i;
            c2|=a&&!t2;c4|=a&&h&&t2;
            if(a&&t2&&!h)newr|=i;
            if(t2)newt|=i;
            t2|=a;t4|=h;
        }
        if(hit)continue;
        int L=loss+(j>=2&&!c2)+(j>=4&&!c4);
        U rem=left^b;
        int miss=L;ord[j]=v;
        for(int k=0;k<=j;k++){
            int u=ord[k];U z=1u<<u;
            if(!(nbr[u]&rem)){
                miss+=(k<n-1 && !(new1&z));
                miss+=(k<n-3 && !(newr&z));
            }
        }
        if(miss<=rankloss && dfs(j+1,used|b,new1,newt,newr,L))return true;
        if(stopped)return false;
    }
    return false;
}
int main(int argc,char**argv){
    n=atoi(argv[1]);bound=strtoull(argv[2],0,10);int e=0;
    for(int i=0;i<n;i++){if(scanf("%x",nbr+i)!=1)return 2;e+=pc(nbr[i]);}
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)
        if(!((nbr[i]^nbr[j])&~((1u<<i)|(1u<<j))))before[i]|=1u<<j;
    rankloss=4*n-10-e/2;
    bool ok=dfs(0,0,0,0,0,0);
    printf("%s %llu",ok?"ORDER":stopped?"UNKNOWN":"EXHAUSTED",nodes);
    if(ok)for(int i=0;i<n;i++)printf(" %d",answer[i]);
    puts("");
}
'''
V=range(18);E=list(combinations(V,2))
def bits(s):
    while s:
        b=s&-s;s-=b;yield b.bit_length()-1
class F:
    def __init__(self):self.n=1;self.cs=[[1]];self.oc={};self.dc={}
    def new(self):self.n+=1;return self.n
    def add(self,*l):
        s=set(l)-{-1}
        if 1 in s or any(-i in s for i in s):return
        self.cs.append(sorted(s,key=abs))
    def OR(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-v in a for v in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        key=tuple(sorted(a))
        if key not in self.oc:
            h=self.oc[key]=self.new()
            self.cs.append([-h,*key]);self.cs.extend([h,-i] for i in key)
        return self.oc[key]
    def AND(self,*l):return -self.OR(*(-v for v in l))
    def ge(self,ls,k):
        ls=tuple(sorted(ls));k-=ls.count(1);ls=tuple(v for v in ls if abs(v)>1)
        if k<=0:return 1
        if k>len(ls):return -1
        if k==1:return self.OR(*ls)
        if k==len(ls):return self.AND(*ls)
        key=ls,k
        if key not in self.dc:
            self.dc[key]=self.OR(self.ge(ls[:-1],k),self.AND(ls[-1],self.ge(ls[:-1],k-1)))
        return self.dc[key]
    def cap(self,ls,k,g=1):
        a=list(ls);k-=a.count(1);a=[v for v in a if abs(v)>1]
        if g==-1 or k>=len(a):return
        if k<0:self.add(-g);return
        if not k:
            for v in a:self.add(-g,-v)
            return
        z=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,z.nv);self.cs.extend(c if g==1 else [-g,*c] for c in z.clauses)
    def atleast(self,ls,k,g=1):
        ls=list(ls);self.cap([-v for v in ls],len(ls)-k,g)
    def x(self,i,j):return self.X[min(i,j),max(i,j)]
    def clique(self,k,col):
        def go(q,can):
            if len(q)==k:
                self.add(*(col*self.X[p] for p in combinations(q,2)));return
            for z,a in enumerate(can):
                if len(q)+len(can)-z<k:break
                go(q+(a,),[b for b in can[z+1:] if col*self.x(a,b)!=1])
        go((),list(V))

def make(e,mode):
    f=F()
    if mode=='tri':
        r=3;ty=[0]*3+[1]*4+[2]*4+[4]*4+[3,5,6]
    else:
        z=int(mode);r=2
        ty=[0]*2+[0]*(4+z)+[1]*(6-z)+[2]*(6-z)+[3]*z
    assert len(ty)==18
    f.X={}
    for i,j in E:
        if i<r:f.X[i,j]=1 if ty[j]>>i&1 else -1
        elif (mode=='tri' and ty[i]==ty[j] and ty[i].bit_count()==1
              or mode!='tri' and ty[i]==ty[j]==0):f.X[i,j]=1
        else:f.X[i,j]=f.new()
    x=f.x;D=2*e-108
    fl=[];degs=[]
    for i in V:
        row=[x(i,j) for j in V if i!=j]
        f.atleast(row,6);f.cap(row,6+D)
        h=[f.ge(row,6+k) for k in range(1,D+1)]
        fl.append(h[0]);degs.append(h)
        if i<r:f.add(-h[0])
        if mode!='tri' and i>=2 and ty[i]==0:f.add(h[0])
    allflags=sum(degs,[])
    f.cap(allflags,D);f.atleast(allflags,D)
    if mode!='tri':f.atleast(fl,7) # the low-degree set is triangle-free, of size <=11
    f.clique(4,1);f.clique(6,-1)
    tris={}
    for q in combinations(V,3):
        h=f.AND(*(-x(i,j) for i,j in combinations(q,2)));tris[q]=h
        if mode!='tri':f.add(-h,*(fl[i] for i in q))
        if h==-1:continue
        lowtri=f.AND(h,*(-fl[i] for i in q))
        if lowtri==-1:continue
        for k in V:
            if k not in q:f.add(-lowtri,*(-x(i,k) for i in q))
    # For every red edge, all common red neighbours form a blue clique.
    # At any low-low red edge their common blue count is <=1. If this
    # pair extends a low red triangle, its common blue count is exactly 1.
    for i,j in E:
        if x(i,j)==1:continue
        rc=[f.AND(-x(i,k),-x(j,k)) for k in V if k not in (i,j)]
        f.cap(rc,5,-x(i,j))
        bc=[f.AND(x(i,k),x(j,k)) for k in V if k not in (i,j)]
        gate=f.AND(-x(i,j),-fl[i],-fl[j])
        f.cap(bc,1,gate)
        if mode=='tri':
            g=f.OR(*(f.AND(h,-fl[k]) for k,h in
                     ((k,tris[tuple(sorted((i,j,k)))]) for k in V if k not in (i,j))))
            f.add(-gate,-g,f.OR(*bc))
    # Exact edge intervals from the column enumeration, expressed by
    # counting red triangles containing a vertex of known blue degree.
    bounds={11:(29,34),10:(20,30),9:(16,26),8:(12,22),7:(9,18),6:(6,14)}
    for i in V:
        L=[h for q,h in tris.items() if i in q]
        for n,(lo,up) in bounds.items():
            d=17-n
            above=degs[i][d-6] if d-6<len(degs[i]) else -1
            atleast=degs[i][d-7] if 7<=d<=6+D else (1 if d==6 else -1)
            g=f.AND(atleast,-above)
            f.atleast(L,n*(n-1)//2-up,g);f.cap(L,n*(n-1)//2-lo,g)
    for i in range(r,17):
        j=i+1
        if ty[i]!=ty[j]:continue
        eq=1
        for k in V:
            if k in (i,j):continue
            a,b=x(i,k),x(j,k)
            if a==b:continue
            f.add(-eq,-a,b)
            eq=f.AND(eq,-f.AND(a,-b),-f.AND(-a,b))
    return f

def rup(cs,proof,stop):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        steps=0
        for line in list(proof or [])+['0']:
            if line.startswith('d'):continue
            if steps%512==0 and monotonic()>stop:return None
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-v for v in c])
            if ok:return None
            steps+=1
            if not c:return steps
            ck.add_clause(c)

def inspect(B,exe,f,stats,deadline):
    # First detect a red-triangle-free 12-set (excluded in this branch).
    redtri=[sum(1<<i for i in q) for q in combinations(V,3)
            if not any(B[i]>>j&1 for i,j in combinations(q,2))]
    def find(S,z):
        for h in redtri:
            if h&S==h:
                if not z:return None
                for i in bits(h):
                    v=find(S^(1<<i),z-1)
                    if v is not None:return v
                return None
        return S
    s=find((1<<18)-1,6)
    if s is not None:
        Q=list(bits(s))[:12]
        # All existing blue edges of this 12-set must not persist.
        stats['triangle-free 12-set']+=1
        return [-f.x(i,j) for i,j in combinations(Q,2) if B[i]>>j&1]
    sub=sorted({tuple(j for j in V if j!=i and not B[i]>>j&1) for i in V},
               key=lambda q:(-len(q),q))
    for Q in sub+[tuple(V)]:
        n=len(Q)
        if n<6:continue
        L=[sum(1<<j for j in range(n) if B[i]>>Q[j]&1) for i in Q]
        if monotonic()>deadline:return None
        a=subprocess.check_output([str(exe),str(n),'3500000'],
             input=' '.join(format(v,'x') for v in L),text=True).split()
        stats['order nodes']+=int(a[1])
        if a[0]=='EXHAUSTED':
            stats[f'unorderable {n}']+=1
            return [-f.x(i,j) for i,j in combinations(Q,2) if B[i]>>j&1]
        if n==18 and a[0]=='ORDER':
            q=[Q[int(v)] for v in a[2:]]
            B2={(i,j) for i,j in E if B[q[i]]>>q[j]&1}
            hits=sum(all(p in B2 for p in ((a,k),(b,k),(b,h),(c,h),(c,d)))
                     for a,b,c,d,h,k in combinations(V,6))
            assert hits==0 and not any(all(p not in B2 for p in combinations(z,2))
                                       for z in combinations(V,4))
            print("local ordered 18-vertex witness only: red mask",
                  hex(sum(1<<i for i,p in enumerate(E) if p not in B2)),
                  "blue edges",len(B2),"red K4 and blue AP6 hits 0,0",flush=True)
            return 'witness'
    return None

with TemporaryDirectory() as d:
    p=Path(d)/'order.cpp';exe=Path(d)/'order';p.write_text(cpp)
    subprocess.run(['c++','-O3','-std=c++17',str(p),'-o',str(exe)],check=True)
    end=monotonic()+272
    jobs=[(59,'tri'),(59,'0'),(59,'1'),(58,'tri'),(58,'0'),(58,'1')]
    for j,(e,mode) in enumerate(jobs):
        f=make(e,mode);stats=Counter();status='UNKNOWN';steps=0
        stop=monotonic()+max(0,end-monotonic())/(len(jobs)-j)
        while monotonic()<stop:
            with Solver(name='g4',bootstrap_with=f.cs,with_proof=True) as s:
                ans=None
                while ans is None and monotonic()<stop:
                    s.conf_budget(1800);ans=s.solve_limited()
                if ans is None:break
                if not ans:
                    steps=rup(f.cs,s.get_proof(),end)
                    status='RUP checked' if steps else 'unchecked'
                    break
                m=set(s.get_model())
                B=[sum(1<<k for k in V if k!=i and f.x(i,k) in m) for i in V]
                assert min(map(int.bit_count,B))==6 and sum(map(int.bit_count,B))==2*e
            cut=inspect(B,exe,f,stats,stop)
            if cut=='witness':status='local witness';break
            if cut is None:break
            f.add(*cut)
        print("degree-six outer root, no T12; e(A)",e,"low anchor",mode,
              status,"RUP",steps,dict(stats),flush=True)
```
