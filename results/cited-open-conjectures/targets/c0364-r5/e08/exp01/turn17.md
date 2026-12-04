```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess, sysconfig
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Project each local SAT instance before solving it. In particular a move
# forbidden at the least hive eliminates every move with larger deficits.
# Test the whole orbit list, rather than retrying the global incremental CNF.
start=monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
inter=[vi[p] for p in V if min(p)>0 and sum(p)<8]
D=[]
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        z=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(p in vi for p in z):
            r=np.zeros(45,np.int32);r[[vi[p] for p in z]]=[-1,1,1,-1];D.append(r)
D=np.array(D)
E=np.zeros((3,8,45),dtype=np.int32)
for f,side in enumerate([[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]):
    for j in range(8):
        E[f,j,vi[side[j+1]]]=1;E[f,j,vi[side[j]]]=-1
pairs=defaultdict(list)
for i,j in combinations(range(84),2):pairs[(D[i]+D[j]).tobytes()].append((i,j))
balances=[(a,b,c,d) for g in pairs.values() for (a,b),(c,d) in combinations(g,2)]
gaps=[(7*f+j,a,b) for f in range(3) for j in range(7) for k in [6-j if f==2 else j]
      for a,b in pairs[(E[f,k]-E[f,k+1]).tobytes()]]
def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)):return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells];right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells);used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells):return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):continue
            used[z]+=1;w[k]=z;ans+=dfs(k+1,lim-ans);used[z]-=1
            if ans==lim:break
        return ans
    return dfs(0,2)
subs=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int32)
ES=subs@E
horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p);items.append(item);by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v)==1:
                    horn.append((i,j,k))
                    if i!=j:horn.append((j,i,k))
assert len(set(horn))==len(horn)==8499
hc=[]
for i,j,k in sorted(horn):
    row=ES[0,i]+ES[1,j]-ES[2,k]
    z=linprog(np.zeros(84),A_eq=D.T,b_eq=row,bounds=(0,None),method="highs")
    assert z.success
    v=np.rint(z.x).astype(np.int32)
    assert v.min()>=0 and np.array_equal(v@D,row)
    hc.append([int(x) for x in np.flatnonzero(v)])

cpp=r'''
#include <Python.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
struct B{
    U l=0,h=0;
    void put(int i){if(i<64)l|=1ULL<<i;else h|=1ULL<<(i-64);}
    bool has(int i)const{return i<64?(l>>i&1):(h>>(i-64)&1);}
    bool sub(B b)const{return !(l&~b.l)&&!(h&~b.h);}
    int size()const{return __builtin_popcountll(l)+__builtin_popcountll(h);}
};
struct M{B a,b;int key,cost;bool down;};
bool sub(const M&x,const M&y){return x.a.sub(y.a)&&x.b.sub(y.b);}
int D[84][21];vector<array<int,4>>bal;vector<array<int,3>>gap;vector<B>horn;
extern "C" void init(const char*path){
    ifstream in(path);for(auto&r:D)for(int &x:r)in>>x;
    int n;in>>n;bal.resize(n);for(auto&r:bal)for(int &x:r)in>>x;
    in>>n;gap.resize(n);for(auto&r:gap)for(int &x:r)in>>x;
    horn.resize(8499);for(auto&r:horn){in>>n;for(int j=0,k;j<n;j++){in>>k;r.put(k);}}
    assert(in.good());
}
extern "C" PyObject* build(int mask,int level,int cost,int sparsity,int maxhorn){
    vector<vector<int>>cls;
    bool zz[84]{};for(auto [i,a,b]:gap)if(!(mask>>i&1))zz[a]=zz[b]=1;
    for(;;){int n=count(zz,zz+84,true);
        for(auto [a,b,c,d]:bal){
            if(zz[a]&&zz[b])zz[c]=zz[d]=1;
            if(zz[c]&&zz[d])zz[a]=zz[b]=1;
        }if(count(zz,zz+84,true)==n)break;
    }
    B zero;for(int i=0;i<84;i++)if(zz[i])zero.put(i);
    auto clause=[&](vector<int> c){
        vector<int> z;for(int v:c){
            if(abs(v)<=84*level && zz[(abs(v)-1)%84]){if(v<0)return;continue;}
            if(find(z.begin(),z.end(),-v)!=z.end())return;
            if(find(z.begin(),z.end(),v)==z.end())z.push_back(v);
        }cls.push_back(move(z));
    };
    for(auto [i,a,b]:gap)if(mask>>i&1)clause({a+1,b+1});
    for(int i=0;i<84;i++)if(!zz[i]&&level==2)clause({-85-i,1+i});
    for(auto arr:bal)for(int flip:{0,1}){
        auto [a,b,c,d]=arr;if(flip){swap(a,c);swap(b,d);}
        for(int i=0;i<=level;i++)for(int j=0;j<=level;j++)
          for(int k=max(1,i+j+1-level);k<=min(i+j,level);k++){
            vector<int> cs;
            if(i)cs.push_back(-(84*(i-1)+a+1));if(j)cs.push_back(-(84*(j-1)+b+1));
            cs.push_back(84*(k-1)+c+1);cs.push_back(84*(i+j-k)+d+1);clause(cs);
          }
    }
    vector<B> hh;
    for(B h:horn){h.l&=~zero.l;h.h&=~zero.h;if(h.size()<=maxhorn)hh.push_back(h);}
    sort(hh.begin(),hh.end(),[](B a,B b){return array<U,3>{U(a.size()),a.l,a.h}<array<U,3>{U(b.size()),b.l,b.h};});
    vector<B>hhmin;
    for(B h:hh){
        bool redundant=false;for(B g:hhmin)if(g.sub(h)){redundant=true;break;}
        if(redundant)continue;hhmin.push_back(h);vector<int>v;
        for(int i=0;i<84;i++)if(h.has(i))v.push_back(i+1);cls.push_back(v);
    }

    // Fraction-free RREF on the forced-zero rows. Multiplying each
    // kernel vector to integrality is safe even if it gives a sublattice.
    using R=array<long long,21>;vector<R>A;
    for(int i=0;i<84;i++)if(zz[i]){R r;copy(D[i],D[i]+21,r.begin());A.push_back(r);}
    vector<int> piv,free;int rank=0;
    for(int j=0;j<21;j++){
        int p=rank;while(p<(int)A.size()&&!A[p][j])p++;
        if(p==(int)A.size()){free.push_back(j);continue;}
        swap(A[p],A[rank]);piv.push_back(j);
        for(int k=0;k<(int)A.size();k++)if(k!=rank&&A[k][j]){
            auto a=A[rank][j],b=A[k][j],g=gcd(a,b);a/=g;b/=g;
            long long gg=0;for(int c=0;c<21;c++){A[k][c]=a*A[k][c]-b*A[rank][c];gg=gcd(gg,A[k][c]);}
            if(gg>1)for(auto& x:A[k])x/=gg;
        }rank++;
    }
    int dim=free.size();vector<array<int,84>>Q(dim);
    for(int z=0;z<dim;z++){
        long long den=1;int f=free[z];
        for(int k=0;k<rank;k++)den=lcm(den,abs(A[k][piv[k]])/gcd(A[k][f],A[k][piv[k]]));
        R v{};v[f]=den;for(int k=0;k<rank;k++)v[piv[k]]=-den*A[k][f]/A[k][piv[k]];
        for(int i=0;i<84;i++){Q[z][i]=inner_product(v.begin(),v.end(),D[i],0LL);assert(!zz[i]||Q[z][i]==0);}
    }
    vector<M> ms;
    // Lex order of FREE coordinates is a valid order on this fiber;
    // positivity of the column denominators preserves its first sign.
    array<int,84> q{};
    auto dfs=[&](auto&&self,int s,int cnt,int sign,int key)->void{
        if(cnt){
            M m{};m.down=sign<0;m.key=key;
            for(int i=0;i<84;i++)if(q[i]<0){
                if(q[i]<-level)return_scan: {if(q[i]<-level)goto children;}
                m.cost-=q[i];if(m.cost>cost)goto children;
                m.a.put(i);if(q[i]<-1)m.b.put(i);
            }
            assert(m.cost);ms.push_back(m);
        }
        children:if(cnt==sparsity)return;
        for(int z=s;z<dim;z++){
            for(int j=0;j<84;j++)q[j]+=Q[z][j];
            self(self,z+1,cnt+1,cnt?sign:1,key*32+2*z+1);
            for(int j=0;j<84;j++)q[j]-=2*Q[z][j];
            self(self,z+1,cnt+1,cnt?sign:-1,key*32+2*z+2);
            for(int j=0;j<84;j++)q[j]+=Q[z][j];
        }
    };
    dfs(dfs,0,0,0,0);
    sort(ms.begin(),ms.end(),[](const M&x,const M&y){
        if(x.down!=y.down)return x.down>y.down;
        if(x.cost!=y.cost)return x.cost<y.cost;
        if(x.a.l!=y.a.l)return x.a.l<y.a.l;if(x.a.h!=y.a.h)return x.a.h<y.a.h;
        if(x.b.l!=y.b.l)return x.b.l<y.b.l;return x.b.h<y.b.h;
    });
    vector<M>down,up;int nv=84*level,pa=0,pb=0;
    for(const M&m:ms){
        bool skip=false;for(const M&g:down)if(sub(g,m)){skip=true;break;}
        if(skip)continue;
        if(!m.down){int n=0;for(const M&g:up)if(sub(g,m)&&++n==3){skip=true;break;}if(skip)continue;}
        vector<int> c;
        for(int j=0;j<84;j++)if(m.a.has(j))c.push_back(-(1+j+(m.b.has(j)?84:0)));
        if(m.down){down.push_back(m);cls.push_back(move(c));continue;}
        up.push_back(m);int v=++nv,a=++nv,b=++nv;
        c.push_back(v);cls.push_back(move(c));cls.push_back({-v,a});
        if(pa){cls.push_back({-pa,a});cls.push_back({-pb,b});cls.push_back({-v,-pa,b});cls.push_back({-v,-pb});}
        pa=a;pb=b;
    }
    PyObject*res=PyList_New(cls.size());
    for(size_t i=0;i<cls.size();i++){const auto&c=cls[i];auto*p=PyList_New(c.size());
        for(size_t j=0;j<c.size();j++)PyList_SET_ITEM(p,j,PyLong_FromLong(c[j]));
        PyList_SET_ITEM(res,i,p);
    }return res;
}
'''.replace('if(q[i]<-level)return_scan: {if(q[i]<-level)goto children;}','if(q[i]<-level)goto children;').replace("key*32+2*z+1","0").replace("key*32+2*z+2","0")

def loss(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(q,q[1:]))
L=list(map(loss,range(128)));R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
      and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
assert len(reps)==7885
with TemporaryDirectory(prefix="s9local_") as name:
    wd=Path(name);(wd/"local.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC","-std=c++17","-I"+sysconfig.get_paths()["include"],
                    "local.cpp","-o","local.so"],cwd=wd,check=True)
    data=[" ".join(map(str,D[:,inter].ravel())),str(len(balances))]+["%d %d %d %d"%x for x in balances]
    data += [str(len(gaps))]+["%d %d %d"%x for x in gaps]+[" ".join(map(str,[len(h),*h])) for h in hc]
    (wd/"data").write_text("\n".join(data)+"\n")
    lib=ct.PyDLL(str(wd/"local.so"));lib.init.argtypes=[ct.c_char_p];lib.init.restype=None
    lib.init(str(wd/"data").encode());lib.build.argtypes=[ct.c_int]*5;lib.build.restype=ct.py_object
    # Feed the smaller, projected CNF to a fresh solver. A proof stream is
    # retained and hashed for each UNSAT result; SAT is only a relaxation.
    covered=set();replay=sha256();firstproof=None
    order=sorted(range(len(reps)),key=lambda i:(i*7919)%len(reps))
    for lev,cost,sp,hh,budget,engine in [(1,9,3,7,2500,"g4"),(2,13,5,12,8000,"g4")]:
        st=Counter();ncls=[];tsolve=0;tb=0
        for ii in order:
            if monotonic()-start>258:break
            if ii in covered:continue
            a,b,c=reps[ii];m=a|(b<<7)|(c<<14)
            tt=monotonic()
            cl=lib.build(m,lev,cost,sp,hh)
            tb+=monotonic()-tt;ncls.append(len(cl));tt=monotonic()
            with Solver(name=engine,bootstrap_with=cl,with_proof=True) as so:
                so.conf_budget(budget);v=so.solve_limited()
                if v is False:
                    covered.add(ii)
                    pr=so.get_proof() or []
                    dig=sha256(("\n".join(pr)+"\n").encode()).hexdigest()
                    replay.update(f"{ii}:{lev}:{dig}\n".encode())
                    if firstproof is None:firstproof=(reps[ii],len(cl),len(pr),dig)
            tsolve+=monotonic()-tt
            st[str(v)]+=1
            if len(ncls) in (20,500,2500):
                print("level",lev,"attempts",len(ncls),dict(st),"build/solve seconds",round(tb,2),round(tsolve,2),
                      "median clauses",int(np.median(ncls)),flush=True)
        print("level",lev,"attempted",len(ncls),dict(st),"total certified",len(covered),"first proof",firstproof,
              "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>258 or len(covered)==len(reps):break
    print("uncertified by gap count",sorted(Counter(sum(x.bit_count() for x in t) for i,t in enumerate(reps) if i not in covered).items()),
          "first unresolved", [t for i,t in enumerate(reps) if i not in covered][:15],
          "ordered DRUP digest stream SHA256",replay.hexdigest(),
          "certified-index SHA256",sha256(repr(sorted(covered)).encode()).hexdigest())
```
