```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess, sysconfig
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Unbounded 12- and 13-gap cases. If two distinct increasing moves
# have deficits contained in those of a third, the third deficit profile
# is forbidden outright in a fiber of size <=3. Compile these and cheap
# three-move unions before introducing any cardinality variables.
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
    if any(x>y for x,y in zip(a,v)): return 0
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
    hc.append(list(map(int,np.flatnonzero(v))))

cpp=r'''
#include <Python.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z=long long;using U=uint64_t;using R=array<Z,45>;
int D[84][45]{},iv[21];vector<array<int,4>>bal;vector<array<int,3>>gap;
vector<vector<int>>horn;
extern "C" void init(const char*path){
    ifstream in(path);for(auto&r:D)for(auto&x:r)in>>x;for(auto&x:iv)in>>x;
    int n;in>>n;bal.resize(n);for(auto&r:bal)for(auto&x:r)in>>x;
    in>>n;gap.resize(n);for(auto&r:gap)for(auto&x:r)in>>x;
    horn.resize(8499);for(auto&r:horn){in>>n;r.resize(n);for(auto&x:r)in>>x;}
    assert(in.good());
}
vector<R>kernel(const vector<R>&orig,int n){
    auto A=orig;int rank=0;vector<int>free,piv;
    for(int j=0;j<n;j++){
        int p=rank;while(p<(int)A.size()&&!A[p][j])p++;
        if(p==(int)A.size()){free.push_back(j);continue;}
        swap(A[p],A[rank]);piv.push_back(j);
        for(int k=0;k<(int)A.size();k++)if(k!=rank&&A[k][j]){
            Z a=A[rank][j],b=A[k][j],g=gcd(a,b);a/=g;b/=g;Z h=0;
            for(int i=0;i<n;i++){
                __int128 z=(__int128)a*A[k][i]-(__int128)b*A[rank][i];
                assert(z<1000000000000LL&&z>-1000000000000LL);A[k][i]=(Z)z;h=gcd(h,(Z)z);
            }if(h>1)for(auto &u:A[k])u/=h;
        }rank++;
    }
    vector<R>K;
    for(int f:free){
        R v{};Z den=1;for(int k=0;k<rank;k++)den=lcm(den,abs(A[k][piv[k]])/gcd(A[k][f],A[k][piv[k]]));
        v[f]=den;for(int k=0;k<rank;k++)v[piv[k]]=-den*A[k][f]/A[k][piv[k]];
        for(auto&r:orig)assert(inner_product(r.begin(),r.end(),v.begin(),0LL)==0);
        K.push_back(v);
    }return K;
}
struct Bits{
    array<U,4>a{};
    bool sub(const Bits&b)const{return !(a[0]&~b.a[0])&&!(a[1]&~b.a[1])&&!(a[2]&~b.a[2])&&!(a[3]&~b.a[3]);}
    void put(int j,int k=1){a[(k-1)*2+j/64]|=1ULL<<(j%64);}
    bool has(int j,int k=1)const{return (a[(k-1)*2+j/64]>>(j%64))&1;}
    int size()const{int s=0;for(U u:a)s+=__builtin_popcountll(u);return s;}
};
Bits join(Bits a,Bits b){for(int i=0;i<4;i++)a.a[i]|=b.a[i];return a;}
bool cmp(const Bits&a,const Bits&b){int x=a.size(),y=b.size();return x!=y?x<y:a.a<b.a;}
extern "C" PyObject *build(int mask,int order,int cost){
    bool zero[84]{};for(auto [i,a,b]:gap)if(!(mask>>i&1))zero[a]=zero[b]=1;
    for(;;){int n=count(zero,zero+84,true);for(auto [a,b,c,d]:bal){
        if(zero[a]&&zero[b])zero[c]=zero[d]=1;
        if(zero[c]&&zero[d])zero[a]=zero[b]=1;
    }if(count(zero,zero+84,true)==n)break;}
    vector<R> af,ai;
    for(int i=0;i<84;i++)if(zero[i]){
        R r{},s{};copy(D[i],D[i]+45,r.begin());for(int j=0;j<21;j++)s[j]=D[i][iv[j]];
        af.push_back(r);ai.push_back(s);
    }
    auto F=kernel(af,45),B=kernel(ai,21);
    map<R,int> id{{R{},0}};vector<R>P(1);vector<int>which;int proj[84];
    for(int i=0;i<84;i++){
        R r{};for(int j=0;j<(int)F.size();j++)r[j]=inner_product(F[j].begin(),F[j].end(),D[i],0LL);
        auto it=id.find(r);if(it==id.end()){id[r]=P.size();P.push_back(r);which.push_back(i);}
        proj[i]=id[r];
    }
    int n=which.size(),d=B.size();assert(n<=84&&d<=11);
    if(order&1)reverse(B.begin(),B.end());
    if(order&2)for(auto&r:B)for(auto&x:r)x=-x;
    vector<vector<int>>cl;
    vector<Bits>hh,keep;
    for(auto&h:horn){Bits b;for(int i:h)if(proj[i])b.put(proj[i]-1);hh.push_back(b);}
    for(auto [i,a,b]:gap)if(mask>>i&1){Bits h;for(int z:{a,b})if(proj[z])h.put(proj[z]-1);hh.push_back(h);}
    sort(hh.begin(),hh.end(),cmp);hh.erase(unique(hh.begin(),hh.end(),[](auto&a,auto&b){return a.a==b.a;}),hh.end());
    for(Bits h:hh){
        bool skip=false;for(auto&b:keep)if(b.sub(h)){skip=true;break;}if(skip)continue;
        keep.push_back(h);vector<int>c;for(int j=0;j<n;j++)if(h.has(j))c.push_back(j+1);cl.push_back(move(c));
    }
    map<R,vector<pair<int,int>>>sums;
    for(int a=0;a<=n;a++)for(int b=a;b<=n;b++){
        R s=P[a];for(int j=0;j<45;j++)s[j]+=P[b][j];sums[s].push_back({a,b});}
    set<vector<int>>cs;
    for(auto&[s,g]:sums)for(int z=1;z<(int)g.size();z++)for(int flip:{0,1}){
        auto [a,b]=g[z-1+flip];auto [c,e]=g[z-flip];
        for(int i=0;i<=(a?2:0);i++)for(int j=0;j<=(b?2:0);j++)
            for(int k=max(1,i+j-1);k<=min(i+j,2);k++){
                vector<int>v;if(i)v.push_back(-(a+(i-1)*n));if(j)v.push_back(-(b+(j-1)*n));
                if(c)v.push_back(c+(k-1)*n);if(e)v.push_back(e+(i+j-k)*n);
                sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
                bool taut=false;for(int u:v)if(binary_search(v.begin(),v.end(),-u))taut=true;
                if(!taut)cs.insert(v);
            }
    }
    cl.insert(cl.end(),cs.begin(),cs.end());
    for(int j=1;j<=n;j++)cl.push_back({-j-n,j});
    vector<array<int,84>> T(d);
    for(int s=0;s<d;s++){
        int q[85]{};for(int i=0;i<84;i++){
            int v=0;for(int j=0;j<21;j++)v+=B[s][j]*D[i][iv[j]];
            if(proj[i]&&i==which[proj[i]-1])T[s][proj[i]-1]=v;
            if(!proj[i])assert(v==0);else assert(v==T[s][proj[i]-1]);
        }
    }
    vector<Bits>neg,pos;array<int,84> q{};
    auto dfs=[&](auto&&self,int s,int sign)->void{
        if(s<d){
            self(self,s+1,sign);
            for(int j=0;j<n;j++)q[j]+=T[s][j];self(self,s+1,sign?sign:1);
            for(int j=0;j<n;j++)q[j]-=2*T[s][j];self(self,s+1,sign?sign:-1);
            for(int j=0;j<n;j++)q[j]+=T[s][j];return;
        }
        if(!sign)return;
        for(int scale=1;scale<=(sign<0?1:2);scale++){
            int total=0;Bits b;
            for(int j=0;j<n;j++)if(q[j]<0){
                int v=-scale*q[j];if(v>2||(total+=v)>cost)return;
                b.put(j);if(v==2)b.put(j,2);
            }
            assert(total>0);(sign<0?neg:pos).push_back(b);
        }
    };dfs(dfs,0,0);
    sort(neg.begin(),neg.end(),cmp);sort(pos.begin(),pos.end(),cmp);
    vector<Bits>forbid,up;
    auto blocked=[&](const Bits&b){for(auto&a:forbid)if(a.sub(b))return true;return false;};
    for(auto b:neg)if(!blocked(b))forbid.push_back(b);
    for(auto b:pos)if(!blocked(b)){
        int k=0;for(auto&a:up)if(a.sub(b)&&++k>=2)break;
        if(k>=2)forbid.push_back(b);else up.push_back(b);
    }
    int first=min(20,(int)up.size());
    vector<Bits>unions;
    for(int i=0;i<first;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
        Bits b=join(join(up[i],up[j]),up[k]);if(b.size()<=16)unions.push_back(b);
    }
    sort(unions.begin(),unions.end(),cmp);
    for(auto &b:unions)if(!blocked(b))forbid.push_back(b);
    auto def=[&](Bits b){
        vector<int>c;for(int j=0;j<n;j++)if(b.has(j))c.push_back(-(j+1+(b.has(j,2)?n:0)));return c;};
    for(Bits b:forbid)cl.push_back(def(b));
    int nv=2*n,pa=0,pb=0;
    for(auto&u:up)if(!blocked(u)){
        auto c=def(u);int v=++nv,a=++nv,b=++nv;
        c.push_back(v);cl.push_back(move(c));cl.push_back({-v,a});
        if(pa){cl.push_back({-pa,a});cl.push_back({-pb,b});cl.push_back({-v,-pa,b});cl.push_back({-v,-pb});}
        pa=a;pb=b;
    }
    PyObject*out=PyList_New(cl.size());for(size_t i=0;i<cl.size();i++){
        auto &c=cl[i];PyObject*p=PyList_New(c.size());
        for(size_t j=0;j<c.size();j++)PyList_SET_ITEM(p,j,PyLong_FromLong(c[j]));PyList_SET_ITEM(out,i,p);
    }return out;
}
'''
def blocks(m):
    q=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return tuple(sorted(y-x for x,y in zip(q,q[1:]) if y-x>1))
B=list(map(blocks,range(128)));L=[sum(j*(j-1)//2 for j in b) for b in B]
R=[int(f"{m:07b}"[::-1],2) for m in range(128)]
groups=defaultdict(list)
for t in combinations_with_replacement(range(128),3):
    ng=sum(m.bit_count() for m in t)
    if ng in (12,13) and sum(L[m] for m in t)==12 and t<=tuple(sorted(R[m] for m in t)):
        groups[ng,tuple(sorted(B[m] for m in t))].append(t)
assert sum(map(len,groups.values()))==7680

def rup(cnf,proof):
    with Solver(name="m22",bootstrap_with=cnf) as s:
        for line in proof:
            if line.startswith("d"):continue
            row=list(map(int,line.split()));assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:return False
            if not c:return True
            s.add_clause(c)
        return not s.propagate()[0]

with TemporaryDirectory(prefix="s9least_") as name:
    wd=Path(name);(wd/"least.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC","-std=c++17","-I"+sysconfig.get_paths()["include"],
                    "least.cpp","-o","least.so"],cwd=wd,check=True)
    data=[" ".join(map(str,D.ravel()))," ".join(map(str,inter)),str(len(balances))]+["%d %d %d %d"%x for x in balances]
    data += [str(len(gaps))]+["%d %d %d"%x for x in gaps]+[" ".join(map(str,[len(h),*h])) for h in hc]
    (wd/"data").write_text("\n".join(data)+"\n")
    lib=ct.PyDLL(str(wd/"least.so"));lib.init.argtypes=[ct.c_char_p];lib.init.restype=None;lib.init(str(wd/"data").encode())
    lib.build.argtypes=[ct.c_int]*3;lib.build.restype=ct.py_object
    # Finish the smallest block-multiplicity classes first. Use a second
    # lex order only if the first fails, with a different least anchor.
    print("class counts",dict(Counter(k[0] for k in groups)),"start seconds",round(monotonic()-start,1),flush=True)
    done=set();attempted=0;unresolved=[];record=sha256();completed=[];stats=Counter()
    for label,ts in sorted(groups.items(),key=lambda x:(len(x[1]),x[0])):
        verified=0
        for t in ts:
            if monotonic()-start>258:break
            attempted+=1;m=t[0]|(t[1]<<7)|(t[2]<<14)
            for order,cost,bud in [(0,22,6500),(3,34,21000)]:
                cnf=lib.build(m,order,cost)
                with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as so:
                    so.conf_budget(bud);v=so.solve_limited()
                    if v is not False:
                        stats[str(v)]+=1;continue
                    pr=so.get_proof() or []
                if not rup(cnf,pr):
                    stats["unverified"]+=1;continue
                digest=sha256(("\n".join(pr)+"\n").encode()).hexdigest()
                record.update(f"{t}:{order}:{len(cnf)}:{digest}\n".encode())
                verified+=1;done.add(t);stats["checked_order_"+str(order)]+=1
                break
            else:unresolved.append(t)
        if verified==len(ts):completed.append(label)
        print("class",label,"orbits",len(ts),"RUP-checked",verified,"total checked",len(done),
              "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>258:break
    print("attempted",attempted,"checked",len(done),"by gap number",dict(Counter(sum(m.bit_count() for m in t) for t in done)),
          "finished classes",len(completed),"solver outcomes",dict(stats),"first attempted but unresolved",unresolved[:15],
          "ordered DRUP digest SHA256",record.hexdigest(),
          "certified sorted triple SHA256",sha256(repr(sorted(done)).encode()).hexdigest(),flush=True)
```
