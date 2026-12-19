```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile

import networkx as nx
import numpy as np

# Close the next symbolic stratum: four unrestricted rows and all five columns.
# Use zero-residue row margins, valid regardless of which physical row is
# omitted. Keep every admissible column margin, including nonzero residues.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int R=4,C=5,I=(1<<R)-1,J=(1<<C)-1,N=I*J;
using V=array<int,5>;
struct Box{short lo[N]{},hi[N]{};};
struct Rel{short a,b,c;};
struct Cut{short z,t;};
struct Pair{vector<Cut> cuts;};
struct Class{V lo,hi;vector<int> valid;};
vector<Rel> rel;
vector<pair<int,int>> ord;
vector<V> rm,cm;
vector<Pair> pairs;
vector<vector<int>> indexp;
long long nodes,forced,emptybox,classes,completed,abandoned;
int total,result[R*C];
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int pc(int m){return __builtin_popcount((unsigned)m);}
int id(int i,int j){return (i-1)*J+j-1;}
int subs(V const &x,int m){
    int n=0;while(m){n+=x[__builtin_ctz((unsigned)m)];m&=m-1;}return n;
}
void make_marg(vector<V>&out,V b,int n,int cap,int pos,int left){
    if(pos==n){if(!left)out.push_back(b);return;}
    for(int x=b[pos];x<=min(cap,left);x+=8){
        V a=b;a[pos]=x;make_marg(out,a,n,cap,pos+1,left-x);
    }
}
void init(){
    make_marg(rm,V{},R,7*C,0,48);
    for(int t=0;t<8;t++)make_marg(cm,V{(8-t)%8,t,t,t,(16-2*t)%8},C,7*R,0,48);
    for(int i=1;i<=I;i++)for(int j=1;j<=J;j++){
        for(int p=(i-1)&i;p;p=(p-1)&i)if(p<(p^i))
            rel.push_back({(short)id(p,j),(short)id(i^p,j),(short)id(i,j)});
        for(int p=(j-1)&j;p;p=(p-1)&j)if(p<(p^j))
            rel.push_back({(short)id(i,p),(short)id(i,j^p),(short)id(i,j)});
        if(j==J)for(int a=0;a<R-1;a++)if((i&(3<<a))==(2<<a))
            ord.push_back({id(i^(3<<a),J),id(i,J)});
        if(i==I)for(int a=1;a<3;a++)if((j&(3<<a))==(2<<a))
            ord.push_back({id(I,j^(3<<a)),id(I,j)});
    }
    indexp.assign(rm.size(),vector<int>(cm.size(),-1));
    for(int u=0;u<(int)rm.size();u++)for(int w=0;w<(int)cm.size();w++){
        auto &r=rm[u],&c=cm[w];Pair p;bool bad=false;
        for(int i=1;i<=I&&!bad;i++)for(int j=1;j<=J;j++){
            int t=subs(r,i)+subs(c,j)-48;
            if(t<=0)continue;
            if(t>7*pc(i)*pc(j)){bad=true;break;}
            bool keep=true;
            for(int a=0;a<R;a++)
                if((i>>a&1)?r[a]==0:r[a]>=7*pc(j))keep=false;
            for(int a=0;a<C;a++)
                if((j>>a&1)?c[a]==0:c[a]>=7*pc(i))keep=false;
            if(keep)p.cuts.push_back({(short)id(i,j),(short)t});
        }
        if(!bad){indexp[u][w]=pairs.size();pairs.push_back(move(p));}
    }
    printf("margins within uniform caps: %zu row, %zu column; routable pairs %zu; additive relations %zu\n",
           rm.size(),cm.size(),pairs.size(),rel.size());
}
bool prop(Box &x){
    bool ch=true;
    while(ch){
        ch=false;
        auto lower=[&](int a,int l){if(x.lo[a]<l){x.lo[a]=l;ch=true;}};
        auto upper=[&](int a,int u){if(x.hi[a]>u){x.hi[a]=u;ch=true;}};
        for(auto [a,b,c]:rel){
            lower(c,x.lo[a]+x.lo[b]);upper(c,x.hi[a]+x.hi[b]);
            if(x.lo[c]>x.hi[c])return false;
            lower(a,x.lo[c]-x.hi[b]);upper(a,x.hi[c]-x.lo[b]);
            if(x.lo[a]>x.hi[a])return false;
            lower(b,x.lo[c]-x.hi[a]);upper(b,x.hi[c]-x.lo[a]);
            if(x.lo[b]>x.hi[b])return false;
        }
        for(auto [a,b]:ord){
            lower(a,x.lo[b]);upper(b,x.hi[a]);
            if(x.lo[a]>x.hi[a]||x.lo[b]>x.hi[b])return false;
        }
    }
    return true;
}
int dfs(Box x,const vector<int>& ids){
    if(((++nodes)&511)==0&&sec()>240)return -1;
    if(!prop(x)){emptybox++;return 0;}
    int best=10000,chosen=-1,qual=-1;
    vector<int> live;
    for(int p:ids){
        int n=0,s=0;bool blocked=false;
        for(auto [z,t]:pairs[p].cuts){
            if(x.hi[z]<t){blocked=true;break;}
            if(x.lo[z]<t){n++;s+=x.hi[z]-t+1;}
        }
        if(blocked)continue;
        if(!n){forced++;return 0;}
        live.push_back(p);
        if(n<best||(n==best&&s>qual)){chosen=p;best=n;qual=s;}
    }
    if(chosen>=0){
        vector<Cut> cuts;
        for(auto e:pairs[chosen].cuts)if(x.lo[e.z]<e.t)cuts.push_back(e);
        sort(cuts.begin(),cuts.end(),[&](Cut a,Cut b){
            return (a.t-x.lo[a.z])*(x.hi[b.z]-x.lo[b.z]+1)<
                   (b.t-x.lo[b.z])*(x.hi[a.z]-x.lo[a.z]+1);
        });
        for(auto [z,t]:cuts){
            if(x.hi[z]<t)return dfs(x,live);
            if(x.lo[z]>=t)continue;
            Box y=x;y.hi[z]=t-1;
            int k=dfs(y,live);if(k)return k;
            x.lo[z]=t;
            if(cuts.size()>2&&!prop(x)){emptybox++;return 0;}
        }
        return 0;
    }
    int z=-1;
    for(int a=0;a<R;a++)for(int b=0;b<C;b++){
        int q=id(1<<a,1<<b);
        if(x.lo[q]<x.hi[q]&&(z<0||x.hi[q]-x.lo[q]>x.hi[z]-x.lo[z]))z=q;
    }
    if(z<0){
        int s=0;for(int a=0;a<R;a++)for(int b=0;b<C;b++)
            s+=(result[C*a+b]=x.lo[id(1<<a,1<<b)]);
        if(s!=total)abort();
        return 1;
    }
    int mid=(x.hi[z]+x.lo[z])/2;
    Box y=x;y.hi[z]=mid;
    int k=dfs(y,live);if(k)return k;
    x.lo[z]=mid+1;return dfs(x,live);
}
void floorclasses(vector<Class>& out,bool row,V f,int pos){
    int n=row?R:C,cap=7*(row?C:R);
    if(pos<n){
        for(int k=0;k<=cap/8;k++){
            if((row?pos>0:pos==2||pos==3)&&k>f[pos-1])continue;
            f[pos]=k;floorclasses(out,row,f,pos+1);
        }
        return;
    }
    Class g{};int l=0,u=0;
    for(int i=0;i<n;i++){
        // From the preceding exact 4x4 closure: deleting any one column
        // of a 4x5 avoider must leave <=73 terms.
        l+=(g.lo[i]=max(8*f[i],row?0:total-73));
        u+=(g.hi[i]=min(cap,8*f[i]+7));
        if(g.lo[i]>g.hi[i])return;
    }
    if(l>total||u<total)return;
    const auto &m=row?rm:cm;
    for(int k=0;k<(int)m.size();k++){
        bool can=true;
        for(int i=0;i<n;i++)if(m[k][i]>g.hi[i])can=false;
        if(can)g.valid.push_back(k);
    }
    out.push_back(move(g));
}
int run(){
    vector<Class> rs,cs;
    floorclasses(rs,true,V{},0);floorclasses(cs,false,V{},0);
    classes=rs.size()*cs.size();
    Box root;
    for(int i=1;i<=I;i++)for(int j=1;j<=J;j++)root.hi[id(i,j)]=7*pc(i)*pc(j);
    root.lo[id(I,J)]=root.hi[id(I,J)]=total;
    for(auto &r:rs)for(auto &c:cs){
        if(sec()>240)return -1;
        Box x=root;
        for(int a=0;a<R;a++){
            int z=id(1<<a,J);x.lo[z]=r.lo[a];x.hi[z]=r.hi[a];
        }
        for(int b=0;b<C;b++){
            int z=id(I,1<<b);x.lo[z]=c.lo[b];x.hi[z]=c.hi[b];
        }
        vector<int> ids;
        for(int a:r.valid)for(int b:c.valid)if(indexp[a][b]>=0)ids.push_back(indexp[a][b]);
        int k=dfs(x,ids);
        if(k)return k;
        completed++;
    }
    return 0;
}
int main(){
    init();
    for(total=81;total>=73;total--){
        nodes=forced=emptybox=completed=0;
        int k=run();
        printf("length %d: %s; completed floor classes %lld/%lld; nodes %lld; universal-pair prunes %lld; inconsistent prunes %lld; elapsed %.3fs\n",
               total,k<0?"TIMEOUT":k?"AVOID":"CLOSED",completed,classes,nodes,forced,emptybox,sec());
        if(k==1){
            printf("AVOID %d",total);for(int x:result)printf(" %d",x);puts("");
        }
        fflush(stdout);
        if(k)break;
    }
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp,"four_by_five")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job = subprocess.run([path],capture_output=True,text=True,check=True,timeout=253)
print(job.stdout,flush=True)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def comps(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comps(n-i,d-1):
                yield (i,)+z

def check(H,q):
    vv=[]
    for t in range(q):
        b=np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comps((6*q-int(b.sum()))//q,5):
            vv.append(b+q*np.array(z))
    v=np.array(vv)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    sub=v@B.T
    cj=np.flatnonzero(np.all(v<=H.sum(0),axis=1))
    hj=H@B.T
    n,first=0,None
    for i in np.flatnonzero(np.all(v<=H.sum(1),axis=1)):
        ub=np.minimum(v[i,:,None],hj).sum(0)
        js=cj[np.all(sub[cj]<=ub,axis=1)]
        n+=len(js)
        if first is None and len(js):
            first=(v[i],v[js[0]])
    if first is None:
        return 0,None
    r,c=first
    g=nx.DiGraph()
    for i in range(5):
        g.add_edge(10,i,capacity=int(r[i]))
        g.add_edge(i+5,11,capacity=int(c[i]))
        for j in range(5):
            g.add_edge(i,j+5,capacity=int(H[i,j]))
    f,flow=nx.maximum_flow(g,10,11)
    x=np.array([[flow[i][j+5] for j in range(5)] for i in range(5)])
    assert f==x.sum()==6*q and np.all((0<=x)&(x<=H))
    assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
    return n,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))

for line in job.stdout.splitlines():
    if line.startswith("AVOID "):
        n,*raw=map(int,line.split()[1:])
        H=np.zeros((5,5),dtype=int)
        H[[0,1,3,4],:]=np.array(raw).reshape(4,5)
        assert H.sum()==n and np.all((0<=H)&(H<=7)) and check(H,8)==(0,None)
        print("independent exact N48=0 at length",n,"h =",H.tolist(),flush=True)
        if n<81:
            print("Thus a total-81 avoider must have every row and column total at least",81-n)
        else:
            for i in range(25):
                M=2*H+1
                M.flat[i]-=1
                assert M.sum()==186 and M.max()<=15
                k,w=check(M,16)
                print("omit",divmod(i,5),"feasible pairs",k,
                      "profile and indexed contribution" if k else "exact N96",
                      w if k else 0,flush=True)
```
