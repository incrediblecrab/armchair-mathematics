```python
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, struct, subprocess, zlib, base64
import networkx as nx

# Last new kernel size under the n<=22 budget: m=16, internal D=5.
# Label a maximum-degree vertex a; its five neighbors have nonempty
# traces on the fixed ten-vertex graph Y=R-N[a]. Generate Y from the
# 7-atlas by adding a minimum-degree vertex at each step. Intermediate
# isolates are allowed. No reliance on an order-21 exclusion.
atlas = [" ".join(str(sum(1 << j for j in H[i])) for i in range(7))
         for H in nx.graph_atlas_g() if len(H) == 7]

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using A=array<int,20>;using L=vector<int>;
constexpr int M=16,D=5,H=10,F=(1<<M)-1;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
void add(A&a,int i,int s){a[i]^=s;EACH(j,s)a[j]^=bit(i);}
int spread(const A&a,int s){int q=s;EACH(i,s)q|=a[i];return q;}
int comp(const A&a,int s,int f){for(;;){int q=spread(a,s)&f;if(q==s)return s;s=q;}}
bool path(const A&a,int i,int f,int l){
    if(l==1)return a[i]&~f;
    EACH(j,a[i]&~f)if(path(a,j,f|a[i]|bit(i),l-1))return true;
    return false;
}
bool bad(const A&a,int i){
    if(path(a,i,bit(i),5))return true;
    EACH(b,a[i]){
        if(path(a,i,a[b]|bit(b),4))return true;
        EACH(c,a[b]&~(a[i]|bit(i)))if(path(a,i,a[b]|bit(b)|a[c]|bit(c),3))return true;
    }return false;
}
bool free6(const A&a,int n){
    for(int i=0;i<n;i++)if(path(a,i,bit(i),5))return false;
    return true;
}
bool fold(const A&a,int n,bool saturated){
    for(int i=0;i<n;i++)if(!saturated||pc(a[i])==D)
        for(int j=0;j<n;j++)if(i!=j&&!(a[i]&~(a[j]|bit(j))))return true;
    return false;
}
bool one(const A&a,const A&rob,int n,int f){
    int t[20],u[20];for(int i=0;i<n;i++)if(!(t[i]=f&~(a[i]|bit(i))))return false;
    for(;;){
        for(int i=0;i<n;i++)u[i]=spread(rob,t[i]);
        bool ch=false;
        for(int i=0;i<n;i++){int s=t[i];EACH(j,a[i]|bit(i))s&=u[j];
            if(!s)return false;ch|=s!=t[i];t[i]=s;}
        if(!ch)return true;
    }
}
bool two(const A&a,const A&rob,int n,int f){
    int t[20][20],u[20][20],w[20][20];A N=a;for(int i=0;i<n;i++)N[i]|=bit(i);
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(!(t[j][i]=t[i][j]=f&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++)u[i][j]=u[j][i]=spread(rob,t[i][j]);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){int s=f;EACH(k,N[i])s&=u[k][j];w[i][j]=s;}
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=t[i][j];EACH(k,N[j])s&=w[i][k];
            if(!s)return false;ch|=s!=t[i][j];t[i][j]=t[j][i]=s;}
        if(!ch)return true;
    }
}
A unpack(const L&r){A a{};copy(r.begin(),r.end(),a.begin());return a;}
using Cells=vector<L>;
L canon(const A&a,Cells p,int n){
    for(;;){
        int col[20]={};
        for(int j=0;j<int(p.size());j++)for(int i:p[j])col[i]=j+1;
        Cells r;
        for(auto&c:p){
            if(c.size()==1){r.push_back(c);continue;}
            map<uint64_t,L> bins;
            for(int i:c){
                int t[8],k=0;EACH(j,a[i])t[k++]=col[j];sort(t,t+k);
                uint64_t sig=1;for(int j=0;j<k;j++)sig=(sig<<5)|t[j];
                bins[sig].push_back(i);
            }
            for(auto&kv:bins)r.push_back(kv.second);
        }
        if(r.size()==p.size())break;p=move(r);
    }
    int at=-1;
    for(int j=0;j<int(p.size());j++)if(p[j].size()>1&&(at<0||p[j].size()<p[at].size()))at=j;
    if(at<0){L out(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(a[p[i][0]]&bit(p[j][0]))out[i]|=bit(j);return out;}
    L best;int tried=0;
    for(int t:p[at]){
        bool tw=false;EACH(j,tried)if(!((a[t]^a[j])&~(bit(t)|bit(j))))tw=true;
        if(tw)continue;tried|=bit(t);Cells r=p;
        auto&c=r[at];c.erase(find(c.begin(),c.end(),t));r.insert(r.begin()+at,{t});
        L s=canon(a,move(r),n);if(best.empty()||s<best)best=move(s);
    }return best;
}
L key(const A&a,int n){L p(n);iota(p.begin(),p.end(),0);return canon(a,{p},n);}
auto start=chrono::steady_clock::now();
bool due(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>242;}
template<class Fn>void grow(const L&r,int n,bool last,Fn emit){
    A a=unpack(r);int avail=0,delta=20;
    for(int i=0;i<n;i++){int k=pc(a[i]);if(k>D)return;if(k<D)avail|=bit(i);delta=min(delta,k);}
    for(int s=avail;;s=(s-1)&avail){
        int k=pc(s);
        if(k<=D&&k<=delta+1&&(s||!last)){
            bool ok=true;for(int i=0;i<n;i++)if(pc(a[i])+bool(s&bit(i))<k)ok=false;
            if(ok){add(a,n,s);if(!bad(a,n)&&!fold(a,n+1,true))emit(a);add(a,n,s);}
        }if(!s)break;
    }
}
A y;int hard,rel[1024][1024],tr[D],load[H];L masks;
long long mults=0,leaves=0,tough=0,ys=0;
set<L> kernels;
bool possible(const A&lo,const A&hi){
    for(int i=0;i<M;i++){
        if(pc(lo[i])>D)return false;
        for(int j=0;j<M;j++)if(i!=j&&!(hi[i]&~(lo[j]|bit(j))))return false;
    }return true;
}
bool park(const A&lo,const A&hi,int i){
    int f=F&~(lo[i]|bit(i));
    while(f){int z=comp(hi,f&-f,f);f^=z;if(pc(z)>=4&&one(lo,hi,M,z))return true;}
    return false;
}
void edges(A&lo,A&hi,int k){
    if(k==D){
        if(fold(lo,M,false)||!free6(lo,M))return;
        leaves++;
        for(int i=0;i<M;i++)if(!park(lo,lo,i))return;
        if(two(lo,lo,M,F)){tough++;kernels.insert(key(lo,M));}
        return;
    }
    int i=H+1+k,opt=(hi[i]^lo[i])&(bit(i)-1);
    for(int s=opt;;s=(s-1)&opt){
        if(pc(lo[i])+pc(s)<=D){
            add(lo,i,s);add(hi,i,opt^s);
            if(possible(lo,hi)){
                A b=lo;for(int j=0;j<=i;j++)b[j]&=bit(i+1)-1;
                if(!bad(b,i)&&one(lo,hi,M,hard))edges(lo,hi,k+1);
            }
            add(hi,i,opt^s);add(lo,i,s);
        }
        if(!s)break;
    }
}
void choose(int k,int lb){
    if(k==D){
        A lo=y;
        for(int j=0;j<D;j++)add(lo,H+1+j,bit(H)|tr[j]);
        if(comp(lo,bit(H),F)!=F)return;
        for(int i=0;i<H;i++)for(int j=0;j<=H;j++)
            if(i!=j&&!(lo[i]&~(lo[j]|bit(j))))return;
        for(int j=0;j<D;j++){
            bool w=false;for(int l=0;l<D;l++)if(l!=j&&(rel[tr[j]][tr[l]]&1))w=true;
            if(!w)return;
            for(int l=0;l<j;l++)if(rel[tr[j]][tr[l]]==2)add(lo,H+1+j,bit(H+1+l));
        }
        A hi=lo;
        for(int j=0;j<D;j++)for(int l=0;l<j;l++)if(rel[tr[j]][tr[l]]==3 &&
            pc(lo[H+1+j])<D && pc(lo[H+1+l])<D)add(hi,H+1+j,bit(H+1+l));
        if(!possible(lo,hi))return;mults++;
        if(!one(lo,hi,M,hard))return;
        for(int i=0;i<H;i++)if(!park(lo,hi,i))return;
        if(two(lo,hi,M,F))edges(lo,hi,0);return;
    }
    for(int j=lb;j<int(masks.size());j++){
        int s=masks[j];bool ok=true;EACH(i,s)if(load[i]>=D)ok=false;
        for(int l=0;l<k;l++)if(!rel[s][tr[l]])ok=false;
        if(!ok)continue;tr[k]=s;
        EACH(i,s)load[i]++;choose(k+1,j);EACH(i,s)load[i]--;
    }
}
void process(const L&r){
    y=unpack(r);ys++;
    int f=bit(H)-1,avail=0;
    for(int i=0;i<H;i++){load[i]=pc(y[i]);if(load[i]<D)avail|=bit(i);}
    while(f){
        hard=comp(y,f&-f,f);f^=hard;
        if(pc(hard)<4||!one(y,y,H,hard))continue;
        masks.clear();
        for(int s=avail;s;s=(s-1)&avail)if(pc(s)<D){
            A c=y;add(c,H+1,bit(H)|s);
            if(!bad(c,H+1)&&!bad(c,H)&&one(c,c,H+2,hard))masks.push_back(s);
        }
        sort(masks.begin(),masks.end());
        for(int s:masks)for(int t:masks)if(t>=s){
            int flags=0;bool ok=true;EACH(i,s&t)if(load[i]+2>D)ok=false;
            if(ok)for(int e=0;e<2;e++){
                if(1+e+max(pc(s),pc(t))>D)continue;
                A c=y;add(c,H+1,bit(H)|s);add(c,H+2,bit(H)|t|(e<<(H+1)));
                if(!bad(c,H+2)&&one(c,c,H+3,hard))flags|=bit(e);
            }rel[s][t]=rel[t][s]=flags;
        }
        L keep;
        for(int s:masks)if(any_of(masks.begin(),masks.end(),[&](int t){return rel[s][t]&1;}))
            keep.push_back(s);
        masks=move(keep);
        if(!masks.empty())choose(0,0);
    }
}
int main(){
    cout.setf(ios::unitbuf);set<L> level;L r(7);
    while(cin>>r[0]){for(int j=1;j<7;j++)cin>>r[j];A a=unpack(r);
        bool ok=true;for(int i=0;i<7;i++)if(pc(a[i])>D)ok=false;
        if(ok&&free6(a,7)&&!fold(a,7,true))level.insert(key(a,7));}
    for(int n=7;n<9;n++){
        set<L> next;for(auto&p:level)grow(p,n,false,[&](const A&a){next.insert(key(a,n+1));});
        level=move(next);cout<<"PARENT-INVENTORY n="<<n+1<<" count="<<level.size()<<"\n";
    }
    set<L> seen;int id=0;
    for(auto&p:level){
        if(due()){cout<<"PARTIAL m=16 D=5 complete_parents="<<id<<"/"<<level.size()
            <<" next_parent_rows";for(int s:p)cout<<" "<<s;cout<<"\n";break;}
        auto y0=ys,m0=mults,l0=leaves,t0=tough;
        grow(p,9,true,[&](const A&a){auto it=seen.insert(key(a,H));if(it.second)process(*it.first);});
        cout<<"L "<<id++<<" "<<ys-y0<<" "<<mults-m0<<" "<<leaves-l0<<" "<<tough-t0<<"\n";
    }
    cout<<(id==int(level.size())?"DONE ":"PARTIAL ")<<"kernel inventory parents="<<id<<"/"<<level.size()
        <<" Y="<<ys<<" multisets="<<mults<<" irreducible_leaves="<<leaves
        <<" resistant_presentations="<<tough<<" distinct="<<kernels.size()<<"\n";
    int kid=0;
    for(auto&r:kernels){
        A a=unpack(r);int avail=0;for(int i=0;i<M;i++)if(pc(a[i])<D)avail|=bit(i);
        L access;
        for(int s=avail;s;s=(s-1)&avail)if(pc(s)<D){
            A b=a;add(b,M,s);add(b,M+1,bit(M));
            if(free6(b,M+2)&&two(b,b,M+2,F))access.push_back(s);
        }
        cout<<"K "<<kid++<<" rows";for(int s:r)cout<<" "<<s;
        cout<<" access";for(int s:access)cout<<" "<<s;cout<<"\n";
    }
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"kern16")
    subprocess.run(["g++","-x","c++","-O3","-std=c++17","-o",exe,"-"],
                   input=src,text=True,check=True)
    p = subprocess.run([exe],input="\n".join(atlas),stdout=subprocess.PIPE,
                       text=True,check=True,timeout=269)
ledger = []
for line in p.stdout.splitlines():
    if line.startswith("L "):
        assert int(line.split()[1]) == len(ledger)
        ledger.append(line)
    else:
        print(line)
print("completed parent ledger: id,new_Y,multisets,leaves,tough; records",len(ledger),
      "sha256",hashlib.sha256(("\n".join(ledger)+"\n").encode()).hexdigest())
```
