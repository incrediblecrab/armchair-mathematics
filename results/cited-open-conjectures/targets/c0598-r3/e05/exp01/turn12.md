```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import defaultdict
import hashlib, struct, subprocess, base64, zlib
import networkx as nx

# Remaining maximum-degree-six case at order 22: m=15, q=0.
# Inventory internally irreducible R for D=6 and D=5. For D<=4 the
# bounded-degree residual generator on turn 2 already closed these levels.
atlas = []
for H in nx.graph_atlas_g():
    if len(H)==7:
        atlas.append(" ".join(str(sum(1<<j for j in H[i])) for i in range(7)))

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using A=array<int,17>;using L=vector<int>;
constexpr int m=15,F=(1<<m)-1;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
void edge(A&a,int i,int j){a[i]^=bit(j);a[j]^=bit(i);}
void add(A&a,int i,int s){EACH(j,s)edge(a,i,j);}
int spread(const A&a,int s){int q=s;EACH(i,s)q|=a[i];return q;}
int component(const A&a,int s,int f){for(;;){int q=spread(a,s)&f;if(q==s)return s;s=q;}}
bool path(const A&a,int u,int f,int l){
    if(l==1)return a[u]&~f;
    EACH(i,a[u]&~f)if(path(a,i,f|a[u]|bit(u),l-1))return true;
    return false;
}
bool bad(const A&a,int u){
    if(path(a,u,bit(u),5))return true;
    EACH(b,a[u]){
        if(path(a,u,a[b]|bit(b),4))return true;
        EACH(c,a[b]&~(a[u]|bit(u)))if(path(a,u,a[b]|bit(b)|a[c]|bit(c),3))return true;
    }return false;
}
bool pfree(const A&a,int n){for(int i=0;i<n;i++)if(path(a,i,bit(i),5))return false;return true;}
bool one(const A&cop,const A&rob,int n,int f){
    int t[17],u[17];
    for(int i=0;i<n;i++)if(!(t[i]=f&~(cop[i]|bit(i))))return false;
    for(;;){
        for(int i=0;i<n;i++)u[i]=spread(rob,t[i]);
        bool ch=false;
        for(int i=0;i<n;i++){int s=t[i];EACH(j,cop[i]|bit(i))s&=u[j];
            if(!s)return false;ch|=s!=t[i];t[i]=s;}
        if(!ch)return true;
    }
}
bool two(const A&a,const A&rob){
    int t[m][m],u[m][m],w[m][m];A N=a;
    for(int i=0;i<m;i++)N[i]|=bit(i);
    for(int i=0;i<m;i++)for(int j=i;j<m;j++)if(!(t[j][i]=t[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<m;i++)for(int j=i;j<m;j++)u[i][j]=u[j][i]=spread(rob,t[i][j]);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){int s=F;EACH(k,N[i])s&=u[k][j];w[i][j]=s;}
        bool ch=false;
        for(int i=0;i<m;i++)for(int j=i;j<m;j++){int s=t[i][j];EACH(k,N[j])s&=w[i][k];
            if(!s)return false;ch|=s!=t[i][j];t[i][j]=t[j][i]=s;}
        if(!ch)return true;
    }
}
using Cells=vector<L>;
L canon(const A&a,Cells p){
    int n=0;for(auto&c:p)n+=c.size();
    for(;;){
        int col[17]={};for(int i=0;i<int(p.size());i++)for(int j:p[i])col[j]=i+1;
        Cells r;
        for(auto&c:p){
            if(c.size()==1){r.push_back(c);continue;}
            map<vector<int>,L> bins;
            for(int i:c){L t;EACH(j,a[i])t.push_back(col[j]);sort(t.begin(),t.end());bins[t].push_back(i);}
            for(auto&kv:bins)r.push_back(kv.second);
        }
        if(r.size()==p.size())break;p=move(r);
    }
    int at=-1;
    for(int i=0;i<int(p.size());i++)if(p[i].size()>1&&(at<0||p[i].size()<p[at].size()))at=i;
    if(at<0){L out(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(a[p[i][0]]&bit(p[j][0]))out[i]|=bit(j);return out;}
    int tried=0;L best;
    for(int t:p[at]){
        bool twin=false;EACH(j,tried)if(!((a[t]^a[j])&~(bit(t)|bit(j))))twin=true;
        if(twin)continue;tried|=bit(t);Cells r=p;auto& c=r[at];
        c.erase(find(c.begin(),c.end(),t));r.insert(r.begin()+at,{t});
        L s=canon(a,move(r));if(best.empty()||s<best)best=move(s);
    }return best;
}
L key(const A&a,int n){L p(n);iota(p.begin(),p.end(),0);return canon(a,{p});}
A unpack(const L&r){A a{};copy(r.begin(),r.end(),a.begin());return a;}
int D,h,hard,rel[512][512],tr[8],load[10];
A a;L masks;vector<L> maps;set<L> kernels;
long long visits,multis,relaxed,leaves,tough,edgevis;
auto start=chrono::steady_clock::now();bool stopped=false;
bool due(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>240;}
bool ticks(){if((++visits&4095)==0&&due())stopped=true;return stopped;}
void autom(int i,int used,L&p){
    if(maps.size()>=60)return;
    if(i==h){
        L f(bit(h));for(int s=1;s<bit(h);s++)f[s]=f[s&(s-1)]|bit(p[__builtin_ctz(s)]);
        maps.push_back(move(f));return;
    }
    for(int j=0;j<h;j++)if(!(used&bit(j)) && pc(a[i])==pc(a[j]) &&
        bool(hard&bit(i))==bool(hard&bit(j))){
        bool ok=true;for(int k=0;k<i;k++)if(bool(a[i]&bit(k))!=bool(a[j]&bit(p[k])))ok=false;
        if(ok){p[i]=j;autom(i+1,used|bit(j),p);}
    }
}
bool park(const A&lo,const A&hi,int i){
    int dom=F&~(lo[i]|bit(i));
    while(dom){int s=component(hi,dom&-dom,dom);dom^=s;
        if(pc(s)>=4&&one(lo,hi,m,s))return true;}
    return false;
}
bool possible(const A&lo,const A&hi){
    for(int i=0;i<m;i++){
        if(pc(lo[i])>D)return false;
        for(int j=0;j<m;j++)if(i!=j&&!(hi[i]&~(lo[j]|bit(j))))return false;
    }return true;
}
void edges(A&lo,A&hi,int k){
    if(ticks())return;edgevis++;
    if(k==D){
        if(!possible(lo,lo))return;leaves++;
        for(int i=0;i<m;i++)if(!park(lo,lo,i))return;
        if(two(lo,lo)){
            if(!pfree(lo,m)||component(lo,1,F)!=F)abort();
            tough++;kernels.insert(key(lo,m));
        }return;
    }
    int i=h+1+k,unc=(hi[i]^lo[i])&(bit(i)-1);
    for(int s=unc;;s=(s-1)&unc){
        bool ok=pc(lo[i])+pc(s)<=D;EACH(j,s)if(pc(lo[j])>=D)ok=false;
        if(ok){
            add(lo,i,s);add(hi,i,unc^s);
            for(int l=0;l<=k&&ok;l++)for(int r=l+1;r<=k&&tr[r]==tr[l];r++){
                int u=h+1+l,v=h+1+r,x=(lo[u]^lo[v])&(bit(u)-1);
                if(x&&(lo[u]&(x&-x)))ok=false;
            }
            if(ok&&possible(lo,hi)){
                A b=lo;for(int j=0;j<=i;j++)b[j]&=bit(i+1)-1;
                if(!bad(b,i)&&one(lo,hi,m,hard)&&(k+2!=D||two(lo,hi)))edges(lo,hi,k+1);
            }
            add(hi,i,unc^s);add(lo,i,s);
        }
        if(!s||stopped)break;
    }
}
void multi(int k,int lb){
    if(ticks())return;
    if(k==D){
        A lo=a;
        for(int j=0;j<D;j++)add(lo,h+1+j,bit(h)|tr[j]);
        if(component(lo,bit(h),F)!=F)return;
        for(int j=0;j<D;j++)for(int l=0;l<j;l++)
            if(rel[tr[j]][tr[l]]==2)edge(lo,h+1+j,h+1+l);
        A hi=lo;
        for(int j=0;j<D;j++)for(int l=0;l<j;l++)if(rel[tr[j]][tr[l]]==3 &&
            pc(lo[h+1+j])<D && pc(lo[h+1+l])<D)edge(hi,h+1+j,h+1+l);
        if(!possible(lo,hi))return;multis++;
        if(!one(lo,hi,m,hard))return;
        for(int i=0;i<h;i++)if(!park(lo,hi,i))return;
        if(!two(lo,hi))return;
        relaxed++;edges(lo,hi,0);return;
    }
    for(int j=lb;j<int(masks.size());j++){
        int s=masks[j];bool ok=true;EACH(i,s)if(load[i]>=D)ok=false;
        for(int l=0;l<k;l++)if(!rel[s][tr[l]])ok=false;
        if(!ok)continue;tr[k]=s;
        for(auto&f:maps){int t[8];for(int i=0;i<=k;i++)t[i]=f[tr[i]];
            sort(t,t+k+1);
            if(lexicographical_compare(t,t+k+1,tr,tr+k+1)){ok=false;break;}}
        if(!ok)continue;
        EACH(i,s)load[i]++;multi(k+1,j);EACH(i,s)load[i]--;
        if(stopped)return;
    }
}
void process(const L&rows){
    a=unpack(rows);int f=bit(h)-1,avail=0;
    for(int i=0;i<h;i++){
        if(!(load[i]=pc(a[i]))||load[i]>D)return;
        if(load[i]<D)avail|=bit(i);
        else for(int j=0;j<h;j++)if(i!=j&&!(a[i]&~(a[j]|bit(j))))return;
    }
    while(f){
        hard=component(a,f&-f,f);f^=hard;
        if(pc(hard)<4||!one(a,a,h,hard))continue;
        masks.clear();maps.clear();
        for(int s=avail;s;s=(s-1)&avail)if(pc(s)<D){
            A c=a;add(c,h+1,bit(h)|s);
            if(!bad(c,h+1)&&!bad(c,h)&&one(c,c,h+2,hard))masks.push_back(s);
        }
        if(masks.empty())continue;
        sort(masks.begin(),masks.end());
        for(int s:masks)for(int t:masks)if(t>=s){
            int flags=0;bool ok=true;EACH(i,s&t)if(load[i]+2>D)ok=false;
            if(ok)for(int e=0;e<2;e++){
                if(1+e+max(pc(s),pc(t))>D)continue;
                A c=a;add(c,h+1,bit(h)|s);add(c,h+2,bit(h)|t|(e<<(h+1)));
                if(!bad(c,h+2)&&one(c,c,h+3,hard))flags|=bit(e);
            }rel[s][t]=rel[t][s]=flags;
        }
        L keep;
        for(int s:masks)if(any_of(masks.begin(),masks.end(),[&](int t){return rel[s][t]&1;}))
            keep.push_back(s);
        masks=move(keep);
        if(masks.empty())continue;
        L p(h);autom(0,0,p);multi(0,0);if(stopped)return;
    }
}
// Grow all P6-free Y of maximum degree <=D from the unfiltered 7-atlas.
// A minimum-degree last vertex always exists; keep isolates in intermediate
// levels, since deleting that vertex need not preserve minimum degree.
set<L> grow(const set<L>&old,int n,bool last){
    set<L> out;int parent=0;
    for(auto&r:old){
        if((parent++&127)==0&&due()){
            stopped=true;cout<<"PARTIAL Y-generation target="<<n+1<<" completed_parents="<<parent-1
                <<"/"<<old.size()<<"\n";return out;}
        A b=unpack(r);int avail=0,delta=20;bool ok=true;
        for(int i=0;i<n;i++){
            int t=pc(b[i]);if(t>D)ok=false;if(t<D)avail|=bit(i);delta=min(delta,t);
        }
        if(!ok)continue;
        for(int s=avail;;s=(s-1)&avail){
            int k=pc(s);
            if((s||!last)&&k<=D&&k<=delta+1){
                bool good=true;
                for(int i=0;i<n;i++)if(pc(b[i])+bool(s&bit(i))<k)good=false;
                if(good){add(b,n,s);if(!bad(b,n))out.insert(key(b,n+1));add(b,n,s);}
            }
            if(!s)break;
        }
    }return out;
}
int main(){
    cout.setf(ios::unitbuf);set<L> atlas;L r(7);
    while(cin>>r[0]){for(int j=1;j<7;j++)cin>>r[j];if(pfree(unpack(r),7))atlas.insert(r);}
    for(int degree:{6,5}){
        D=degree;h=m-1-D;set<L> ys=atlas;
        for(int n=7;n<h;n++){ys=grow(ys,n,n+1==h);if(stopped)return 0;
            cout<<"Y-INVENTORY D="<<D<<" h="<<n+1<<" count="<<ys.size()<<"\n";}
        int id=0;visits=multis=relaxed=leaves=tough=edgevis=0;kernels.clear();
        for(auto&y:ys){
            auto ml=multis,rl=relaxed,lv=leaves,old=tough;process(y);
            if(stopped||due()){
                cout<<"PARTIAL D="<<D<<" completed_Y="<<id<<"/"<<ys.size()<<" first_incomplete_rows";
                for(int s:y)cout<<" "<<s;cout<<"\n";break;}
            cout<<"L "<<D<<" "<<id++<<" "<<multis-ml<<" "<<relaxed-rl<<" "<<leaves-lv<<" "<<tough-old<<"\n";
        }
        for(auto&b:kernels){cout<<"K "<<D;for(int s:b)cout<<" "<<s;cout<<"\n";}
        if(id!=int(ys.size()))return 0;
        cout<<"DONE m="<<m<<" D="<<D<<" Y="<<id<<" multisets="<<multis<<" relaxed="<<relaxed
            <<" edge_prefixes="<<edgevis<<" leaves="<<leaves<<" resistant_presentations="<<tough
            <<" distinct="<<kernels.size()<<"\n";
    }cout<<"END irreducible-m15 kernel inventory\n";
}
'''
with TemporaryDirectory() as td:
    exe=str(Path(td)/"kern15")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src,text=True,check=True)
    p=subprocess.run([exe],input="\n".join(atlas),stdout=subprocess.PIPE,text=True,
                     check=True,timeout=265)
ledgers=defaultdict(list)
rows=[]
for line in p.stdout.splitlines():
    if line.startswith("L "): ledgers[int(line.split()[1])].append(line)
    elif line.startswith("K "): rows.append(tuple(map(int,line.split()[2:])))
    else: print(line)
for d,ls in sorted(ledgers.items()):
    print("completed Y ledger D",d,"records",len(ls),
          "sha256",hashlib.sha256(("\n".join(ls)+"\n").encode()).hexdigest())
blob=b"".join(struct.pack("<15H",*a) for a in sorted(set(rows)))
print("kernel records",len(blob)//30,"sha256",hashlib.sha256(blob).hexdigest(),
      "uint16-LE zlib/base85",base64.b85encode(zlib.compress(blob,9)).decode())
```
