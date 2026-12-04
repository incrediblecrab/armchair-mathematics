```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import base64, hashlib, struct, subprocess, zlib
import networkx as nx

# Remaining order-22 degree-7 branch: |R|=14. The fold-to-<=13
# cases were exhausted on turn 8. Inventory irreducible R of order 14.
# D denotes degree INSIDE R, not the degree of the parked vertex in G.
atlas=[]
for aid,H in enumerate(nx.graph_atlas_g()):
    if 6 <= len(H) <= 7:
        atlas.append(" ".join(map(str,[aid,len(H),
                         *(sum(1<<j for j in H[i]) for i in range(len(H)))])))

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
using A=array<int,16>;using L=vector<int>;
const int m=14,F=(1<<m)-1;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
void edge(A&a,int i,int j){a[i]^=bit(j);a[j]^=bit(i);}
void add(A&a,int i,int s){EACH(j,s)edge(a,i,j);}
int spread(const A&a,int s){int q=s;EACH(i,s)q|=a[i];return q;}
int component(const A&a,int s,int domain){
    for(;;){int q=spread(a,s)&domain;if(q==s)return s;s=q;}
}
bool path(const A&a,int u,int f,int l){
    if(l==1)return a[u]&~f;
    EACH(i,a[u]&~f)if(path(a,i,f|a[u]|bit(u),l-1))return true;
    return false;
}
bool bad(const A&a,int u){
    if(path(a,u,bit(u),5))return true;
    EACH(b,a[u]){
        if(path(a,u,a[b]|bit(b),4))return true;
        EACH(c,a[b]&~(a[u]|bit(u)))
            if(path(a,u,a[c]|bit(c)|a[b]|bit(b),3))return true;
    }return false;
}
bool pfree(const A&a,int n){for(int i=0;i<n;i++)if(bad(a,i))return false;return true;}
bool one(const A&cop,const A&rob,int n,int f){
    int t[16],u[16];for(int i=0;i<n;i++)if(!(t[i]=f&~(cop[i]|bit(i))))return false;
    for(;;){
        for(int i=0;i<n;i++)u[i]=spread(rob,t[i]);
        bool ch=false;
        for(int i=0;i<n;i++){
            int s=t[i];EACH(j,cop[i]|bit(i))s&=u[j];
            if(!s)return false;ch|=s!=t[i];t[i]=s;
        }if(!ch)return true;
    }
}
bool two(const A&a,const A&rob){
    int t[m][m],u[m][m],w[m][m];A N=a;
    for(int i=0;i<m;i++)N[i]|=bit(i);
    for(int i=0;i<m;i++)for(int j=i;j<m;j++)
        if(!(t[j][i]=t[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<m;i++)for(int j=i;j<m;j++)u[i][j]=u[j][i]=spread(rob,t[i][j]);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            int s=F;EACH(k,N[i])s&=u[k][j];w[i][j]=s;}
        bool ch=false;
        for(int i=0;i<m;i++)for(int j=i;j<m;j++){
            int s=t[i][j];EACH(k,N[j])s&=w[i][k];if(!s)return false;
            ch|=s!=t[i][j];t[i][j]=t[j][i]=s;}
        if(!ch)return true;
    }
}
// Uncolored canonical form, used only to merge exactly isomorphic graphs.
using Cells=vector<L>;
L canon(const A&a,Cells p){
    int n=0;for(auto&c:p)n+=c.size();
    for(;;){
        int col[16]={};for(int i=0;i<int(p.size());i++)for(int j:p[i])col[j]=i+1;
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
struct Y{int id,n;A a{};};
int D,h,hard,rel[256][256],tr[8],load[8],id;
A a;L masks;vector<L> maps;
long long visits,multis,relaxed,leaves,tough,edgevis;
set<L> kernels;
auto start=chrono::steady_clock::now();bool stopped=false;
bool due(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>240;}
bool ticks(){
    if((++visits&4095)==0&&due())stopped=true;return stopped;
}
void autom(int i,int used,L&p){
    if(maps.size()>=60)return; // A subset of the symmetries is safe.
    if(i==h){
        if(!used)return;
        L f(bit(h));for(int s=1;s<bit(h);s++)f[s]=f[s&(s-1)]|bit(p[__builtin_ctz(s)]);
        if(f[hard]==hard)maps.push_back(move(f));return;
    }
    for(int j=0;j<h;j++)if(!(used&bit(j)) && pc(a[i])==pc(a[j]) &&
        bool(hard&bit(i))==bool(hard&bit(j))){
        bool ok=true;for(int k=0;k<i;k++)if(bool(a[i]&bit(k))!=bool(a[j]&bit(p[k])))ok=false;
        if(ok){p[i]=j;autom(i+1,used|bit(j),p);}
    }
}
// Every completion is easier for the robber than the exact game only
// in the relaxation: guaranteed cop moves versus possible robber moves.
bool park(const A&lo,const A&hi,int i){
    int dom=F&~(lo[i]|bit(i));
    while(dom){
        int s=component(hi,dom&-dom,dom);dom^=s;
        if(pc(s)>=4 && one(lo,hi,m,s))return true;
    }return false;
}
bool possible(const A&lo,const A&hi){
    for(int i=0;i<m;i++){
        if(pc(lo[i])>D)return false;
        for(int j=0;j<m;j++)if(i!=j && !(hi[i]&~(lo[j]|bit(j))))return false;
    }return true;
}
void edges(A&lo,A&hi,int k){
    if(ticks())return;edgevis++;
    if(k==D){
        if(!possible(lo,lo))return;
        leaves++;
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
                if(!bad(b,i)&&one(lo,hi,m,hard) &&
                   (k+2!=D||two(lo,hi)))edges(lo,hi,k+1);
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
        for(int j=0;j<D;j++)for(int l=0;l<j;l++)
            if(rel[tr[j]][tr[l]]==3 && pc(lo[h+1+j])<D && pc(lo[h+1+l])<D)
                edge(hi,h+1+j,h+1+l);
        if(!possible(lo,hi))return;
        multis++;
        if(!one(lo,hi,m,hard))return;
        for(int i=0;i<h;i++)if(!park(lo,hi,i))return;
        if(!two(lo,hi))return;
        relaxed++;edges(lo,hi,0);return;
    }
    for(int j=lb;j<int(masks.size());j++){
        int s=masks[j];bool ok=true;EACH(i,s)if(load[i]>=D)ok=false;
        for(int l=0;l<k;l++)if(!rel[s][tr[l]])ok=false;
        if(!ok)continue;tr[k]=s;
        for(auto& f:maps){
            int t[8];for(int i=0;i<=k;i++)t[i]=f[tr[i]];
            sort(t,t+k+1);
            if(lexicographical_compare(t,t+k+1,tr,tr+k+1)){ok=false;break;}
        }
        if(!ok)continue;
        EACH(i,s)load[i]++;multi(k+1,j);EACH(i,s)load[i]--;
        if(stopped)return;
    }
}
void process(const Y&y){
    a=y.a;int f=bit(h)-1;
    for(int i=0;i<h;i++)if(!(load[i]=pc(a[i]))||load[i]>D)return;
    if(!pfree(a,h))return;
    while(f){
        hard=component(a,f&-f,f);f^=hard;
        if(pc(hard)<4||!one(a,a,h,hard))continue;
        // An actual robber avoiding a must select ONE component, fixed
        // before any further moves. Enumerate rather than merge choices.
        masks.clear();maps.clear();L p(h);autom(0,0,p);
        for(int s=1;s<bit(h);s++)if(pc(s)<D){
            bool ok=true;EACH(i,s)if(load[i]>=D)ok=false;
            if(!ok)continue;
            A c=a;add(c,h+1,bit(h)|s);
            if(!bad(c,h+1)&&!bad(c,h)&&one(c,c,h+2,hard))masks.push_back(s);
        }
        for(int s:masks)for(int t:masks)if(t>=s){
            int flags=0;bool ok=true;EACH(i,s&t)if(load[i]+2>D)ok=false;
            if(ok)for(int e=0;e<2;e++){
                if(1+e+max(pc(s),pc(t))>D)continue;
                A c=a;add(c,h+1,bit(h)|s);add(c,h+2,bit(h)|t|(e<<(h+1)));
                if(!bad(c,h+2)&&one(c,c,h+3,hard))flags|=bit(e);
            }rel[s][t]=rel[t][s]=flags;
        }
        multi(0,0);if(stopped)return;
    }
}
int main(){
    cout.setf(ios::unitbuf);vector<Y> atlas;int n,aid;
    while(cin>>aid>>n){Y y{aid,n};for(int i=0;i<n;i++)cin>>y.a[i];atlas.push_back(y);}
    for(D:{5,6,7}){
        h=m-1-D;vector<Y> ys;
        if(h<=7){for(auto y:atlas)if(y.n==h)ys.push_back(y);}
        else {
            // Complete order-eight Y generator, including disconnected Y:
            // delete any vertex to get an atlas graph, then put it back.
            set<L> seen;
            for(auto y:atlas)if(y.n==7&&pfree(y.a,7)){
                int avail=0;bool ok=true;for(int i=0;i<7;i++){
                    if(pc(y.a[i])>D)ok=false;if(pc(y.a[i])<D)avail|=bit(i);}
                if(!ok)continue;
                for(int s=avail;s;s=(s-1)&avail)if(pc(s)<=D){
                    A c=y.a;add(c,7,s);bool good=true;
                    for(int i=0;i<8;i++)if(!c[i])good=false;
                    if(good&&!bad(c,7))seen.insert(key(c,8));
                }
            }
            for(auto&r:seen){Y y{int(ys.size()),8};copy(r.begin(),r.end(),y.a.begin());ys.push_back(y);}
        }
        int done=0;visits=multis=relaxed=leaves=tough=edgevis=0;kernels.clear();
        for(auto&y:ys){
            auto old=tough,ml=multis,rl=relaxed,lv=leaves;id=y.id;
            process(y);
            if(stopped||due()){
                cout<<"PARTIAL D="<<D<<" complete_Y="<<done<<"/"<<ys.size()
                    <<" first_incomplete_id="<<id<<" rows";for(int i=0;i<h;i++)cout<<" "<<y.a[i];
                cout<<"\n";break;
            }
            cout<<"L "<<D<<" "<<id<<" "<<multis-ml<<" "<<relaxed-rl<<" "<<leaves-lv<<" "<<tough-old<<"\n";
            done++;
        }
        for(auto&r:kernels){cout<<"K "<<D;for(int s:r)cout<<" "<<s;cout<<"\n";}
        if(done!=int(ys.size()))return 0;
        cout<<"DONE m=14 D="<<D<<" Y="<<done<<" multisets="<<multis<<" relaxed="<<relaxed
            <<" edge_prefixes="<<edgevis<<" leaves="<<leaves<<" resistant_presentations="<<tough
            <<" distinct="<<kernels.size()<<"\n";
    }cout<<"END irreducible-m14 inventory\n";
}
'''
with TemporaryDirectory() as td:
    exe=str(Path(td)/"kern14")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src,text=True,check=True)
    p=subprocess.run([exe],input="\n".join(atlas),stdout=subprocess.PIPE,
                     text=True,check=True,timeout=265)
ledgers={}
rows=[]
for line in p.stdout.splitlines():
    if line.startswith("L "):
        ledgers.setdefault(int(line.split()[1]),[]).append(line)
    elif line.startswith("K "):
        rows.append(tuple(map(int,line.split()[2:])))
    else:
        print(line)
for d,ls in sorted(ledgers.items()):
    print("completed Y ledger D",d,"records",len(ls),"fields D,id,multis,relaxed,leaves,tough",
          "SHA256",hashlib.sha256(("\n".join(ls)+"\n").encode()).hexdigest())
blob=b"".join(struct.pack("<14H",*a) for a in sorted(set(rows)))
print("kernel records",len(blob)//28,"by D",dict(Counter(max(map(int.bit_count,a)) for a in set(rows))),
      "SHA256",hashlib.sha256(blob).hexdigest(),
      "uint16-LE zlib/base85",base64.b85encode(zlib.compress(blob,9)).decode())
```
