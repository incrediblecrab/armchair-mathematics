```python
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import base64, struct, subprocess, zlib

# Replayable branch: R reduces by internal folds to a kernel of order <=13.
# This includes every order-13 R, but makes NO assumption that larger R fold.
blob=zlib.decompress(base64.b85decode(
    "c-l40y$-=p7>DtHkG`Dq64BFEkV+HNxebG%qmM4NNh}Sk*<vu`1|$+Oikq-<3$>ZeRG5Exo=Jf!tVd+n@l*rh8ateDLxw$(=E~MFMW?Y0BN>T-ijj#FCt7K4`+RhrU>Oc&jKrRbCl((emjj>8SGshUiTw~W>o2>XM75#Jo0;{(nW)A7g_WyvLHw2U({xHb#oDut>g!H`a8o<TD{dmQ_GPMbb6fr2Vtb6#n&X8x{^=@x"))
assert sha256(blob).hexdigest()=="92eca2d61e8f1a39df6423c687f1c25124325128fd8e84702470cc4584dc1bb6"
seeds=[
(162,261,522,148,296,529,896,73,82,100),
(354,1541,2314,596,1320,2577,3081,3840,149,170,210,228),
(674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106),
(674,2309,1546,2196,808,3089,3968,329,1234,85,356,106),
(1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
(682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
*struct.iter_unpack("<13H",blob)]
src=r'''
#include <algorithm>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using A=vector<int>;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
int deg(const A&a){int d=0;for(int s:a)d=max(d,pc(s));return d;}
A add(A a,int s){int n=a.size();EACH(i,s)a[i]|=bit(n);a.push_back(s);return a;}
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
using Cells=vector<vector<int>>;
A canon(const A&a,Cells p){
    int n=a.size();
    for(;;){
        int col[24]={};
        for(int i=0;i<int(p.size());i++)for(int j:p[i])col[j]=i+1;
        Cells r;
        for(auto& c:p){
            if(c.size()==1){r.push_back(c);continue;}
            map<vector<int>,vector<int>> bins;
            for(int i:c){vector<int> t;EACH(j,a[i])t.push_back(col[j]);
                sort(t.begin(),t.end());bins[t].push_back(i);}
            for(auto& kv:bins)r.push_back(kv.second);
        }
        if(r.size()==p.size())break;
        p=move(r);
    }
    int at=-1;
    for(int i=0;i<int(p.size());i++)if(p[i].size()>1 &&
        (at<0 || p[i].size()<p[at].size()))at=i;
    if(at<0){A out(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(a[p[i][0]]&bit(p[j][0]))out[i]|=bit(j);return out;}
    int tried=0;A best;
    for(int t:p[at]){
        bool twin=false;EACH(j,tried)if(!((a[t]^a[j])&~(bit(t)|bit(j))))twin=true;
        if(twin)continue;tried|=bit(t);
        Cells r=p;auto& c=r[at];c.erase(find(c.begin(),c.end(),t));r.insert(r.begin()+at,{t});
        A s=canon(a,move(r));if(best.empty()||s<best)best=move(s);
    }return best;
}
A key(const A&a){A p(a.size());iota(p.begin(),p.end(),0);return canon(a,{p});}
bool tough(const A&a,int m){
    int n=a.size(),F=bit(m)-1,T[22][22],U[22][22],V[22][22];A N=a;
    for(int i=0;i<n;i++)N[i]|=bit(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(T[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=T[i][j],w=s;
            EACH(b,s)w|=a[b];U[i][j]=U[j][i]=w&F;}
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){int s=F;
            EACH(b,N[i])s&=U[b][j];V[i][j]=s;}
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=T[i][j];
            EACH(b,N[j])s&=V[i][b];if(!s)return false;
            ch|=s!=T[i][j];T[i][j]=T[j][i]=s;}
        if(!ch)return true;
    }
}
set<A> grow(const set<A>& old,int cap){
    set<A> out;
    for(auto& a:old){
        if(deg(a)>cap)continue;
        int n=a.size(),avail=0;for(int i=0;i<n;i++)if(pc(a[i])<cap)avail|=bit(i);
        set<int> all;
        for(int j=0;j<n;j++){int s=(a[j]|bit(j))&avail;
            for(int q=s;q;q=(q-1)&s)if(pc(q)<=cap)all.insert(q);}
        for(int s:all){A b=add(a,s);if(!bad(b,n))out.insert(key(b));}
    }return out;
}
struct Rel{int d[2]={100,100};};
struct Counts{int checked=0,impossiblefold=0,access=0;long long multis=0;};
map<pair<int,int>,Counts> counts;
struct Audit{
    const A&a;int m,cap,d,q,id;A ms{0},load,pre;
    vector<vector<Rel>> rel;vector<pair<int,int>> weak;
    Audit(const A&base,int ID):a(base),m(a.size()),cap(21-m),id(ID){
        int avail=0;
        for(int i=0;i<m;i++){
            if(pc(a[i])<cap)avail|=bit(i);
            for(int j=0;j<m;j++)if(i!=j && !(a[i]&~(a[j]|bit(j))))weak.emplace_back(i,j);
        }
        bool impossible=false;
        for(auto [i,j]:weak)if(pc(a[i])>=cap)impossible=true;
        if(!impossible){
            for(int s=avail;s;s=(s-1)&avail){
                if(pc(s)>=cap)continue;
                A b=add(a,s);
                if(path(b,m,bit(m),4)||bad(b,m))continue;
                if(tough(add(b,bit(m)),m)){
                    if(!path(b,m,bit(m),3)){cerr<<"no rooted P4";exit(2);}
                    ms.push_back(s);
                }
            }
        }
        sort(ms.begin(),ms.end());
        int k=ms.size();rel.assign(k,vector<Rel>(k));
        if(k>1)for(int i=0;i<k;i++)for(int j=i;j<k;j++)for(int e:{0,1}){
            A b=add(add(a,ms[i]),ms[j]|(e<<m));A h=add(b,3<<m);
            int D=deg(h);if(D>cap||bad(b,m+1)||bad(h,m+2))continue;
            if((i||j)&&!tough(h,m))continue;
            rel[i][j].d[e]=rel[j][i].d[e]=D;
        }
        load.resize(m);for(int i=0;i<m;i++)load[i]=pc(a[i]);
        for(d=cap;d>=max(5,deg(a));d--)for(q=cap-d;q>=0;q--)if(q!=1){
            auto& c=counts[{d,q}];c.checked++;
            if(any_of(weak.begin(),weak.end(),[&](auto w){return load[w.first]>=d;})){
                c.impossiblefold++;continue;
            }
            if(k==1)continue;c.access++;
            dfs(0);
        }
    }
    void dfs(int lo){
        if(int(pre.size())==d){
            int z=count(pre.begin(),pre.end(),0);if(z==d)return;
            for(int i=0;i<d;i++){
                int k=pre[i];
                if(k && 1+pc(ms[k])+z+(z?2:0)>d)return;
                bool ok=false;
                for(int j=0;j<d;j++)if(i!=j && bool(k)==bool(pre[j]) &&
                    rel[k][pre[j]].d[0]<=d)ok=true;
                if(!ok)return;
            }
            for(auto [i,j]:weak){bool ok=false;for(int k:pre)
                if((ms[k]&bit(i))&&!(ms[k]&bit(j)))ok=true;if(!ok)return;}
            counts[{d,q}].multis++;
            cout<<"OPEN "<<m<<" "<<id<<" "<<d<<" "<<q;
            for(int s:a)cout<<" "<<s;for(int k:pre)cout<<" "<<ms[k];cout<<"\n";
            return;
        }
        for(int k=lo;k<int(ms.size());k++){
            int s=ms[k];if((!q&&!s)||pc(s)+1>d)continue;
            bool ok=true;EACH(i,s)if(load[i]>=d)ok=false;
            for(int t:pre)if(min(rel[t][k].d[0],rel[t][k].d[1])>d ||
                (bool(k)!=bool(t) && rel[t][k].d[1]>d))ok=false;
            if(!ok)continue;
            EACH(i,s)load[i]++;pre.push_back(k);dfs(k);pre.pop_back();EACH(i,s)load[i]--;
        }
    }
};
auto start=chrono::steady_clock::now();
int main(){
    cout.setf(ios::unitbuf);int n;map<int,set<A>> seed;
    while(cin>>n){A a(n);for(int& s:a)cin>>s;seed[n].insert(key(a));}
    set<A> level;
    for(int m=10;m<=16;m++){
        level=grow(level,min(8,21-m));level.insert(seed[m].begin(),seed[m].end());
        cout<<"INVENTORY "<<m<<" "<<level.size()<<" new_kernel_seeds="<<seed[m].size()<<"\n";
        if(m<13)continue;int id=0;counts.clear();
        for(auto& a:level){
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>239){
                cout<<"PARTIAL m="<<m<<" first unprocessed lex-row id="<<id<<" of "<<level.size()<<"\n";return 0;}
            Audit h(a,id++);
        }
        for(auto kv:counts){auto [d,q]=kv.first;auto c=kv.second;
            cout<<"DONE m,d,q="<<m<<","<<d<<","<<q<<" checked="<<c.checked
                <<" saturated_fold="<<c.impossiblefold<<" cap_access="<<c.access
                <<" open_multisets="<<c.multis<<"\n";}
    }
    cout<<"END folds-to-order-at-most-13 branch\n";
}
'''
with TemporaryDirectory() as td:
    exe=str(Path(td)/"attachments")
    subprocess.run(["g++","-x","c++","-O3","-std=c++17","-o",exe,"-"],
                   input=src,text=True,check=True)
    p=subprocess.run([exe],input="\n".join(" ".join(map(str,(len(a),*a))) for a in seeds),
                     stdout=subprocess.PIPE,text=True,timeout=265,check=True)
lines=p.stdout.splitlines()
for line in lines:
    if not line.startswith("OPEN "): print(line)
live=[line for line in lines if line.startswith("OPEN ")]
print("open multiset records",len(live))
if live:
    packet="\n".join(live).encode()
    print("first",live[0],"last",live[-1],"records SHA256",sha256(packet).hexdigest())
    enc=base64.b85encode(zlib.compress(packet,9))
    if len(enc)<=6000: print("all open records zlib/base85",enc.decode())
    else: print("Replay the block to recover all records; these branches are NOT excluded.")
```
