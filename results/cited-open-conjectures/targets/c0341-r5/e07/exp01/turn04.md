```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Quotient out zero-length edges before searching assignments. In the dual,
# L/9 is in the perfect matching polytope. Deleting e thus forces deletion
# of every edge in no perfect matching avoiding e. Canonicalize the resulting
# embedded positive supports, retaining parallel edges and the rotation system.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned; using U=uint64_t;
int bit(M x){return __builtin_ctz(x);}
int pop(M x){return __builtin_popcount(x);}
int rot(int d,int s=1){return d-d%3+(d%3+s)%3;}
vector<vector<int>> faces(const string&o){
    vector<vector<int>> fs; bool used[48]={};
    for(int i=0;i<int(o.size());i++)if(!used[i]){
        fs.emplace_back();int d=i;
        do{used[d]=1;fs.back().push_back(d);d=rot(o[d]);}while(d!=i);
    }return fs;
}
string primalcanon(const string&o){
    int n=o.size(),sz[48],key[48],mx=-1;
    for(auto&f:faces(o))for(int d:f)sz[d]=f.size();
    for(int i=0;i<n;i++){int a=sz[i],b=sz[int(o[i])];
        mx=max(mx,key[i]=64*max(a,b)+min(a,b));}
    string best(n,100);
    for(int r=0;r<n;r++)if(key[r]==mx)for(int s:{1,2}){
        int id[48],order[48],used=0,cmp=0;fill(id,id+n,-1);
        auto add=[&](int d){for(int k=0;k<3;k++,d=rot(d,s)){
            id[d]=used;order[used++]=d;}};
        add(r);string z(n,0);
        for(int i=0;i<n;i++){int b=o[order[i]];if(id[b]<0)add(b);z[i]=id[b];
            if(!cmp && z[i]!=best[i])cmp=z[i]<best[i]?-1:1;
            if(cmp>0)break;}
        if(cmp<0)best=z;
    }return best;
}
vector<string> catalog(){
    string ini;for(int x:{3,5,4,0,2,1})ini+=char(x);
    vector<string> cur{primalcanon(ini)};
    for(int f=3;f<10;f++){
        unordered_set<string> nxt;
        for(auto&o:cur)for(auto&side:faces(o))for(int i=0;i<int(side.size());i++)
            for(int j=i;j<int(side.size());j++){
                int a=side[i],b=side[j],x=o.size(),y=x+3,A=o[a],B=o[b];
                string z=o;z.resize(y+3);
                auto link=[&](int u,int v){z[u]=v;z[v]=u;};
                link(x+1,y+1);
                if(a==b){link(a,x);link(x+2,y);link(y+2,A);}
                else{link(a,x);link(x+2,A);link(b,y);link(y+2,B);}
                nxt.insert(primalcanon(z));
            }
        cur.assign(nxt.begin(),nxt.end());
    }return cur;
}
struct Map{
    int n,e,opp[48],suc[48],v[48],ed[48],first[24],a[24],b[24];
    M inc[10]{},all;vector<M> pm;
    Map(const string&z,bool primal=false){
        n=z.size();e=n/2;all=(1u<<e)-1;
        if(primal){
            int i=0;
            for(auto& side:faces(z)){for(int d:side){opp[d]=z[d];suc[d]=rot(opp[d]);v[d]=i;}i++;}
            if(i!=10)abort();
        }else{
            int i=0,st=0;
            for(int d=0;d<n;d++){
                opp[d]=z[d]&63;v[d]=i;
                if(z[d]&64)suc[d]=st,i++,st=d+1;else suc[d]=d+1;
            }
            if(i!=10)abort();
        }
        int j=0;
        for(int d=0;d<n;d++)if(d<opp[d]){
            int p=a[j]=v[d],q=b[j]=v[opp[d]];
            if(p==q)abort();
            first[j]=d;ed[d]=ed[opp[d]]=j;inc[p]|=1u<<j;inc[q]|=1u<<j;j++;
        }
        matching(1023,0);
    }
    void matching(M rem,M mask){
        if(!rem){pm.push_back(mask);return;}
        int p=bit(rem);
        for(M m=inc[p];m;m&=m-1){
            int j=bit(m),q=a[j]^b[j]^p;
            if(rem>>q&1)matching(rem^(1u<<p)^(1u<<q),mask|(1u<<j));
        }
    }
    string key(M keep)const{
        if(!keep)return {};
        int deg[10],adj[10]{},su[48],pr[48],n2=2*pop(keep);
        for(int i=0;i<10;i++){
            deg[i]=pop(keep&inc[i]);if(!deg[i])return {};
        }
        for(M m=keep;m;m&=m-1){int j=bit(m);adj[a[j]]|=1<<b[j];adj[b[j]]|=1<<a[j];}
        int reached=1;for(int q=1;q;q&=q-1){
            int add=adj[bit(q)]&~reached;reached|=add;q|=add;
            // Do not remove an arbitrary newly added low bit ahead of the
            // just-processed vertex; use a separate flood below.
            break;
        }
        reached=1;
        for(int q=1;q;){int p=bit(q);q&=q-1;int add=adj[p]&~reached;reached|=add;q|=add;}
        if(reached!=1023)return {};
        for(int d=0;d<n;d++)if(keep>>ed[d]&1){
            int t=suc[d];while(!(keep>>ed[t]&1))t=suc[t];su[d]=t;pr[t]=d;
        }
        int kval[48],freq[625]={},winner=-1;
        for(int d=0;d<n;d++)if(keep>>ed[d]&1){
            int k=25*deg[v[d]]+deg[v[opp[d]]];kval[d]=k;freq[k]++;
        }
        for(int d=0;d<n;d++)if(keep>>ed[d]&1){
            int k=kval[d];if(winner<0||freq[k]<freq[winner]||
                (freq[k]==freq[winner]&&k>winner))winner=k;
        }
        string best(n2,127);
        for(int r=0;r<n;r++)if((keep>>ed[r]&1)&&kval[r]==winner)
        for(auto next:{su,pr}){
            int num[48],order[48],used=0,cmp=0;bool end[48];
            fill(num,num+n,-1);
            auto add=[&](int d){
                int t=d;do{num[t]=used;order[used]=t;t=next[t];end[used++]=(t==d);}while(t!=d);
            };
            add(r);string z(n2,0);
            for(int i=0;i<n2;i++){int b=opp[order[i]];if(num[b]<0)add(b);
                z[i]=num[b]+64*end[i];if(!cmp&&z[i]!=best[i])cmp=z[i]<best[i]?-1:1;
                if(cmp>0)break;}
            if(cmp<0)best=z;
        }return best;
    }
    bool bip()const{
        int co[10];fill(co,co+10,-1);co[0]=0;
        for(int i=0;i<10;i++)for(int j=0;j<e;j++){
            if(co[a[j]]>=0)co[b[j]]=1-co[a[j]];
            else if(co[b[j]]>=0)co[a[j]]=1-co[b[j]];
        }
        for(int j=0;j<e;j++)if(co[a[j]]==co[b[j]])return false;
        return true;
    }
    // Count exact positive length vectors at small support sizes.
    int ord[10],pos[10],r[10],x[24],to[24];vector<int> out[10];
    vector<pair<M,int>> tests; U ndeg=0,ngood=0;
    void enumerate(){
        int seen=0;
        for(int i=0;i<10;i++){
            int p=-1,score=10000;
            for(int h=0;h<10;h++)if(!(seen>>h&1)){
                int k=0;for(M m=inc[h];m;m&=m-1){
                    int j=bit(m),q=h^a[j]^b[j];k+=!(seen>>q&1);
                }
                int t=k*32-pop(inc[h]);if(t<score)score=t,p=h;
            }
            ord[i]=p;pos[p]=i;seen|=1<<p;r[p]=9-pop(inc[p]);if(r[p]<0)return;
        }
        for(int j=0;j<e;j++){int p=a[j],q=b[j];if(pos[p]>pos[q])swap(p,q);
            out[pos[p]].push_back(j);to[j]=q;}
        for(int s=0;s<1024;s++){
            int k=pop(s);if(k!=3&&(k!=5||!(s&1)))continue;
            M m=0;for(int j=0;j<e;j++)if((s>>a[j]&1)&&(s>>b[j]&1))m|=1u<<j;
            // Throw out tests implied by a small vertex cover.
            bool redundant=false;
            for(int h=s;h;h=(h-1)&s)if(pop(h)==k/2){
                M hit=0;for(int z=h;z;z&=z-1)hit|=inc[bit(z)];
                if(!(m&~hit)){redundant=true;break;}
            }
            if(!redundant)tests.emplace_back(m,k==3?9:18);
        }
        gen(0,0,r[ord[0]]);
    }
    void gen(int i,int h,int left){
        if(i==10){
            ndeg++;
            for(auto [m,bound]:tests){
                int t=0;for(;m;m&=m-1)t+=x[bit(m)];if(t>bound)return;
            }
            ngood++;return;
        }
        if(h==int(out[i].size())){
            if(!left)gen(i+1,0,i==9?0:r[ord[i+1]]);return;
        }
        int j=out[i][h],p=to[j],hi=min(left,r[p]),lo=h+1==int(out[i].size())?left:0;
        for(int l=lo;l<=hi;l++){x[j]=l+1;r[p]-=l;gen(i,h+1,left-l);r[p]+=l;}
    }
};
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    unordered_set<string> layer[25];auto cat=catalog();if(cat.size()!=14468)abort();
    int disc=0;
    for(auto&z:cat){Map g(z,true);M m=0;for(M t:g.pm)m|=t;
        string k=g.key(m);if(k.empty())disc++;else layer[k.size()/2].insert(k);}
    cout<<"cores whose union of perfect matchings is disconnected/empty: "<<disc
        <<"; connected root support types by edge count:";
    for(int e=10;e<=24;e++)if(layer[e].size())cout<<" "<<e<<":"<<layer[e].size();
    cout<<endl;
    U total=0,totalgood=0;
    for(int e=24;e>=10;e--){
        U bp=0,small=0,nonempty=0,nd=0,ng=0;int done=0;
        for(auto&z:layer[e]){
            Map g(z);M uni=0;for(M m:g.pm)uni|=m;if(uni!=g.all)abort();
            bp+=g.bip();small+=(g.pm.size()<=3);
            // If at most 3 matchings span this support, a convex combination
            // of total mass 9 has a coefficient >=3. Subtract two copies;
            // at mass 7 another coefficient is >=7/3. The mass-5 residual
            // is three-colorable and the two peels lift it to (7:3).
            if(e<=14){g.enumerate();nd+=g.ndeg;ng+=g.ngood;nonempty+=(g.ngood>0);}
            M closure[24]={};
            for(M m:g.pm)for(M h=g.all^m;h;h&=h-1)closure[bit(h)]|=m;
            sort(closure,closure+e);M prev=0;
            for(int j=0;j<e;j++)if(closure[j]!=prev){
                prev=closure[j];auto k=g.key(prev);
                if(!k.empty())layer[k.size()/2].insert(k);
            }
            done++;
            if((done%256)==0 && sec()>245){
                cout<<"stopped in e="<<e<<" after "<<done<<"/"<<layer[e].size()<<endl;return 0;
            }
        }
        cout<<"edges "<<e<<" supports "<<done<<" bipartite "<<bp
            <<" with <=3 matchings "<<small;
        if(e<=14)cout<<" positive degree solutions "<<nd<<" admissible "<<ng<<" nonempty "<<nonempty;
        cout<<endl;total+=done;totalgood+=ng;
        unordered_set<string>().swap(layer[e]);
    }
    cout<<"all connected matching-covered supports "<<total
        <<"; admissible positive rows on <=14 edges "<<totalgood<<endl;
}
'''
with TemporaryDirectory(prefix="support9_",dir=".") as d:
    p=Path(d).resolve()
    (p/"s.cpp").write_text(src)
    q=subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","s.cpp","-o","s"],
                     cwd=p,capture_output=True,text=True)
    assert q.returncode==0,q.stderr
    subprocess.run([str(p/"s")],cwd=p,timeout=269,check=True)
```
