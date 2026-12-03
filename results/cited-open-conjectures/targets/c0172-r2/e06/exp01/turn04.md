```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,5>;
using Row=array<U,1024>;
using Table=vector<Row>;
int pc(U x){return __builtin_popcountll(x);}
int low(U x){return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
int sat(int m){return pc(m)>=3?15:m;}
W canon(W w){
    int p[4]={-1,-1,-1,-1},n=0;
    for(int &c:w){if(p[c]<0)p[c]=n++;c=p[c];}
    return w;
}
W rot(W w){rotate(w.begin(),w.begin()+1,w.end());return w;}
W rev(W w){reverse(w.begin(),w.end());return w;}
int palette(W w){int q=0;for(int c:w)q|=1<<c;return q;}
int sides(W w,int i){return (1<<w[(i+4)%5])|(1<<w[(i+1)%5]);}
bool p3(W w){
    if(pc(palette(w))!=3)return false;
    for(int i=0;i<5;i++)if(w[i]==w[(i+1)%5])return false;
    return true;
}
int demand(W w,int i,int m){
    if(m==0)return 15;
    return sat(sides(w,i)|(m==1?(15^palette(w)):0));
}
vector<W> all,words,shapes;
map<W,int> indexof;
int modeid[51][3],modes[51],ns,rotid[64],revid[64];
U complete;
vector<Table> tables;
U perm(U s,const int *p){U z=0;for(;s;s&=s-1)z|=bit(p[low(s)]);return z;}
bool covers(U s,const vector<U>& f){
    for(U q:f)if((s&q)==q)return true;
    return false;
}
void insertmin(vector<U>& f,U s){
    if(covers(s,f))return;
    f.erase(remove_if(f.begin(),f.end(),[&](U q){return (q&s)==s;}),f.end());
    f.push_back(s);
}
Table build(W k){
    Table T(ns,Row{});
    vector<array<int,3>> faces;
    int n=0;
    for(int i=0;i<5;i++){
        for(int j=0;j<k[i];j++,n++)faces.push_back({i,5+n%5,5+(n+1)%5});
        faces.push_back({i,(i+1)%5,5+n%5});
    }
    int adj[10]={},touch[1024]={};
    for(int j=0;j<10;j++){
        int vertices=0;for(int v:faces[j])vertices|=1<<v;
        touch[1<<j]=vertices;
        for(int v:faces[j])adj[v]|=vertices^(1<<v);
    }
    for(int M=1;M<1024;M++)touch[M]=touch[M&-M]|touch[M&(M-1)];
    for(int t=0;t<51;t++){
        W a=words[t];int prior[3][5]={};
        for(int m=0;m<modes[t];m++)for(int i=0;i<5;i++)prior[m][i]=demand(a,i,m);
        for(W b:all){
            int u=indexof.at(canon(b)),w[10],seen[10]={},R=0;
            copy(a.begin(),a.end(),w);copy(b.begin(),b.end(),w+5);
            for(int i=0;i<10;i++)
                for(int l=adj[i];l;l&=l-1)seen[i]|=1<<w[low(l)];
            for(int j=0;j<10;j++){
                auto [i,l,h]=faces[j];
                if(w[i]!=w[l] && w[l]!=w[h] && w[h]!=w[i])R|=1<<j;
            }
            int fail[3]={},shortfall[3]={};
            for(int m=0;m<modes[t];m++)for(int i=0;i<5;i++)
                if(pc(prior[m][i]|seen[i])<3)fail[m]|=1<<i;
            for(int m=0;m<modes[u];m++)for(int i=0;i<5;i++){
                int q=demand(b,i,m);
                if((q&sat(seen[5+i]))!=q)shortfall[m]|=1<<(5+i);
            }
            for(int M=R;;M=(M-1)&R){
                U out=0;
                for(int m=0;m<modes[u];m++)
                    if(!(shortfall[m]&~touch[M]))out|=bit(modeid[u][m]);
                for(int m=0;m<modes[t];m++)
                    if(!(fail[m]&~touch[M]))T[modeid[t][m]][M]|=out;
                if(!M)break;
            }
        }
    }
    return T;
}
Row image(U s,const Table& T){
    Row out{};
    for(;s;s&=s-1){const Row &r=T[low(s)];for(int j=0;j<1024;j++)out[j]|=r[j];}
    return out;
}
int main(){
    set<W> classes;
    for(int j=0;j<1024;j++){
        int x=j;W w;for(int &c:w){c=x%4;x/=4;}
        all.push_back(w);classes.insert(canon(w));
    }
    words.assign(classes.begin(),classes.end());if(words.size()!=51)return 1;
    ns=51;complete=bit(51)-1;
    for(int t=0;t<51;t++){
        W w=words[t];indexof[w]=t;modeid[t][0]=t;modes[t]=p3(w)?3:1;
        for(int m=1;m<modes[t];m++)modeid[t][m]=ns++;
    }
    for(int t=0;t<51;t++)for(int m=0;m<modes[t];m++){
        rotid[modeid[t][m]]=modeid[indexof.at(canon(rot(words[t])))][m];
        revid[modeid[t][m]]=modeid[indexof.at(canon(rev(words[t])))][m];
    }
    vector<U> caps,minima;
    for(int M=0;M<32;M++){
        U z=0;
        for(int t=0;t<51;t++)for(int h=0;h<4;h++){
            W a=words[t];int R=0;
            for(int i=0;i<5;i++)
                if(a[i]!=a[(i+1)%5] && h!=a[i] && h!=a[(i+1)%5])R|=1<<i;
            if((M&~R)||(!M&&pc(palette(a))<3))continue;
            for(int m=0;m<modes[t];m++){
                bool ok=true;
                for(int i=0;i<5;i++){
                    int got=(M&((1<<i)|(1<<((i+4)%5))))?15:sat(sides(a,i)|(1<<h));
                    int q=demand(a,i,m);ok &= (got&q)==q;
                }
                if(ok)z|=bit(modeid[t][m]);
            }
        }
        caps.push_back(z);insertmin(minima,z);
    }
    for(int j=0;j<3125;j++){
        int x=j,sum=0;W k;for(int &v:k){v=x%5;x/=5;sum+=v;}
        if(sum!=5)continue;
        W l=k;bool keep=true;for(int r=1;r<5;r++){l=rot(l);keep &= k<=l;}
        if(keep)shapes.push_back(k);
    }
    sort(shapes.begin(),shapes.end());
    for(W k:shapes)tables.push_back(build(k));
    printf("states=%d cap minima=%zu shape representatives=%zu\n",ns,minima.size(),shapes.size());
    set<U> done;
    for(;;){
        vector<U> old=minima;int count=0;
        for(U s:old)if(done.insert(s).second){
            count++;
            for(const auto& T:tables)for(U z:image(s,T)){
                if(!(z&complete)){puts("restricted image has no complete state");return 2;}
                if(!covers(z,minima))
                    for(int i=0;i<5;i++,z=perm(z,rotid))insertmin(minima,z);
            }
        }
        printf("expanded=%d frontier=%zu\n",count,minima.size());fflush(stdout);
        if(!count)break;
    }
    set<U> members(minima.begin(),minima.end()),reps;
    long long edges=0;int lo=64,hi=0,imagefinish=64,szlo=64,szhi=0;
    for(U z:caps)if(!covers(z,minima)||!(z&complete))return 3;
    for(U s:minima){
        U q=s,rep=s;
        for(int r=0;r<5;r++,q=perm(q,rotid)){
            U b=perm(q,revid);rep=min(rep,min(q,b));
            if(!members.count(q)||!members.count(b))return 4;
        }
        reps.insert(rep);lo=min(lo,pc(s&complete));hi=max(hi,pc(s&complete));
        szlo=min(szlo,pc(s));szhi=max(szhi,pc(s));
        for(const auto& T:tables)for(U z:image(s,T)){
            if(!covers(z,minima)||!(z&complete))return 5;
            imagefinish=min(imagefinish,pc(z&complete));edges++;
        }
    }
    printf("AUDITED: caps=%zu transitions=%lld frontier=%zu sizes=%d..%d complete=%d..%d image_complete_min=%d D5_orbits=%zu\n",
           caps.size(),edges,minima.size(),szlo,szhi,lo,hi,imagefinish,reps.size());
    for(U h:reps)printf("rep %016llx\n",(unsigned long long)h);
    U common=bit(ns)-1;for(U s:caps)common&=s;
    for(;;){
        U next=common;int worst=64;
        for(const auto& T:tables)for(U z:image(common,T)){
            worst=min(worst,pc(z&complete));
            for(int j=0;j<5;j++,z=perm(z,rotid))next&=z;
        }
        printf("common-kernel states %d -> %d; minimum finished image %d\n",pc(common),pc(next),worst);
        if(common==next)break;
        common=next;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="pent_verify_") as d:
    p = Path(d)
    (p/"check.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"check.cpp"),"-o",str(p/"check")],check=True)
    subprocess.run([str(p/"check")],check=True,timeout=265)
```
