```python
import tempfile, pathlib, subprocess
p = pathlib.Path(tempfile.mkdtemp(prefix="pent_transfer_"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <tuple>
using namespace std;
using U=uint64_t;
using W=array<int,5>;
int pc(U x){return __builtin_popcountll(x);}
U bit(int i){return U(1)<<i;}
int sat(int m){return pc(m)>=3?15:m;}
W dec(int x){W w;for(int &v:w){v=x%4;x/=4;}return w;}
W canon(W w){int tab[]={-1,-1,-1,-1},n=0;for(int &v:w){if(tab[v]<0)tab[v]=n++;v=tab[v];}return w;}
W rot(W w){rotate(w.begin(),w.begin()+1,w.end());return w;}
int used(W w){int m=0;for(int c:w)m|=1<<c;return m;}
bool pr3(W w){if(pc(used(w))!=3)return false;for(int i=0;i<5;i++)if(w[i]==w[(i+1)%5])return false;return true;}
int ring(W w,int i){return (1<<w[(i+4)%5])|(1<<w[(i+1)%5]);}
int need(W w,int i,int mode){return mode==0?15:sat(ring(w,i)|(mode==1?(15^used(w)):0));}
vector<W> word,shape;
map<W,int> id;
int ids[51][3],ns,rr[64],nm[51];
using Tile=array<U,1024>;
vector<vector<Tile>> T;
U full;
U rotateSet(U x){U y=0;while(x){int i=__builtin_ctzll(x);x&=x-1;y|=bit(rr[i]);}return y;}
struct Item{U s;string w;};
vector<Item> base;
void add(vector<Item>& v,U s,string w){
    for(auto &t:v)if((t.s&s)==t.s)return;
    v.erase(remove_if(v.begin(),v.end(),[&](Item t){return (t.s&s)==s;}),v.end());
    v.push_back({s,w});
}
int main(){
    for(int x=0;x<1024;x++){W w=canon(dec(x));if(!id.count(w)){id[w]=word.size();word.push_back(w);}}
    ns=word.size();full=bit(ns)-1;
    for(int i=0;i<(int)word.size();i++){ids[i][0]=i;nm[i]=pr3(word[i])?3:1;
        for(int m=1;m<nm[i];m++)ids[i][m]=ns++;}
    for(int i=0;i<(int)word.size();i++)for(int m=0;m<nm[i];m++)rr[ids[i][m]]=ids[id[canon(rot(word[i]))]][m];
    for(int M=0;M<32;M++){
        U z=0;
        for(int t=0;t<(int)word.size();t++)for(int h=0;h<4;h++){
            W a=word[t];bool ok=M||pc(used(a))>=3;
            for(int i=0;i<5;i++)if(M>>i&1)ok &= a[i]!=h&&a[(i+1)%5]!=h&&a[i]!=a[(i+1)%5];
            if(!ok)continue;
            for(int m=0;m<nm[t];m++){bool yes=true;for(int i=0;i<5;i++)if(!(M&((1<<i)|(1<<((i+4)%5))))){
                int got=sat(ring(a,i)|(1<<h)),q=need(a,i,m);yes &= (got&q)==q;
            }if(yes)z|=bit(ids[t][m]);}
        }add(base,z,"cap"+to_string(M));
    }
    for(int x=0;x<3125;x++){W k;int n=x,sum=0;for(int &v:k){v=n%5;n/=5;sum+=v;}if(sum!=5)continue;
        W l=k;bool keep=true;for(int r=0;r<4;r++){l=rot(l);keep &= l>=k;}if(keep)shape.push_back(k);}
    sort(shape.begin(),shape.end());T.resize(shape.size(),vector<Tile>(ns));
    for(int k=0;k<(int)shape.size();k++){
        vector<array<int,3>> faces;int s=0;
        for(int i=0;i<5;i++){for(int j=0;j<shape[k][i];j++,s++)faces.push_back({i,5+s%5,5+(s+1)%5});
            faces.push_back({i,(i+1)%5,5+s%5});}
        int touched[1024]={};
        for(int M=1;M<1024;M++){int j=__builtin_ctz(M);auto f=faces[j];
            touched[M]=touched[M&(M-1)]|(1<<f[0])|(1<<f[1])|(1<<f[2]);}
        for(int t=0;t<(int)word.size();t++)for(int x=0;x<1024;x++){
            W a=word[t],b=dec(x);int u=id[canon(b)],w[10],seen[10]={},R=0;
            copy(a.begin(),a.end(),w);copy(b.begin(),b.end(),w+5);
            for(int j=0;j<10;j++){auto f=faces[j];int colors=(1<<w[f[0]])|(1<<w[f[1]])|(1<<w[f[2]]);
                if(pc(colors)==3)R|=1<<j;
                for(int v:f)for(int z:f)if(v!=z)seen[v]|=1<<w[z];}
            int d[3]={},e[3]={};
            for(int m=0;m<nm[t];m++)for(int i=0;i<5;i++)if(pc(need(a,i,m)|seen[i])<3)d[m]|=1<<i;
            for(int m=0;m<nm[u];m++)for(int i=0;i<5;i++){int q=need(b,i,m);
                if((sat(seen[5+i])&q)!=q)e[m]|=1<<(5+i);}
            for(int M=R;;M=(M-1)&R){
                int H=touched[M];U out=0;
                for(int m=0;m<nm[u];m++)if(!(e[m]&~H))out|=bit(ids[u][m]);
                for(int m=0;m<nm[t];m++)if(!(d[m]&~H))T[k][ids[t][m]][M]|=out;
                if(!M)break;
            }
        }
    }
    printf("states=%d cap minima=%zu shapes=%zu\n",ns,base.size(),shape.size());fflush(stdout);
    vector<Item> v=base;set<U> done;
    for(int round=1;round<=15;round++){
        vector<Item> old=v;long long tests=0;size_t checked=0;
        for(auto t:old){if(done.count(t.s))continue;done.insert(t.s);checked++;
            U S=t.s;
            for(int r=0;r<5;r++,S=rotateSet(S))for(int k=0;k<(int)shape.size();k++){
                Tile out{};for(U l=S;l;l&=l-1){auto &q=T[k][__builtin_ctzll(l)];for(int M=0;M<1024;M++)out[M]|=q[M];}
                string kk;for(int j:shape[k])kk+=char('0'+j);
                for(int M=0;M<1024;M++,tests++){
                    U z=out[M];if(!(z&full)){printf("no finished state; depth=%d previous=%s input_rotation=%d shape=%s M=%d output=%llx input=%llx\n",round,t.w.c_str(),r,kk.c_str(),M,(unsigned long long)z,(unsigned long long)S);return 0;}
                    bool covered=false;for(auto u:v)if((u.s&z)==u.s){covered=true;break;}
                    if(!covered){
                        string w=t.w+";r"+to_string(r)+":"+kk+"/"+to_string(M);
                        for(int h=0;h<5;h++,z=rotateSet(z))add(v,z,w+"@"+to_string(h));
                    }
                }
            }
        }
        int lo=64,hi=0;for(auto t:v){lo=min(lo,pc(t.s));hi=max(hi,pc(t.s));}
        printf("round=%d generated_from=%zu letters=%lld minima=%zu size=%d..%d\n",round,checked,tests,v.size(),lo,hi);fflush(stdout);
        if(!checked){puts("CLOSED");break;}
    }
}
'''
(p/"test.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17",str(p/"test.cpp"),"-o",str(p/"test")],check=True)
print("temporary experiment path:",p,flush=True)
subprocess.run([str(p/"test")],timeout=260,check=True)
```
