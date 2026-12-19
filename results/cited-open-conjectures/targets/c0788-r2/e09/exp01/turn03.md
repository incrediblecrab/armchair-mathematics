```python
import base64, json, math, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

# Rebuild from the block totals in this run; do not rely on the previous /tmp.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using ll=long long;
using U=uint64_t;
struct D {alignas(64) int a[16][16]{};};
struct B {int a[16][5]{};};
struct Ty {vector<array<int,3>> ord; int r[16]{},n;};
vector<Ty> ts[30];
int cb[30][30],Y[5][3],q[5],ds[5];
int orbit5(){
    int stabilizer=0;
    for(int a=1;a<5;a++)for(int b=0;b<5;b++){
        int cmp=0;
        for(int j=0;j<5&&!cmp;j++)cmp=q[(a*j+b)%5]-q[j];
        if(cmp<0)return 0;
        stabilizer+=cmp==0;
    }
    return 20/stabilizer;
}
void init(){
    for(int n=0;n<30;n++){cb[n][0]=cb[n][n]=1;for(int k=1;k<n;k++)cb[n][k]=cb[n-1][k-1]+cb[n-1][k];}
    for(int a=0;a<=14;a++)for(int b=a;b<=14;b++)for(int c=b;c<=14;c++){
        int n=a+b+c;if(n>29)continue;
        Ty t{};t.n=n;array<int,3> v={a,b,c};
        do{t.ord.push_back(v);}while(next_permutation(v.begin(),v.end()));
        int m[16][3]{};
        for(int i=0;i<=a;i++)for(int j=0;j<=b&&i+j<=15;j++)
        for(int k=0;k<=c&&i+j+k<=15;k++)m[i+j+k][(j+2*k)%3]+=cb[a][i]*cb[b][j]*cb[c][k];
        for(int k=0;k<=15;k++)t.r[k]=cb[n][k]-3*min({m[k][0],m[k][1],m[k][2]});
        ts[n].push_back(t);
    }
    for(int j=0;j<5;j++)for(int t=0;t<3;t++)Y[j][t]=(6*j+10*t)%15;
}
struct E { D h; U mask; int fixed; };
struct Group{
    array<const Ty*,5> ty{};
    B b;
    vector<E> es;
    vector<int> use[6];
};
void add(D &h,int y,int n){
    for(int k=min(15,n+1);k;k--){
        int *a=h.a[k],*b=h.a[k-1];
        for(int i=0;i<y;i++)a[i]+=b[i+15-y];
        for(int i=y;i<15;i++)a[i]+=b[i-y];
    }
}
struct Half{
    vector<int> js;
    vector<Group> gs;
    bool dual;
    void sorted(int z,array<const Ty*,5>&ty,const B &b){
        if(z==(int)js.size()){
            gs.emplace_back();auto &g=gs.back();g.ty=ty;
            if(!dual)g.b=b;
            else for(int k=0;k<16;k++){
                const int *s=b.a[15-k];int sum=s[0]+s[1]+s[2]+s[3]+s[4];
                for(int r=0;r<5;r++)g.b.a[k][r]=8*sum+12*s[(5-r)%5];
            }
            return;
        }
        int j=js[z];
        for(auto &t:ts[q[j]]){
            B c{};
            for(int i=0;i<=min(15,t.n);i++)if(t.r[i])
              for(int k=i;k<=15;k++)for(int r=0;r<5;r++)
                c.a[k][(r+j*i)%5]+=t.r[i]*b.a[k-i][r];
            ty[j]=&t;sorted(z+1,ty,c);
        }
    }
    void orders(Group &g,int z,int n,const D &h,U mask,int fix){
        if(z==(int)js.size()){
            int idx=g.es.size();g.es.emplace_back();auto &e=g.es.back();e.mask=mask;e.fixed=fix;
            if(!dual)e.h=h;
            else for(int k=0;k<16;k++){
                const int *s=h.a[15-k];int s3[3]{},s5[5]{},sum=0;
                for(int r=0;r<15;r++){s3[r%3]+=s[r];s5[r%5]+=s[r];sum+=s[r];}
                for(int i=0;i<15;i++){int r=(15-i)%15;e.h.a[k][i]=24*s[r]-4*s3[r%3]-6*s5[r%5]+sum;}
            }
            g.use[5].push_back(idx);
            for(int j:js)if(fix>>j&1)g.use[j].push_back(idx);
            return;
        }
        int j=js[z],p=0;
        for(auto v:g.ty[j]->ord){
            D d=h;int pop=n;U w=mask;
            for(int t=0;t<3;t++){int y=Y[j][t];w|=U(v[t])<<(4*y);for(int h=0;h<v[t];h++)add(d,y,pop++);}
            orders(g,z+1,pop,d,w,fix|((p++==0)<<j));
        }
    }
    void expand(Group &g){
        if(!g.es.empty())return;
        int n=1;for(int j:js)n*=g.ty[j]->ord.size();
        g.es.reserve(n);D d{};d.a[0][0]=1;orders(g,0,0,d,0,0);
    }
    void build(){
        sort(js.begin(),js.end(),[](int a,int b){return ds[a]<ds[b];});
        array<const Ty*,5> ty{}; B b{};b.a[0][0]=1;sorted(0,ty,b);
    }
};
ll statv[10]{},hist[16][2]{};
int best=2147483647;
U bestmask=0;
void hook(U m,int s,int w,int orb){
    int peak=0;for(int y=0;y<15;y++)peak=max(peak,int(m>>(4*y)&15));
    hist[peak][s==0]++;
    if(s<best){best=s;bestmask=m;}
    // HORIZONTAL_HOOK
}
void runq(int orb){
    int p[16][5]{};p[0][0]=1;
    for(int j=0;j<5;j++){
        ds[j]=0;for(auto &t:ts[q[j]])ds[j]+=t.ord.size();
        for(int i=0;i<q[j];i++)for(int k=15;k;k--)for(int r=0;r<5;r++)p[k][(r+j)%5]+=p[k-1][r];
    }
    int threshold=6*p[15][0]-cb[29][15];
    ll mincost=1LL<<60;int sel=0;
    for(int m=1;m<31;m++)if(__builtin_popcount((unsigned)m)==2){
        ll a=1,b=1;for(int j=0;j<5;j++)((m>>j&1)?a:b)*=ds[j];
        if(a+b<mincost){mincost=a+b;sel=m;}
    }
    Half L{},R{};R.dual=true;int nl=0;
    for(int j=0;j<5;j++){
        ((sel>>j&1)?L:R).js.push_back(j);
        if(sel>>j&1)nl+=q[j];
    }
    L.build();R.build();
    int lo=max(0,nl-14),hi=min(15,nl),n=(hi-lo+1)*16;
    for(auto &l:L.gs)for(auto &r:R.gs){
        int cost=0;
        for(int k=lo;k<=hi;k++)for(int i=0;i<5;i++)cost+=l.b.a[k][i]*r.b.a[k][i];
        if(cost<threshold)continue;
        L.expand(l);R.expand(r);int anchor=0,w=0;
        for(int j=0;j<5;j++){
            int u=((sel>>j&1)?l:r).ty[j]->ord.size();
            if(u>w){anchor=j;w=u;}
        }
        const auto &li=l.use[(sel>>anchor&1)?anchor:5],&ri=r.use[(sel>>anchor&1)?5:anchor];
        ll nr=ll(li.size())*ri.size();
        statv[0]++;statv[1]+=nr;statv[2]+=nr*w;statv[3]+=nr*w*orb;
        for(int i:li){
            auto &le=l.es[i];
            for(int j:ri){
                auto &re=r.es[j];int s=0;
                for(int k=lo;k<=hi;k++)for(int t=0;t<16;t++)s+=le.h.a[k][t]*re.h.a[k][t];
                if(s<=0){
                    int z=s==0?7:4;
                    statv[z]++;statv[z+1]+=w;statv[z+2]+=w*orb;
                    hook(le.mask|re.mask,s,w,orb);
                }
            }
        }
    }
}
int main(int argc,char **argv){
    init();auto start=chrono::steady_clock::now();
    int low=atoi(argv[1]),high=atoi(argv[2]),secs=atoi(argv[3]),idx=0,done=low;
    for(q[0]=0;q[0]<=29;q[0]++)for(q[1]=0;q[1]+q[0]<=29;q[1]++)
    for(q[2]=0;q[0]+q[1]+q[2]<=29;q[2]++)for(q[3]=0;q[0]+q[1]+q[2]+q[3]<=29;q[3]++){
        q[4]=29-q[0]-q[1]-q[2]-q[3];int orb=orbit5();if(!orb)continue;
        int id=idx++;if(id<low||id>=high)continue;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs)goto end;
        runq(orb);done=id+1;
    }
    end:
    cout<<"range ["<<low<<","<<done<<")\nstats";for(ll u:statv)cout<<" "<<u;
    cout<<"\nbest "<<best<<" rows";for(int y=0;y<15;y++)cout<<" "<<(bestmask>>(4*y)&15);
    cout<<"\npeak negative zero\n";for(int p=0;p<16;p++)if(hist[p][0]+hist[p][1])cout<<p<<" "<<hist[p][0]<<" "<<hist[p][1]<<"\n";
    // HORIZONTAL_OUTPUT
    if(low==0&&done==2080&&(statv[0]!=2172116||statv[2]!=2207070177LL||statv[3]!=42746787615LL))abort();
}
'''
print("Reusable scoring source (zlib/base85):", base64.b85encode(zlib.compress(src.encode(),9)).decode(), flush=True)
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/"s.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    subprocess.run([str(path/"s"),"0","2080","245"],check=True)
```
