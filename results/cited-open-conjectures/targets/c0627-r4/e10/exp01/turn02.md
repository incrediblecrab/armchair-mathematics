```python
from pathlib import Path
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <cassert>
using namespace std;
using B=__uint128_t;
using U=uint64_t;
B bit(int x){return B(1)<<x;}
const B FULL=(B(1)<<81)-1;
int pc(B x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
int low(B x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int A[81][81],N[81],dg[81][4],pw[]={1,3,9,27,81};
B dm[4][3];
B shiftset(B s,int a){
    if(!s||s==FULL)return s;
    for(int k=0;k<4;k++){
        if(dg[a][k]==1)s=((s & (FULL^dm[k][2]))<<pw[k])|((s&dm[k][2])>>(2*pw[k]));
        if(dg[a][k]==2)s=((s & (FULL^dm[k][0]))>>pw[k])|((s&dm[k][0])<<(2*pw[k]));
    }
    return s;
}
U mix(U x){
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
int dim,nv,nd,plane[40][81];
U saltv[16][16][16];
struct Shape{
    vector<int> p;
    B mask=0;
    array<U,81> col{};
    array<int,5> frame{};
    array<int,81> standard{};
};
U color(Shape &s){
    for(int dir=0;dir<nd;dir++){
        int z[3]={}; for(int x:s.p)++z[plane[dir][x]];
        U c[3];
        for(int i=0;i<3;i++){
            int b=z[(i+1)%3],e=z[(i+2)%3];
            c[i]=saltv[z[i]][min(b,e)][max(b,e)];
        }
        for(int x:s.p)s.col[x]+=c[plane[dir][x]];
    }
    U h=0;
    for(int x:s.p)h+=mix(s.col[x]);
    return h;
}
void makeframe(Shape &s){
    vector<int> order=s.p;
    auto freq=[&](int x){
        int f=0; for(int z:s.p)f+=s.col[x]==s.col[z]; return f;
    };
    stable_sort(order.begin(),order.end(),[&](int a,int b){return freq(a)<freq(b);});
    int o=s.frame[0]=s.standard[0]=order[0];
    B span=bit(o);
    for(int k=0;k<dim;k++){
        int a=-1; for(int x:order)if(!(span&bit(x))){a=x;break;}
        assert(a>=0); s.frame[k+1]=a;
        int d=A[a][N[o]],l=pw[k];
        for(int i=0;i<l;i++){
            int x=s.standard[i];
            span|=bit(s.standard[l+i]=A[x][d]);
            span|=bit(s.standard[2*l+i]=A[x][N[d]]);
        }
    }
}
bool equiv(const Shape &s,const Shape &t){
    if(s.mask==t.mask)return true;
    int im[81];
    auto dfs=[&](auto &&self,int k,B span)->bool{
        if(k==dim)return true;
        int l=pw[k];
        for(int a:t.p){
            if((span&bit(a))||t.col[a]!=s.col[s.frame[k+1]])continue;
            int d=A[a][N[im[0]]]; bool ok=true; B more=span;
            for(int j=1;j<=2&&ok;j++)for(int i=0;i<l;i++){
                int x=s.standard[j*l+i], y=im[j*l+i]=A[im[i]][j==1?d:N[d]];
                bool bx=(s.mask&bit(x))!=0, by=(t.mask&bit(y))!=0;
                if(bx!=by||(bx&&s.col[x]!=t.col[y])){ok=false;break;}
                more|=bit(y);
            }
            if(ok&&self(self,k+1,more))return true;
        }
        return false;
    };
    for(int a:t.p)if(s.col[s.frame[0]]==t.col[a]){
        im[0]=a;
        if(dfs(dfs,0,bit(a)))return true;
    }
    return false;
}
vector<Shape> extend(const vector<Shape>& parents){
    unordered_map<U,vector<int>> buckets;
    vector<Shape> out;
    for(auto &s:parents){
        B bad=s.mask;
        for(int a:s.p)for(int b:s.p)bad|=bit(N[A[a][b]]);
        B free=((bit(nv)-1)&~bad);
        while(free){
            int x=low(free);free&=free-1;
            Shape t;t.mask=s.mask|bit(x);t.p=s.p;t.p.push_back(x);
            U key=color(t);auto &ids=buckets[key];bool seen=false;
            for(int i:ids)if(equiv(out[i],t)){seen=true;break;}
            if(!seen){
                makeframe(t);ids.push_back(out.size());out.push_back(move(t));
            }
        }
    }
    return out;
}
struct Lst{vector<int> p;int massMask=0;};
vector<Lst> listsW[17];
void genlists(int W,int r,vector<int>&p,map<vector<int>,int>&out){
    if(r<=10){auto v=p;sort(v.begin(),v.end());++out[v];return;}
    for(int u=1;u<=3;u++){p.push_back(u);genlists(W,r-3*u,p,out);p.pop_back();}
}
using Layers=array<B,17>;
void pushToken(Layers &s,int a,int n){
    for(int j=n;j>=1;j--)if(s[j]!=FULL)s[j]|=shiftset(s[j-1],a);
}
struct Holes{
    B h[9]={};int sizes[9]={};
};
bool solve(const Lst &L,const Holes &H,vector<int>&p,array<int,8>&y){
    p=L.p;
    stable_sort(p.begin(),p.end(),[&](int i,int j){return H.sizes[i]<H.sizes[j];});
    int m[128]={},v[128]={};
    for(int i=0;i<(int)p.size();i++)for(int k=0;k<(1<<i);k++)m[(1<<i)+k]=m[k]+p[i];
    auto dfs=[&](auto &&self,int i)->bool{
        if(i==(int)p.size())return true;
        int n=1<<i, z=0;
        for(int k=1;k<n;k++)if(H.sizes[m[n+k]]<H.sizes[m[n+z]])z=k;
        B avail=H.h[m[n+z]];
        while(avail){
            int a=A[low(avail)][N[v[z]]];avail&=avail-1;
            if(i&&p[i]==p[i-1]&&a<y[i-1])continue;
            bool ok=true;
            for(int k=0;k<n;k++){
                v[n+k]=A[a][v[k]];
                if(!(H.h[m[n+k]]&bit(v[n+k]))){ok=false;break;}
            }
            if(ok){y[i]=a;if(self(self,i+1))return true;}
        }
        return false;
    };
    return dfs(dfs,0);
}
struct Stats{
    U profiles=0,miss=0,full=0,unsat=0,sat=0,live=0;
    array<U,20> lsat{},lunsat{};
};
Stats total[17];
bool showed[17];
void census(const Shape &c,int W,Stats &st){
    int h=c.p.size(),d=W-h,j=W-12,ts=0;
    Layers base{};base[0]=1;
    for(int i=0;i<h;i++){ts=A[ts][c.p[i]];pushToken(base,c.p[i],i+1);}
    // j<=4. A j-subset not in the simple-support layer either uses
    // an extra a plus a simple (j-1)-subset, or is a+a+b+b.
    B one[16];
    for(int i=0;i<h;i++)one[i]=shiftset(base[j-1],c.p[i]);
    int ds[16];
    auto comb=[&](auto &&self,int start,int k,int t)->void{
        if(k<d){
            for(int i=start;i<=h-(d-k);i++){ds[k]=i;self(self,i+1,k+1,A[t][c.p[i]]);}
            return;
        }
        ++st.profiles;
        if(base[j]&bit(t))return;
        for(int a=0;a<d;a++)if(one[ds[a]]&bit(t))return;
        if(j==4)for(int a=0;a<d;a++)for(int b=0;b<a;b++)
            if(N[A[c.p[ds[a]]][c.p[ds[b]]]]==t)return;
        ++st.miss;
        Layers s=base;
        for(int a=0;a<d;a++)pushToken(s,c.p[ds[a]],h+a+1);
        assert(!(s[12]&1));
        Holes H;int nohole=0;
        for(int m=1;m<=8;m++){
            B f=s[12-m];if(m<=3)f|=s[3-m];
            H.h[m]=FULL^f;H.sizes[m]=pc(H.h[m]);if(!H.h[m])nohole|=1<<m;
        }
        bool survive=false;int li=-1;
        for(auto &l:listsW[W]){
            ++li;
            if(l.massMask&nohole){++st.full;continue;}
            vector<int> ordered;array<int,8> y{};
            if(!solve(l,H,ordered,y)){++st.unsat;++st.lunsat[li];continue;}
            ++st.sat;++st.lsat[li];survive=true;
            if(!showed[W]){
                showed[W]=true;
                cout<<"SAT example W="<<W<<" h="<<h<<" support:";
                for(int x:c.p)cout<<" "<<x;
                cout<<" doubles:";for(int a=0;a<d;a++)cout<<" "<<c.p[ds[a]];
                cout<<" (u,-b):";for(unsigned i=0;i<ordered.size();i++)cout<<" "<<ordered[i]<<":"<<y[i];
                cout<<" hole sizes:";for(int m=1;m<=8;m++)cout<<" "<<H.sizes[m];cout<<endl;
            }
        }
        st.live+=survive;
    };
    comb(comb,0,0,ts);
}
int main(){
    for(int x=0;x<81;x++)for(int k=0;k<4;k++){dg[x][k]=x/pw[k]%3;dm[k][dg[x][k]]|=bit(x);}
    for(int x=0;x<81;x++)for(int y=0;y<81;y++)
        for(int k=0;k<4;k++)A[x][y]+=(dg[x][k]+dg[y][k])%3*pw[k];
    for(int x=0;x<81;x++)N[x]=A[x][x];
    for(int i=0;i<16;i++)for(int j=0;j<16;j++)for(int k=0;k<16;k++)
        saltv[i][j][k]=mix(1+256*i+16*j+k);
    for(int W:{14,15,16}){
        map<vector<int>,int> out;vector<int> p;genlists(W,68-3*W,p,out);
        for(auto &kv:out){
            int b=1;for(int u:kv.first)b|=b<<u;
            listsW[W].push_back({kv.first,b^1});
        }
    }
    cout<<"columns: dim h W cap_orbits placements misses full_lists unsat_lists sat_lists live_profiles"<<endl;
    for(dim=3;dim<=4;dim++){
        nv=pw[dim];nd=0;
        for(int a=1;a<nv;a++)if(a<N[a]){
            for(int b=0;b<nv;b++){
                int z=0;for(int k=0;k<dim;k++)z+=dg[a][k]*dg[b][k];
                plane[nd][b]=z%3;
            }
            nd++;
        }
        Shape seed;seed.p={0};for(int i=0;i<dim;i++)seed.p.push_back(pw[i]);
        for(int x:seed.p)seed.mask|=bit(x);
        vector<Shape> lev={seed};
        for(int h=dim+1;h<=14&&!lev.empty();h++){
            for(int W:{14,15,16})if(2*h>=W&&h<=W){
                Stats st;
                for(auto &c:lev)census(c,W,st);
                cout<<dim<<" "<<h<<" "<<W<<" "<<lev.size()<<" "<<st.profiles<<" "<<st.miss
                    <<" "<<st.full<<" "<<st.unsat<<" "<<st.sat<<" "<<st.live<<endl;
                auto &t=total[W];
                t.profiles+=st.profiles;t.miss+=st.miss;t.full+=st.full;t.unsat+=st.unsat;
                t.sat+=st.sat;t.live+=st.live;
                for(int i=0;i<(int)listsW[W].size();i++){t.lsat[i]+=st.lsat[i];t.lunsat[i]+=st.lunsat[i];}
            }
            if(h<14)lev=extend(lev);
        }
    }
    for(int W:{14,15,16}){
        auto &t=total[W];
        cout<<"TOTAL "<<W<<" "<<t.profiles<<" "<<t.miss<<" "<<t.full<<" "<<t.unsat<<" "<<t.sat<<" "<<t.live<<endl;
        for(unsigned i=0;i<listsW[W].size();i++)if(t.lsat[i]||t.lunsat[i]){
            cout<<"non-full W="<<W<<" list=";
            for(int u:listsW[W][i].p)cout<<u;
            cout<<" unsat="<<t.lunsat[i]<<" sat="<<t.lsat[i]<<endl;
        }
    }
}
'''
Path("disjoint14.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","disjoint14.cpp","-o","disjoint14"],check=True)
subprocess.run(["./disjoint14"],check=True)
```
